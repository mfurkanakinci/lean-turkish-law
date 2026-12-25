#!/usr/bin/env python3
"""Verifier for `TrLaw.ContractAudit` (`lake exe trlaw audit-contract --stdin`) + Z3 bounds check.

Exercises 43 Turkish contract audit scenarios across all 4 statutory domains
(6098 TBK lease, 4857/TBK employment & non-compete, TBK/TTK interest, 6698 KVKK consent)
plus 16 fail-closed invalid-input rejection checks against the compiled Lean 4 binary,
verifies every per-clause `findings` entry (clauseId, status, non-empty statuteRef/detail),
and independently verifies the mandatory override bounds in Z3.

Usage:
  uv run --with z3-solver python3 tools/verify_contract_audit.py --build
  uv run --with z3-solver python3 tools/verify_contract_audit.py --check
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import z3

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULT_PATH = REPO_ROOT / "results" / "contract_audit_eval.json"
TRLAW_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "trlaw"


VALID_CASES: list[dict[str, Any]] = [
    # --- Domain A: Lease (TBK m. 342, 344, Gecici 1-2, 346, m. 648) ---
    {
        "caseId": "CA-LEASE-01",
        "description": "2023 residential lease inside Gecici m. 2 (%25 cap overrides %60 clause)",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2023-10-01",
            "isResidential": True,
            "monthlyRentKurus": 1500000,
            "depositKurus": 3000000,
            "proposedIncreaseBps": 6000,
            "tufe12mAvgBps": 5500,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": False,
            "statutoryRentCapBps": 2500,
            "effectiveRentIncreaseBps": 2500,
            "effectiveDepositKurus": 3000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "partially_void_capped",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-02",
        "description": "2022-06-11 exact start of Gecici m. 1 (7409/4) residential %25 cap",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2022-06-11",
            "isResidential": True,
            "monthlyRentKurus": 1000000,
            "depositKurus": 2000000,
            "proposedIncreaseBps": 4000,
            "tufe12mAvgBps": 4500,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": False,
            "statutoryRentCapBps": 2500,
            "effectiveRentIncreaseBps": 2500,
            "effectiveDepositKurus": 2000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "partially_void_capped",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-03",
        "description": "2022-06-10 day before Gecici m. 1: general TBK m. 344/1 TUFE applies",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2022-06-10",
            "isResidential": True,
            "monthlyRentKurus": 1000000,
            "depositKurus": 2000000,
            "proposedIncreaseBps": 4000,
            "tufe12mAvgBps": 4500,
        },
        "expected": {
            "overallStatus": "compliant",
            "requiresJudicialReview": False,
            "statutoryRentCapBps": 4500,
            "effectiveRentIncreaseBps": 4000,
            "effectiveDepositKurus": 2000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "compliant",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-04",
        "description": "2024-07-02 day after Gecici m. 2 expiry: residential returns to TUFE",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2024-07-02",
            "isResidential": True,
            "monthlyRentKurus": 2000000,
            "depositKurus": 6000000,
            "proposedIncreaseBps": 5000,
            "tufe12mAvgBps": 5500,
        },
        "expected": {
            "overallStatus": "compliant",
            "requiresJudicialReview": False,
            "statutoryRentCapBps": 5500,
            "effectiveRentIncreaseBps": 5000,
            "effectiveDepositKurus": 6000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "compliant",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-05",
        "description": "Commercial roofed workplace inside 2023 window: exempt from %25 cap, bound by TUFE",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2023-10-01",
            "isResidential": False,
            "monthlyRentKurus": 5000000,
            "depositKurus": 15000000,
            "proposedIncreaseBps": 5000,
            "tufe12mAvgBps": 5500,
        },
        "expected": {
            "overallStatus": "compliant",
            "requiresJudicialReview": False,
            "statutoryRentCapBps": 5500,
            "effectiveRentIncreaseBps": 5000,
            "effectiveDepositKurus": 15000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "compliant",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-06",
        "description": "Excess deposit (4 months) capped at 3 months under TBK m. 342/1",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2025-02-01",
            "isResidential": True,
            "monthlyRentKurus": 2000000,
            "depositKurus": 8000000,
            "proposedIncreaseBps": 3000,
            "tufe12mAvgBps": 4000,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": False,
            "statutoryRentCapBps": 4000,
            "effectiveRentIncreaseBps": 3000,
            "effectiveDepositKurus": 6000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "partially_void_capped",
            "lease_rent_increase_m344": "compliant",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-07",
        "description": "Late penalty + acceleration clause void under TBK m. 346",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2025-03-01",
            "isResidential": True,
            "monthlyRentKurus": 2000000,
            "depositKurus": 4000000,
            "proposedIncreaseBps": 3000,
            "tufe12mAvgBps": 4000,
            "hasLatePenaltyClause": True,
            "hasAccelerationClause": True,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "requiresJudicialReview": False,
            "statutoryRentCapBps": 4000,
            "effectiveRentIncreaseBps": 3000,
            "effectiveDepositKurus": 4000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "compliant",
            "lease_tenant_protection_m346": "void_mandatory",
        },
    },
    {
        "caseId": "CA-LEASE-08",
        "description": "5-year lease renewal: effectiveRentIncreaseBps is null and requiresJudicialReview is true (TBK m. 344/3)",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2025-05-01",
            "isResidential": True,
            "isFiveYearDetermination": True,
            "monthlyRentKurus": 1500000,
            "depositKurus": 3000000,
            "proposedIncreaseBps": 9000,
            "tufe12mAvgBps": 4500,
        },
        "expected": {
            "overallStatus": "needs_judicial_review",
            "requiresJudicialReview": True,
            "statutoryRentCapBps": None,
            "effectiveRentIncreaseBps": None,
            "effectiveDepositKurus": 3000000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "needs_judicial_review",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-09",
        "description": "5-year determination + excess deposit: deposit capped AND requiresJudicialReview preserved with null rent rate",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2025-05-01",
            "isResidential": True,
            "isFiveYearDetermination": True,
            "monthlyRentKurus": 1500000,
            "depositKurus": 6000000,
            "proposedIncreaseBps": 9000,
            "tufe12mAvgBps": 4500,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": True,
            "statutoryRentCapBps": None,
            "effectiveRentIncreaseBps": None,
            "effectiveDepositKurus": 4500000,
        },
        "expectedFindings": {
            "lease_deposit_m342": "partially_void_capped",
            "lease_rent_increase_m344": "needs_judicial_review",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-10",
        "description": "Whole-number JSON floats (3.0000000000 and 30000000000e-10) accepted identically to JSON Schema integer (2012-07-01 TBK effective date; the pre-2019 ceiling was the producer price index, so the increase is not assessed)",
        "rawStdin": (
            '{"domain":"lease_tbk","renewalDate":"2012-07-01","isResidential":true,'
            '"monthlyRentKurus":100000,"depositKurus":30000000000e-10,"proposedIncreaseBps":1000.0000000000,"tufe12mAvgBps":1200}'
        ),
        "domain": "lease_tbk",
        "expected": {
            "overallStatus": "needs_judicial_review",
            "requiresJudicialReview": True,
            "statutoryRentCapBps": None,
            "effectiveRentIncreaseBps": None,
            "effectiveDepositKurus": 3,
        },
        "expectedFindings": {
            "lease_deposit_m342": "compliant",
            "lease_rent_increase_m344": "needs_judicial_review",
            "lease_tenant_protection_m346": "compliant",
        },
    },
    # --- Domain B: Employment & Non-Compete (4857 m. 15, 17, 41-43, 53, 71; TBK m. 444-445) ---
    {
        "caseId": "CA-EMP-01",
        "description": "Compliant individual employment contract with valid 12-month non-compete",
        "input": {
            "domain": "employment_4857_tbk",
            "isCollectiveBargaining": False,
            "probationMonths": 2,
            "tenureMonths": 24,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 200,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 30,
            "contractAnnualLeaveDays": 14,
            "hasNonCompeteClause": True,
            "ncWrittenForm": True,
            "ncWorkerHasCapacity": True,
            "ncProtectedInfoAndRisk": True,
            "ncDurationMonths": 12,
        },
        "expected": {
            "overallStatus": "compliant",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 200,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": 12,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_duration_tbk445_1": "compliant",
            "emp_noncompete_scope_tbk445_2": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-02",
        "description": "Individual 4-month probation capped to 2 months (4857 m. 15/1)",
        "input": {
            "domain": "employment_4857_tbk",
            "isCollectiveBargaining": False,
            "probationMonths": 4,
            "tenureMonths": 12,
            "contractNoticeWeeks": 4,
            "annualOvertimeCapHours": 100,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 28,
            "contractAnnualLeaveDays": 14,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 4,
            "effectiveOvertimeCapHours": 100,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "partially_void_capped",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-03",
        "description": "CBA 4-month probation is compliant (4857 m. 15/1)",
        "input": {
            "domain": "employment_4857_tbk",
            "isCollectiveBargaining": True,
            "probationMonths": 4,
            "tenureMonths": 12,
            "contractNoticeWeeks": 4,
            "annualOvertimeCapHours": 100,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 28,
            "contractAnnualLeaveDays": 14,
        },
        "expected": {
            "overallStatus": "compliant",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 4,
            "effectiveNoticeWeeks": 4,
            "effectiveOvertimeCapHours": 100,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-04",
        "description": "Sub-statutory notice (2w for 48m -> 8w floor) and leave (14d for age 52 -> 20d floor)",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 48,
            "contractNoticeWeeks": 2,
            "annualOvertimeCapHours": 100,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 52,
            "contractAnnualLeaveDays": 14,
        },
        "expected": {
            "overallStatus": "partially_void_floored",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 8,
            "effectiveOvertimeCapHours": 100,
            "effectiveAnnualLeaveDays": 20,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "partially_void_floored",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "partially_void_floored",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-05",
        "description": "Annual leave waiver is strictly void under 4857 m. 53/2",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 36,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 100,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 30,
            "waivesAnnualLeave": True,
            "contractAnnualLeaveDays": 0,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 100,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "void_mandatory",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-06",
        "description": "400h annual overtime capped at 270h under 4857 m. 41/8",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 24,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 400,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 32,
            "contractAnnualLeaveDays": 14,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 270,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "partially_void_capped",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-07",
        "description": "Underground mining overtime outside m. 42-43 void under 4857 m. 41/9; +4d leave floor enforced",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 36,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 120,
            "hasWorkerOvertimeConsent": True,
            "isUndergroundMining": True,
            "isEmergencyM42_43": False,
            "workerAge": 35,
            "contractAnnualLeaveDays": 14,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 0,
            "effectiveAnnualLeaveDays": 18,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "void_mandatory",
            "emp_annual_leave_m53": "partially_void_floored",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-08",
        "description": "17-year-old worker overtime (20h) strictly void under Fazla Calisma Yon. m. 8/1-a",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 12,
            "contractNoticeWeeks": 4,
            "annualOvertimeCapHours": 20,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 17,
            "contractAnnualLeaveDays": 20,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 4,
            "effectiveOvertimeCapHours": 0,
            "effectiveAnnualLeaveDays": 20,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "void_mandatory",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-09",
        "description": "Underground mining emergency (4857 m. 42-43) without consent is compliant (Fazla Calisma Yon. m. 9/1)",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 36,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 120,
            "hasWorkerOvertimeConsent": False,
            "isUndergroundMining": True,
            "isEmergencyM42_43": True,
            "workerAge": 35,
            "contractAnnualLeaveDays": 18,
        },
        "expected": {
            "overallStatus": "compliant",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 120,
            "effectiveAnnualLeaveDays": 18,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_tbk444_445": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-10",
        "description": "36-month non-compete without special circumstances capped at 24m (TBK m. 445/1)",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 24,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 100,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 35,
            "contractAnnualLeaveDays": 14,
            "hasNonCompeteClause": True,
            "ncWrittenForm": True,
            "ncWorkerHasCapacity": True,
            "ncProtectedInfoAndRisk": True,
            "ncDurationMonths": 36,
            "ncHasSpecialCircumstances": False,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 100,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": 24,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_duration_tbk445_1": "partially_void_capped",
            "emp_noncompete_scope_tbk445_2": "compliant",
        },
    },
    {
        "caseId": "CA-EMP-11",
        "description": "36-month non-compete + unreasonable scope: duration capped AND judicial review preserved (TBK m. 445/1-2)",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 24,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 100,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 35,
            "contractAnnualLeaveDays": 14,
            "hasNonCompeteClause": True,
            "ncWrittenForm": True,
            "ncWorkerHasCapacity": True,
            "ncProtectedInfoAndRisk": True,
            "ncDurationMonths": 36,
            "ncHasSpecialCircumstances": False,
            "ncUnreasonableScope": True,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "requiresJudicialReview": True,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 100,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": None,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_duration_tbk445_1": "partially_void_capped",
            "emp_noncompete_scope_tbk445_2": "needs_judicial_review",
        },
    },
    {
        "caseId": "CA-EMP-12",
        "description": "Oral non-compete is void under TBK m. 444/1",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 24,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 100,
            "hasWorkerOvertimeConsent": True,
            "workerAge": 35,
            "contractAnnualLeaveDays": 14,
            "hasNonCompeteClause": True,
            "ncWrittenForm": False,
            "ncWorkerHasCapacity": True,
            "ncProtectedInfoAndRisk": True,
            "ncDurationMonths": 12,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "requiresJudicialReview": False,
            "effectiveProbationMonths": 2,
            "effectiveNoticeWeeks": 6,
            "effectiveOvertimeCapHours": 100,
            "effectiveAnnualLeaveDays": 14,
            "effectiveNonCompeteMonths": 0,
        },
        "expectedFindings": {
            "emp_probation_m15": "compliant",
            "emp_notice_m17": "compliant",
            "emp_overtime_m41": "compliant",
            "emp_annual_leave_m53": "compliant",
            "emp_noncompete_tbk444_445": "void_mandatory",
        },
    },
    # --- Domain C: Interest (TBK m. 88/2, 120/2; TTK m. 8/1) ---
    {
        "caseId": "CA-INT-01",
        "description": "Non-commercial interest at exact TBK m. 88/2 (+50%) & m. 120/2 (+100%) caps",
        "input": {
            "domain": "interest_tbk_ttk",
            "isCommercialBusiness": False,
            "legalBaseInterestBps": 2400,
            "contractBaseInterestBps": 3600,
            "legalDefaultInterestBps": 2400,
            "contractDefaultInterestBps": 4800,
        },
        "expected": {
            "overallStatus": "compliant",
            "effectiveBaseInterestBps": 3600,
            "effectiveDefaultInterestBps": 4800,
        },
        "expectedFindings": {
            "interest_base_tbk88": "compliant",
            "interest_default_tbk120": "compliant",
        },
    },
    {
        "caseId": "CA-INT-02",
        "description": "Non-commercial excessive interest (50% base, 70% default) capped to 36% and 48%",
        "input": {
            "domain": "interest_tbk_ttk",
            "isCommercialBusiness": False,
            "legalBaseInterestBps": 2400,
            "contractBaseInterestBps": 5000,
            "legalDefaultInterestBps": 2400,
            "contractDefaultInterestBps": 7000,
        },
        "expected": {
            "overallStatus": "partially_void_capped",
            "effectiveBaseInterestBps": 3600,
            "effectiveDefaultInterestBps": 4800,
        },
        "expectedFindings": {
            "interest_base_tbk88": "partially_void_capped",
            "interest_default_tbk120": "partially_void_capped",
        },
    },
    {
        "caseId": "CA-INT-03",
        "description": "Commercial contract exempt from TBK m. 88/120 caps under 6102 TTK m. 8/1",
        "input": {
            "domain": "interest_tbk_ttk",
            "isCommercialBusiness": True,
            "legalBaseInterestBps": 2400,
            "contractBaseInterestBps": 5000,
            "legalDefaultInterestBps": 2400,
            "contractDefaultInterestBps": 7000,
        },
        "expected": {
            "overallStatus": "compliant",
            "effectiveBaseInterestBps": 5000,
            "effectiveDefaultInterestBps": 7000,
        },
        "expectedFindings": {
            "interest_commercial_ttk8": "compliant",
        },
    },
    # --- Domain D: KVKK Processing Basis & Consent Clause Separation (6698 m. 3/1-a, 5, 6) ---
    {
        "caseId": "CA-KVKK-01",
        "description": "Specific, informed, freely given, unbundled explicit consent is compliant",
        "input": {
            "domain": "kvkk_consent",
            "isSpecialCategoryData": True,
            "hasBoardAdequateMeasures": True,
            "hasNonConsentStatutoryBasis": False,
            "hasConsentClause": True,
            "isSpecificTopic": True,
            "isInformed": True,
            "isFreelyGiven": True,
            "isBundledAsMandatoryCondition": False,
        },
        "expected": {
            "overallStatus": "compliant",
            "processingLawful": True,
            "consentClauseValid": True,
        },
        "expectedFindings": {
            "kvkk_special_measures_m6_4": "compliant",
            "kvkk_processing_basis": "compliant",
            "kvkk_explicit_consent_clause": "compliant",
        },
    },
    {
        "caseId": "CA-KVKK-02",
        "description": "Service-bundled mandatory consent without statutory basis void on both processing and clause",
        "input": {
            "domain": "kvkk_consent",
            "isSpecialCategoryData": False,
            "hasNonConsentStatutoryBasis": False,
            "hasConsentClause": True,
            "isSpecificTopic": True,
            "isInformed": True,
            "isFreelyGiven": True,
            "isBundledAsMandatoryCondition": True,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "processingLawful": False,
            "consentClauseValid": False,
        },
        "expectedFindings": {
            "kvkk_processing_basis": "void_mandatory",
            "kvkk_explicit_consent_clause": "void_mandatory",
        },
    },
    {
        "caseId": "CA-KVKK-03",
        "description": "Statutory basis WITHOUT separate consent clause is fully compliant",
        "input": {
            "domain": "kvkk_consent",
            "isSpecialCategoryData": False,
            "hasNonConsentStatutoryBasis": True,
            "hasConsentClause": False,
        },
        "expected": {
            "overallStatus": "compliant",
            "processingLawful": True,
            "consentClauseValid": True,
        },
        "expectedFindings": {
            "kvkk_processing_basis": "compliant",
            "kvkk_explicit_consent_clause": "compliant",
        },
    },
    {
        "caseId": "CA-KVKK-04",
        "description": "Statutory basis WITH defective bundled blanket consent: processingLawful=true, consentClauseValid=false, clause void",
        "input": {
            "domain": "kvkk_consent",
            "isSpecialCategoryData": False,
            "consentCoversSameProcessing": False,
            "hasNonConsentStatutoryBasis": True,
            "hasConsentClause": True,
            "isSpecificTopic": False,
            "isInformed": False,
            "isFreelyGiven": False,
            "isBundledAsMandatoryCondition": True,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "processingLawful": True,
            "consentClauseValid": False,
        },
        "expectedFindings": {
            "kvkk_processing_basis": "compliant",
            "kvkk_explicit_consent_clause": "void_mandatory",
        },
    },
    {
        "caseId": "CA-KVKK-05",
        "description": "Neither statutory basis nor consent clause: processing unlawful",
        "input": {
            "domain": "kvkk_consent",
            "isSpecialCategoryData": True,
            "hasBoardAdequateMeasures": True,
            "hasNonConsentStatutoryBasis": False,
            "hasConsentClause": False,
        },
        "expected": {
            "overallStatus": "void_mandatory",
            "processingLawful": False,
            "consentClauseValid": True,
        },
        "expectedFindings": {
            "kvkk_special_measures_m6_4": "compliant",
            "kvkk_processing_basis": "void_mandatory",
            "kvkk_explicit_consent_clause": "compliant",
        },
    },
    {
        "caseId": "CA-LEASE-11",
        "description": "2018 renewal: CPI ceiling did not exist before 2019-01-01; increase not assessed",
        "input": {'domain': 'lease_tbk', 'renewalDate': '2018-03-01', 'isResidential': True, 'monthlyRentKurus': 100000, 'depositKurus': 0, 'proposedIncreaseBps': 1200, 'tufe12mAvgBps': 1100},
        "expected": {'overallStatus': 'needs_judicial_review', 'statutoryRentCapBps': None, 'effectiveRentIncreaseBps': None},
        "expectedFindings": {'lease_deposit_m342': 'compliant', 'lease_rent_increase_m344': 'needs_judicial_review', 'lease_tenant_protection_m346': 'compliant'},
    },
    {
        "caseId": "CA-LEASE-12",
        "description": "2015 merchant workplace tenant: TBK 342/344/346 suspended by 6217 Prov. Art. 2",
        "input": {'domain': 'lease_tbk', 'renewalDate': '2015-03-01', 'isResidential': False, 'monthlyRentKurus': 100000, 'depositKurus': 900000, 'proposedIncreaseBps': 3000, 'tufe12mAvgBps': 800, 'hasAccelerationClause': True, 'tenantIsMerchantOrLegalPerson': True},
        "expected": {'overallStatus': 'compliant', 'statutoryRentCapBps': None, 'effectiveRentIncreaseBps': 3000, 'effectiveDepositKurus': 900000},
        "expectedFindings": {'lease_deposit_m342': 'compliant', 'lease_rent_increase_m344': 'compliant', 'lease_tenant_protection_m346': 'compliant'},
    },
    {
        "caseId": "CA-LEASE-13",
        "description": "Foreign-currency rent before five years: no increase (TBK 344/4)",
        "input": {'domain': 'lease_tbk', 'renewalDate': '2025-03-01', 'isResidential': True, 'monthlyRentKurus': 100000, 'depositKurus': 0, 'proposedIncreaseBps': 1000, 'tufe12mAvgBps': 5000, 'isForeignCurrency': True},
        "expected": {'overallStatus': 'void_mandatory', 'statutoryRentCapBps': None, 'effectiveRentIncreaseBps': 0},
        "expectedFindings": {'lease_deposit_m342': 'compliant', 'lease_rent_increase_m344': 'void_mandatory', 'lease_tenant_protection_m346': 'compliant'},
    },
    {
        "caseId": "CA-EMP-13",
        "description": "18 months with a 4-week notice clause: two readings of m.17/2",
        "input": {'domain': 'employment_4857_tbk', 'probationMonths': 2, 'tenureMonths': 18, 'contractNoticeWeeks': 4, 'annualOvertimeCapHours': 0, 'workerAge': 35, 'contractAnnualLeaveDays': 14},
        "expected": {'overallStatus': 'needs_judicial_review', 'effectiveNoticeWeeks': 4},
        "expectedFindings": {'emp_probation_m15': 'compliant', 'emp_notice_m17': 'needs_judicial_review', 'emp_overtime_m41': 'compliant', 'emp_annual_leave_m53': 'compliant', 'emp_noncompete_tbk444_445': 'compliant'},
    },
    {
        "caseId": "CA-EMP-14",
        "description": "Non-mining underground work: +4 leave days, no overtime (Regulation m.7/c)",
        "input": {'domain': 'employment_4857_tbk', 'probationMonths': 2, 'tenureMonths': 36, 'contractNoticeWeeks': 6, 'annualOvertimeCapHours': 100, 'workerAge': 35, 'contractAnnualLeaveDays': 14, 'isUndergroundWork': True, 'hasWorkerOvertimeConsent': True},
        "expected": {'overallStatus': 'void_mandatory', 'effectiveOvertimeCapHours': 0, 'effectiveAnnualLeaveDays': 18},
        "expectedFindings": {'emp_probation_m15': 'compliant', 'emp_notice_m17': 'compliant', 'emp_overtime_m41': 'void_mandatory', 'emp_annual_leave_m53': 'partially_void_floored', 'emp_noncompete_tbk444_445': 'compliant'},
    },
    {
        "caseId": "CA-EMP-15",
        "description": "Compulsory overtime above 270 hours is flagged, not silently capped",
        "input": {'domain': 'employment_4857_tbk', 'probationMonths': 2, 'tenureMonths': 36, 'contractNoticeWeeks': 6, 'annualOvertimeCapHours': 300, 'workerAge': 35, 'contractAnnualLeaveDays': 14, 'isEmergencyM42_43': True},
        "expected": {'overallStatus': 'needs_judicial_review', 'effectiveOvertimeCapHours': 270},
        "expectedFindings": {'emp_probation_m15': 'compliant', 'emp_notice_m17': 'compliant', 'emp_overtime_m41': 'needs_judicial_review', 'emp_annual_leave_m53': 'compliant', 'emp_noncompete_tbk444_445': 'compliant'},
    },
    {
        "caseId": "CA-EMP-16",
        "description": "Underground worker aged 52 with 20 leave days: floor/addition order reading",
        "input": {'domain': 'employment_4857_tbk', 'probationMonths': 2, 'tenureMonths': 36, 'contractNoticeWeeks': 6, 'annualOvertimeCapHours': 0, 'workerAge': 52, 'contractAnnualLeaveDays': 20, 'isUndergroundWork': True},
        "expected": {'overallStatus': 'needs_judicial_review', 'effectiveAnnualLeaveDays': 24},
        "expectedFindings": {'emp_probation_m15': 'compliant', 'emp_notice_m17': 'compliant', 'emp_overtime_m41': 'compliant', 'emp_annual_leave_m53': 'needs_judicial_review', 'emp_noncompete_tbk444_445': 'compliant'},
    },
    {
        "caseId": "CA-EMP-17",
        "description": "Fixed-term contract: the m.17 floor is not applied",
        "input": {'domain': 'employment_4857_tbk', 'probationMonths': 2, 'tenureMonths': 36, 'contractNoticeWeeks': 0, 'annualOvertimeCapHours': 0, 'workerAge': 35, 'contractAnnualLeaveDays': 14, 'isIndefiniteTerm': False},
        "expected": {'overallStatus': 'compliant', 'effectiveNoticeWeeks': 0},
        "expectedFindings": {'emp_probation_m15': 'compliant', 'emp_notice_m17': 'compliant', 'emp_overtime_m41': 'compliant', 'emp_annual_leave_m53': 'compliant', 'emp_noncompete_tbk444_445': 'compliant'},
    },
    {
        "caseId": "CA-EMP-18",
        "description": "Non-compete with no time limit is treated as over two years",
        "input": {'domain': 'employment_4857_tbk', 'probationMonths': 2, 'tenureMonths': 36, 'contractNoticeWeeks': 6, 'annualOvertimeCapHours': 0, 'workerAge': 35, 'contractAnnualLeaveDays': 14, 'hasNonCompeteClause': True, 'ncWrittenForm': True, 'ncWorkerHasCapacity': True, 'ncProtectedInfoAndRisk': True, 'ncDurationMonths': 0},
        "expected": {'overallStatus': 'partially_void_capped', 'effectiveNonCompeteMonths': 24},
        "expectedFindings": {'emp_probation_m15': 'compliant', 'emp_notice_m17': 'compliant', 'emp_overtime_m41': 'compliant', 'emp_annual_leave_m53': 'compliant', 'emp_noncompete_duration_tbk445_1': 'partially_void_capped', 'emp_noncompete_scope_tbk445_2': 'compliant'},
    },
    {
        "caseId": "CA-INT-04",
        "description": "No default rate agreed: the agreed contract rate applies (TBK 120/3)",
        "input": {'domain': 'interest_tbk_ttk', 'isCommercialBusiness': False, 'legalBaseInterestBps': 2400, 'contractBaseInterestBps': 3600, 'legalDefaultInterestBps': 2400},
        "expected": {'overallStatus': 'compliant', 'effectiveDefaultInterestBps': 3600},
        "expectedFindings": {'interest_base_tbk88': 'compliant', 'interest_default_tbk120': 'compliant'},
    },
    {
        "caseId": "CA-INT-05",
        "description": "Consumer transaction in a commercial matter: TTK 8/3 reservation",
        "input": {'domain': 'interest_tbk_ttk', 'isCommercialBusiness': True, 'legalBaseInterestBps': 2400, 'contractBaseInterestBps': 6000, 'legalDefaultInterestBps': 2400, 'contractDefaultInterestBps': 9000, 'isConsumerTransaction': True},
        "expected": {'overallStatus': 'needs_judicial_review'},
        "expectedFindings": {'interest_commercial_ttk8': 'needs_judicial_review'},
    },
    {
        "caseId": "CA-KVKK-06",
        "description": "Special-category data without Board measures is unlawful (m.6/4)",
        "input": {'domain': 'kvkk_consent', 'isSpecialCategoryData': True, 'hasBoardAdequateMeasures': False, 'hasNonConsentStatutoryBasis': True, 'hasConsentClause': False},
        "expected": {'processingLawful': False, 'overallStatus': 'void_mandatory'},
        "expectedFindings": {'kvkk_processing_basis': 'compliant', 'kvkk_explicit_consent_clause': 'compliant', 'kvkk_special_measures_m6_4': 'void_mandatory'},
    },
    {
        "caseId": "CA-KVKK-07",
        "description": "Consent text for processing that already has another ground (Board principle decision 2026/347)",
        "input": {'domain': 'kvkk_consent', 'isSpecialCategoryData': False, 'hasNonConsentStatutoryBasis': True, 'consentCoversSameProcessing': True, 'hasConsentClause': True, 'isSpecificTopic': True, 'isInformed': True, 'isFreelyGiven': True, 'isBundledAsMandatoryCondition': False},
        "expected": {'processingLawful': True, 'consentClauseValid': True, 'boardDecision2026_347Compliant': False, 'overallStatus': 'needs_judicial_review'},
        "expectedFindings": {'kvkk_processing_basis': 'compliant', 'kvkk_explicit_consent_clause': 'needs_judicial_review'},
    },
]

INVALID_CASES: list[dict[str, Any]] = [
    {
        "caseId": "CA-INV-01",
        "description": "Invalid calendar date (2023-02-29 non-leap year) rejected fail-closed",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2023-02-29",
            "isResidential": True,
            "monthlyRentKurus": 1000000,
            "depositKurus": 1000000,
            "proposedIncreaseBps": 2000,
            "tufe12mAvgBps": 4000,
        },
        "expectedErrorPrefix": "invalid_calendar_date:",
    },
    {
        "caseId": "CA-INV-02",
        "description": "Pre-TBK-6098 date (1910-01-01 before 2012-07-01) rejected fail-closed",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "1910-01-01",
            "isResidential": True,
            "monthlyRentKurus": 1000000,
            "depositKurus": 1000000,
            "proposedIncreaseBps": 2000,
            "tufe12mAvgBps": 4000,
        },
        "expectedErrorPrefix": "date_before_tbk6098_effective:",
    },
    {
        "caseId": "CA-INV-03",
        "description": "Zero monthly rent rejected fail-closed",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2024-01-15",
            "isResidential": True,
            "monthlyRentKurus": 0,
            "depositKurus": 1000000,
            "proposedIncreaseBps": 2000,
            "tufe12mAvgBps": 4000,
        },
        "expectedErrorPrefix": "invalid_monthly_rent:",
    },
    {
        "caseId": "CA-INV-04",
        "description": "Unknown extra field rejected fail-closed (matches schema additionalProperties:false)",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2024-07-02",
            "isResidential": True,
            "monthlyRentKurus": 1000000,
            "depositKurus": 1000000,
            "proposedIncreaseBps": 2000,
            "tufe12mAvgBps": 4000,
            "extra": "unexpected",
        },
        "expectedErrorPrefix": "unknown_field:extra",
    },
    {
        "caseId": "CA-INV-05",
        "description": "hasNonCompeteClause=true with missing ncWrittenForm rejected fail-closed (no silent compliant default)",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 24,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 0,
            "workerAge": 30,
            "contractAnnualLeaveDays": 14,
            "hasNonCompeteClause": True,
        },
        "expectedErrorPrefix": "missing_or_invalid_bool:ncWrittenForm",
    },
    {
        "caseId": "CA-INV-06",
        "description": "Positive non-emergency overtime with missing hasWorkerOvertimeConsent rejected fail-closed",
        "input": {
            "domain": "employment_4857_tbk",
            "probationMonths": 2,
            "tenureMonths": 24,
            "contractNoticeWeeks": 6,
            "annualOvertimeCapHours": 50,
            "workerAge": 30,
            "contractAnnualLeaveDays": 14,
        },
        "expectedErrorPrefix": "missing_or_invalid_bool:hasWorkerOvertimeConsent",
    },
    {
        "caseId": "CA-INV-07",
        "description": "hasConsentClause=true with missing isSpecificTopic rejected fail-closed",
        "input": {
            "domain": "kvkk_consent",
            "isSpecialCategoryData": False,
            "hasConsentClause": True,
            "isInformed": True,
            "isFreelyGiven": True,
            "isBundledAsMandatoryCondition": False,
        },
        "expectedErrorPrefix": "missing_or_invalid_bool:isSpecificTopic",
    },
    {
        "caseId": "CA-INV-08",
        "description": "Fractional number 3.5 rejected fail-closed",
        "rawStdin": (
            '{"domain":"lease_tbk","renewalDate":"2024-07-02","isResidential":true,'
            '"monthlyRentKurus":1000000,"depositKurus":3.5,"proposedIncreaseBps":2000,"tufe12mAvgBps":4000}'
        ),
        "expectedErrorPrefix": "invalid_nat:depositKurus",
    },
    {
        "caseId": "CA-INV-09",
        "description": "Unknown domain rejected fail-closed",
        "input": {"domain": "crypto_swap_unknown"},
        "expectedErrorPrefix": "unknown_contract_domain:",
    },
    {
        "caseId": "CA-INV-10",
        "description": "Missing required isCommercialBusiness field in interest_tbk_ttk rejected",
        "input": {
            "domain": "interest_tbk_ttk",
            "legalBaseInterestBps": 2400,
            "contractBaseInterestBps": 3000,
            "legalDefaultInterestBps": 2400,
            "contractDefaultInterestBps": 4000,
        },
        "expectedErrorPrefix": "missing_or_invalid_bool:",
    },
    {
        "caseId": "CA-INV-11",
        "description": "Negative integer rejected fail-closed",
        "input": {
            "domain": "interest_tbk_ttk",
            "isCommercialBusiness": False,
            "legalBaseInterestBps": 2400,
            "contractBaseInterestBps": -100,
            "legalDefaultInterestBps": 2400,
            "contractDefaultInterestBps": 4000,
        },
        "expectedErrorPrefix": "invalid_nat:",
    },
    {
        "caseId": "CA-INV-12",
        "description": "Malformed JSON rejected fail-closed",
        "rawStdin": "{not valid json",
        "expectedErrorPrefix": "json_parse_error:",
    },
    {
        "caseId": "CA-INV-13",
        "description": "April 31 invalid calendar date rejected fail-closed",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2024-04-31",
            "isResidential": True,
            "monthlyRentKurus": 1000000,
            "depositKurus": 1000000,
            "proposedIncreaseBps": 2000,
            "tufe12mAvgBps": 4000,
        },
        "expectedErrorPrefix": "invalid_calendar_date:",
    },
    {
        "caseId": "CA-INV-14",
        "description": "Bad ISO date format (non-zero-padded) rejected fail-closed",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2024-7-1",
            "isResidential": True,
            "monthlyRentKurus": 1000000,
            "depositKurus": 1000000,
            "proposedIncreaseBps": 2000,
            "tufe12mAvgBps": 4000,
        },
        "expectedErrorPrefix": "invalid_iso_date:",
    },
    {
        "caseId": "CA-INV-15",
        "description": "Pre-2020-07-01 workplace lease without the tenant-status fact rejected fail-closed",
        "input": {
            "domain": "lease_tbk",
            "renewalDate": "2020-06-30",
            "isResidential": False,
            "monthlyRentKurus": 1000000,
            "depositKurus": 1000000,
            "proposedIncreaseBps": 1000,
            "tufe12mAvgBps": 1200,
        },
        "expectedErrorPrefix": "missing_or_invalid_bool:tenantIsMerchantOrLegalPerson",
    },
    {
        "caseId": "CA-INV-16",
        "description": "Special-category data without the m.6/4 measures fact rejected fail-closed",
        "input": {
            "domain": "kvkk_consent",
            "isSpecialCategoryData": True,
            "hasNonConsentStatutoryBasis": True,
            "hasConsentClause": False,
        },
        "expectedErrorPrefix": "missing_or_invalid_bool:hasBoardAdequateMeasures",
    },
]


def _run_lean_audit(payload: str) -> tuple[int, dict[str, Any]]:
    proc = subprocess.run(
        [str(TRLAW_BIN), "audit-contract", "--stdin"],
        input=payload,
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode, json.loads(proc.stdout)


def _z3_contract_override_invariants() -> dict[str, str]:
    # 1. TBK m. 88/2 + m. 120/2 non-commercial override never exceeds +50% / +100%
    lb, cb, ld, cd = z3.Ints("lb cb ld cd")
    eff_b = z3.If(2 * cb <= 3 * lb, cb, (3 * lb) / 2)
    eff_d = z3.If(cd <= 2 * ld, cd, 2 * ld)
    s1 = z3.Solver()
    s1.add(lb >= 0, cb >= 0, ld >= 0, cd >= 0, z3.Or(2 * eff_b > 3 * lb, eff_d > 2 * ld))
    r1 = s1.check()

    # 2. TBK m. 342/1 deposit cap + Gecici m. 1-2 residential %25 cap
    rent, dep, prop, tufe = z3.Ints("rent dep prop tufe")
    cap25 = z3.If(tufe <= 2500, tufe, z3.IntVal(2500))
    eff_dep = z3.If(dep <= 3 * rent, dep, 3 * rent)
    eff_inc = z3.If(prop <= cap25, prop, cap25)
    s2 = z3.Solver()
    s2.add(rent >= 1, dep >= 0, prop >= 0, tufe >= 0, z3.Or(eff_dep > 3 * rent, eff_inc > 2500, eff_inc > tufe))
    r2 = s2.check()

    # 3. 4857 m. 15 probation + m. 41 overtime cap + minor age<18 overtime=0
    is_cba = z3.Bool("is_cba")
    prob, ot, age = z3.Ints("prob ot age")
    max_p = z3.If(is_cba, z3.IntVal(4), z3.IntVal(2))
    eff_p = z3.If(prob <= max_p, prob, max_p)
    eff_ot = z3.If(z3.Or(ot == 0, age < 18), z3.IntVal(0), z3.If(ot <= 270, ot, z3.IntVal(270)))
    s3 = z3.Solver()
    s3.add(
        prob >= 0, ot >= 0, age >= 0,
        z3.Or(eff_p > max_p, eff_ot > 270, z3.And(age < 18, eff_ot != 0)),
    )
    r3 = s3.check()

    return {
        "tbk88_120_caps_unsat": "UNSAT" if r1 == z3.unsat else "SAT_VIOLATION",
        "tbk342_344_gecici25_caps_unsat": "UNSAT" if r2 == z3.unsat else "SAT_VIOLATION",
        "is4857_m15_m41_minor_caps_unsat": "UNSAT" if r3 == z3.unsat else "SAT_VIOLATION",
    }


def build_report() -> dict[str, Any]:
    if not TRLAW_BIN.exists():
        raise FileNotFoundError(f"Compiled Lean binary missing: {TRLAW_BIN}")

    valid_results: list[dict[str, Any]] = []
    valid_passed = 0
    for c in VALID_CASES:
        raw = c["rawStdin"] if "rawStdin" in c else json.dumps(c["input"], ensure_ascii=False)
        dom = c.get("domain") or c["input"]["domain"]
        rc, out = _run_lean_audit(raw)
        ok = rc == 0 and out.get("status") == "ok"
        mismatches: dict[str, Any] = {}
        for k, exp_v in c["expected"].items():
            if out.get(k) != exp_v:
                ok = False
                mismatches[k] = {"expected": exp_v, "got": out.get(k)}

        # Strict per-clause `findings` check (catches empty/stripped/corrupted findings!)
        raw_findings = out.get("findings")
        finding_statuses: dict[str, str] = {}
        if not isinstance(raw_findings, list) or len(raw_findings) == 0:
            ok = False
            mismatches["findings"] = {"expected": "non-empty list", "got": raw_findings}
        else:
            for idx, item in enumerate(raw_findings):
                if not isinstance(item, dict):
                    ok = False
                    mismatches[f"findings[{idx}]"] = "non-dict finding"
                    continue
                cid = item.get("clauseId")
                st = item.get("status")
                sref = item.get("statuteRef")
                det = item.get("detail")
                if not (isinstance(cid, str) and cid and isinstance(st, str) and st
                        and isinstance(sref, str) and sref and isinstance(det, str) and det):
                    ok = False
                    mismatches[f"findings[{idx}]"] = {"missing_or_empty_field": item}
                    continue
                if cid in finding_statuses:
                    ok = False
                    mismatches[f"findings[{idx}].duplicateClauseId"] = cid
                    continue
                finding_statuses[cid] = st
            exp_f = c.get("expectedFindings", {})
            if len(raw_findings) != len(exp_f) or finding_statuses != exp_f:
                ok = False
                mismatches["findingStatuses"] = {"expected": exp_f, "got": finding_statuses, "count": len(raw_findings)}

        if ok:
            valid_passed += 1
        valid_results.append({
            "caseId": c["caseId"],
            "domain": dom,
            "description": c["description"],
            "exitCode": rc,
            "overallStatus": out.get("overallStatus"),
            "findingStatuses": finding_statuses,
            "matched": ok,
            "mismatches": mismatches,
        })

    invalid_results: list[dict[str, Any]] = []
    invalid_rejected = 0
    for c in INVALID_CASES:
        raw = c["rawStdin"] if "rawStdin" in c else json.dumps(c["input"], ensure_ascii=False)
        rc, out = _run_lean_audit(raw)
        err = str(out.get("error", ""))
        ok = rc == 1 and out.get("status") == "error" and err.startswith(c["expectedErrorPrefix"])
        if ok:
            invalid_rejected += 1
        invalid_results.append({
            "caseId": c["caseId"],
            "description": c["description"],
            "exitCode": rc,
            "error": err,
            "rejectedFailClosed": ok,
        })

    z3_inv = _z3_contract_override_invariants()
    all_z3_unsat = all(v == "UNSAT" for v in z3_inv.values())

    return {
        "schemaVersion": "1.1.0",
        "z3Version": z3.get_version_string(),
        "leanModule": "TrLaw.ContractAudit",
        "cliSubcommand": "lake exe trlaw audit-contract --stdin",
        "summary": {
            "domainsCovered": 4,
            "validCasesTotal": len(VALID_CASES),
            "validCasesMatched": valid_passed,
            "invalidCasesTotal": len(INVALID_CASES),
            "invalidCasesRejectedFailClosed": invalid_rejected,
            "z3OverrideBoundsAllUnsat": all_z3_unsat,
            "allChecksPassed": (
                valid_passed == len(VALID_CASES)
                and invalid_rejected == len(INVALID_CASES)
                and all_z3_unsat
            ),
        },
        "z3OverrideInvariants": z3_inv,
        "validCases": valid_results,
        "invalidCases": invalid_results,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true", help="Write results/contract_audit_eval.json")
    parser.add_argument("--check", action="store_true", help="Verify results/contract_audit_eval.json zero-drift")
    args = parser.parse_args()
    if not args.build and not args.check:
        parser.error("Specify --build or --check")

    report = build_report()
    s = report["summary"]
    if not s["allChecksPassed"]:
        print("FAIL: ContractAudit verification failed!", file=sys.stderr)
        print(json.dumps(report, indent=2, ensure_ascii=False), file=sys.stderr)
        return 1

    if args.build:
        RESULT_PATH.parent.mkdir(parents=True, exist_ok=True)
        RESULT_PATH.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(
            f"Wrote {RESULT_PATH.relative_to(REPO_ROOT)}: "
            f"{s['validCasesMatched']}/{s['validCasesTotal']} valid cases (with findings verified), "
            f"{s['invalidCasesRejectedFailClosed']}/{s['invalidCasesTotal']} fail-closed rejections, "
            f"Z3 override bounds=UNSAT."
        )
        return 0

    if not RESULT_PATH.exists():
        print(f"ERROR: {RESULT_PATH} missing. Run --build first.", file=sys.stderr)
        return 1
    committed = json.loads(RESULT_PATH.read_text(encoding="utf-8"))
    c_cmp = {k: v for k, v in committed.items() if k != "z3Version"}
    r_cmp = {k: v for k, v in report.items() if k != "z3Version"}
    if c_cmp != r_cmp:
        print("FAIL: results/contract_audit_eval.json drifted from fresh Lean+Z3 run.", file=sys.stderr)
        return 1
    print(
        f"PASS: results/contract_audit_eval.json verified "
        f"({s['validCasesMatched']}/{s['validCasesTotal']} valid + findings, "
        f"{s['invalidCasesRejectedFailClosed']}/{s['invalidCasesTotal']} invalid rejected)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
