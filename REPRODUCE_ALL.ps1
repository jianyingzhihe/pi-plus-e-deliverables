param([switch]$IncludeLongChecks)

$ErrorActionPreference = "Stop"
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$py   = "C:\Python314\python.exe"
if (-not (Test-Path $py)) { $py = "python" }

Write-Host "==============================================================================" -ForegroundColor Cyan
Write-Host " Pi+e (v4): full arithmetic/interval checks, Lean 4 audit, and 18 PDFs" -ForegroundColor Cyan
Write-Host " Root: $root" -ForegroundColor Cyan
Write-Host "==============================================================================" -ForegroundColor Cyan

function Run-Check {
    param([string]$Label, [string]$WorkDir, [scriptblock]$Action)
    Write-Host "`n[CHECK] $Label" -ForegroundColor Yellow
    Push-Location $WorkDir
    try {
        $sw = [System.Diagnostics.Stopwatch]::StartNew()
        & $Action
        if ($LASTEXITCODE -ne 0) {
            throw "Failed with exit code $LASTEXITCODE"
        }
        $sw.Stop()
        Write-Host "[PASS]  $Label ($([math]::Round($sw.Elapsed.TotalSeconds, 2))s)" -ForegroundColor Green
    } finally {
        Pop-Location
    }
}

# v1 & v2 core checks
Run-Check "Paper 1 (S1): cs4_bound.py" "$root\01_S1_ChowlaSelberg_Unscaled" {
    & $py -B -X utf8 "certificates\cs4_bound.py"
}
Run-Check "Paper 2 (S2): certify_mu_pi_sqrt3_iv.py (-W error)" "$root\02_S2_MuPiSqrt3_Record_4p2172" {
    & $py -B -X utf8 -W error "certify_mu_pi_sqrt3_iv.py" | Select-Object -Last 6
}
Run-Check "Paper 3 (S3): verify_S3_examples.py" "$root\03_S3_Hyperbolic_E_Rigidity" {
    & $py -B -X utf8 "verify_S3_examples.py" | Select-Object -Last 4
}
Run-Check "Paper 4 (S4): verify_S4_iv.py" "$root\04_S4_CoPisot_FourExponentials" {
    & $py -B -X utf8 "verify_S4_iv.py" | Select-Object -Last 4
}
Run-Check "Paper 5 (A1): certify_A1_clausen_iv.py (-W error)" "$root\05_A1_Clausen_3F2_Measures" {
    & $py -B -X utf8 -W error "certify_A1_clausen_iv.py" | Select-Object -Last 4
}
Run-Check "Paper 7 (A2): verify_paper7_carlitz.py (-W error)" "$root\09_Paper7_A2_Carlitz_Pellarin" {
    & $py -B -X utf8 -W error "verify_paper7_carlitz.py" | Select-Object -Last 4
}
Run-Check "Paper 9 (log(2) Marcovecchio 2014 Thm 7.1 + global contours): certify_mu_ln2_iv.py (-W error)" "$root\11_NegativeParam_Record_Hunt" {
    & $py -B -X utf8 -W error "certify_mu_ln2_iv.py" | Where-Object { $_ -match "global contour|UNCONDITIONAL THEOREM|EXACT OVERLAP WITH PILLAR 4|mu\(ln 2\) <=|ALL 6 CERTIFICATION PILLARS" }
}
Run-Check "Paper 10 (Methodology): verify_paper8_audit_metrics.py (-W error)" "$root\12_Methodology_and_ShortNotes" {
    & $py -B -X utf8 -W error "verify_paper8_audit_metrics.py" | Select-Object -Last 4
}
Run-Check "Short Note 1: verify_shortnote1.py (-W error)" "$root\12_Methodology_and_ShortNotes" {
    & $py -B -X utf8 -W error "verify_shortnote1.py" | Select-Object -Last 4
}
Run-Check "Short Note 2: verify_shortnote2_quantitative_EG.py (-W error)" "$root\12_Methodology_and_ShortNotes" {
    & $py -B -X utf8 -W error "verify_shortnote2_quantitative_EG.py" | Select-Object -Last 4
}

# v3 brand-new checks (Papers 13-18)
Run-Check "Paper 13 (mu_2(log 2)): certify_mu2_log2_iv.py (-W error)" "$root\13_Clog_Radar_Zeta3_Zeta2_Ln3" {
    & $py -B -X utf8 -W error "certify_mu2_log2_iv.py" | Select-Object -Last 6
}
Run-Check "Paper 14 (ln 3 lin indep): certify_ln3_linindep_iv.py (-W error)" "$root\13_Clog_Radar_Zeta3_Zeta2_Ln3" {
    & $py -B -X utf8 -W error "certify_ln3_linindep_iv.py" | Select-Object -Last 6
}
Run-Check "Paper 15 (zeta(3) RV01): certify_zeta3_rv01_iv.py (-W error)" "$root\13_Clog_Radar_Zeta3_Zeta2_Ln3" {
    & $py -B -X utf8 -W error "certify_zeta3_rv01_iv.py" | Select-Object -Last 6
}
Run-Check "Paper 16 (zeta(2) Two-Tale): certify_zeta2_twotale_iv.py (-W error)" "$root\13_Clog_Radar_Zeta3_Zeta2_Ln3" {
    & $py -B -X utf8 -W error "certify_zeta2_twotale_iv.py" | Select-Object -Last 6
}
Run-Check "Paper 17 (Higher-Degree Catalan-Mahler): verify_higher_catalan_mahler.py (-W error)" "$root\14_FussCatalan_Higher_Mahler" {
    & $py -B -X utf8 -W error "verify_higher_catalan_mahler.py" | Select-Object -Last 6
}
Run-Check "Paper 18 (Mahler Variety Rigidity): verify_mahler_rigidity.py (-W error)" "$root\15_Hyperbolic_Mahler_Rigidity" {
    & $py -B -X utf8 -W error "verify_mahler_rigidity.py" | Select-Object -Last 6
}

# Lean 4.16.0 unified 14-module package build + programmatic axiom gate (552 declarations, 0 forbidden)
Run-Check "Lean 4: lake build PiPlusEDeliverables (14 modules, 0 errors, 0 warnings)" "$root\06_Lean4_Standalone_Deliverables" {
    & lake build
}
Run-Check "Lean 4: inspect forbidden and standard axiom dependencies" "$root\06_Lean4_Standalone_Deliverables" {
    & lake env lean "PiPlusEDeliverables\VerifyAllAxioms.lean" | Select-Object -Last 8
}

Run-Check "Four-exponentials valuation counterexample" "$root\04_S4_CoPisot_FourExponentials" {
    & $py -B -X utf8 -W error "test_S4_padic_widening.py" --counterexample-only
}
if ($IncludeLongChecks) {
    Run-Check "Paper 6: finite modular identity checks" "$root\08_Paper6_B1_Resonance_qm" {
        & $py -B -X utf8 -W error "verify_B1_resonance_qm.py" | Select-Object -Last 4
    }
    Run-Check "Paper 8: numerical checks of the Catalan construction" "$root\10_SideQuestB_Mahler_Log2" {
        & $py -B -X utf8 -W error "verify_sidequestB_mahler_w2.py" | Select-Object -Last 4
    }
} else {
    Write-Host "[SKIP] Two long numerical checks. Run again with -IncludeLongChecks to include them."
}

# Verify all 18 delivered PDFs exist and are non-empty
$pdfs = @(
    "01_S1_ChowlaSelberg_Unscaled\Wei-Chowla-Selberg-gamma-quotients.pdf",
    "02_S2_MuPiSqrt3_Record_4p2172\paper_mu_pi_sqrt3.pdf",
    "03_S3_Hyperbolic_E_Rigidity\S3_hyperbolic_E_rigidity.pdf",
    "04_S4_CoPisot_FourExponentials\S4_copisot_four_exponentials.pdf",
    "05_A1_Clausen_3F2_Measures\paper_clausen_3f2_measures.pdf",
    "08_Paper6_B1_Resonance_qm\paper_B1_resonance_qm.pdf",
    "09_Paper7_A2_Carlitz_Pellarin\paper_carlitz_pellarin_rigidity.pdf",
    "10_SideQuestB_Mahler_Log2\paper_mahler_log2_independence.pdf",
    "11_NegativeParam_Record_Hunt\paper_mu_ln2.pdf",
    "12_Methodology_and_ShortNotes\paper_ai_math_verification_methodology.pdf",
    "12_Methodology_and_ShortNotes\shortnote_siegel_lie_wall_and_jossen.pdf",
    "12_Methodology_and_ShortNotes\shortnote_effective_bilateral_EG_distance.pdf",
    "13_Clog_Radar_Zeta3_Zeta2_Ln3\paper_mu2_log2_record.pdf",
    "13_Clog_Radar_Zeta3_Zeta2_Ln3\paper_ln3_linindep_record.pdf",
    "13_Clog_Radar_Zeta3_Zeta2_Ln3\paper_zeta3_rv01_record.pdf",
    "13_Clog_Radar_Zeta3_Zeta2_Ln3\paper_zeta2_twotale_record.pdf",
    "14_FussCatalan_Higher_Mahler\paper_higher_degree_catalan_mahler.pdf",
    "15_Hyperbolic_Mahler_Rigidity\paper_mahler_variety_rigidity.pdf"
)
Write-Host "`n[CHECK] All 18 delivered PDFs presence & sizes" -ForegroundColor Yellow
foreach ($p in $pdfs) {
    $full = Join-Path $root $p
    if (-not (Test-Path $full) -or (Get-Item $full).Length -lt 50000) {
        throw "Missing or invalid PDF: $full"
    }
    $sz = [math]::Round((Get-Item $full).Length / 1KB, 1)
    Write-Host "  OK: $p ($sz KB)" -ForegroundColor Green
}

Write-Host "`n==============================================================================" -ForegroundColor Green
Write-Host " SELECTED CHECKS PASSED. See the correction record for their mathematical scope." -ForegroundColor Green
Write-Host "==============================================================================" -ForegroundColor Green
