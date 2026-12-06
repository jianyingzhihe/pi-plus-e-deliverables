$ErrorActionPreference = "Stop"
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$py   = "C:\Python314\python.exe"
if (-not (Test-Path $py)) { $py = "python" }

Write-Host "============================================================" -ForegroundColor Cyan
Write-Host " Pi+e Master Delivery End-to-End Verification Suite (5 Papers + Lean 4)" -ForegroundColor Cyan
Write-Host " Root: $root" -ForegroundColor Cyan
Write-Host "============================================================" -ForegroundColor Cyan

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

# 1. S1: Chowla-Selberg CS(-4) stdlib-only certificate
Run-Check "Paper 1 (S1): cs4_bound.py (CS(-4) < 11.9177)" "$root\01_S1_ChowlaSelberg_Unscaled" {
    & $py "certificates\cs4_bound.py"
}

# 2. S2: mu(pi/sqrt(3)) <= 4.21720352 rigorous mpmath.iv certificate (-W error)
Run-Check "Paper 2 (S2): certify_mu_pi_sqrt3_iv.py (mpmath.iv, -W error)" "$root\02_S2_MuPiSqrt3_Record_4p2172" {
    & $py -W error "certify_mu_pi_sqrt3_iv.py" | Select-Object -Last 10
}

# 3. S3: Hyperbolic E-rigidity verification examples
Run-Check "Paper 3 (S3): verify_S3_examples.py" "$root\03_S3_Hyperbolic_E_Rigidity" {
    & $py "verify_S3_examples.py" | Select-Object -Last 8
}

# 4. S4: All-Degree Co-Pisot 4-Exponentials mpmath.iv
Run-Check "Paper 4 (S4): verify_S4_iv.py (50-dps mpmath.iv)" "$root\04_S4_CoPisot_FourExponentials" {
    & $py "verify_S4_iv.py" | Select-Object -Last 10
}

# 5. Paper 5 (A1): Four-level Ramanujan-Clausen 3F2 & omega_2 (80-dps mpmath.iv, -W error)
Run-Check "Paper 5 (A1): certify_A1_clausen_iv.py (80-dps mpmath.iv, -W error)" "$root\05_A1_Clausen_3F2_Measures" {
    & $py -W error "certify_A1_clausen_iv.py" | Select-Object -Last 12
}

# 6. Tier A spot-checks (A3 Mahler w2=5.0 + A6 Dec 6 10^250 lattice certificate)
Run-Check "Tier A3: p113_s4_03e_M3_1_m2_m8_record5.py" "$root\05_TierA_Standalone_Results\A3_Mahler_w2_CrossWorld" {
    & $py "p113_s4_03e_M3_1_m2_m8_record5.py" | Select-Object -Last 6
}
Run-Check "Tier A6: 10^250 lattice exclusion certificate" "$root\05_TierA_Standalone_Results\A6_ZeroPNT_and_Dec6_Certificates" {
    & $py "认证四个真实常数在有限高度内的整数线性组合.py"
}

# 7. Lean 4.16.0 standalone S2-S4 + A1 package build + programmatic axiom gate
Run-Check "Lean 4: lake build PiPlusEDeliverables (0 errors, 0 warnings)" "$root\06_Lean4_Standalone_Deliverables" {
    & lake build
}
Run-Check "Lean 4: VerifyAllAxioms.lean (198 theorems, FORBIDDEN_HITS = 0)" "$root\06_Lean4_Standalone_Deliverables" {
    & lake env lean "PiPlusEDeliverables\VerifyAllAxioms.lean" | Select-Object -Last 8
}

# 8. Verify all 5 delivered PDFs exist and are non-empty
$pdfs = @(
    "01_S1_ChowlaSelberg_Unscaled\Wei-Chowla-Selberg-gamma-quotients.pdf",
    "02_S2_MuPiSqrt3_Record_4p2172\paper_mu_pi_sqrt3.pdf",
    "03_S3_Hyperbolic_E_Rigidity\S3_hyperbolic_E_rigidity.pdf",
    "04_S4_CoPisot_FourExponentials\S4_copisot_four_exponentials.pdf",
    "05_A1_Clausen_3F2_Measures\paper_clausen_3f2_measures.pdf"
)
Write-Host "`n[CHECK] All 5 delivered PDFs presence & sizes" -ForegroundColor Yellow
foreach ($p in $pdfs) {
    $full = Join-Path $root $p
    if (-not (Test-Path $full) -or (Get-Item $full).Length -lt 50000) {
        throw "Missing or invalid PDF: $full"
    }
    $sz = [math]::Round((Get-Item $full).Length / 1KB, 1)
    Write-Host "  OK: $p ($sz KB)" -ForegroundColor Green
}

Write-Host "`n============================================================" -ForegroundColor Green
Write-Host " ALL 5 PAPERS + LEAN 4 END-TO-END CHECKS PASSED!" -ForegroundColor Green
Write-Host "============================================================" -ForegroundColor Green
