# One-shot verification: lake build + no-sorry scan + #print axioms
# Usage: pwsh -ExecutionPolicy Bypass -File tools/verify.ps1
$ErrorActionPreference = 'Continue'
$root = Split-Path -Parent $PSScriptRoot
$bin = Join-Path $root 'toolchain/lean-4.36.0-windows/bin'
$env:PATH = "$bin;" + $env:PATH
Set-Location $root
New-Item -ItemType Directory -Force -Path (Join-Path $root 'artifacts') | Out-Null
$log = Join-Path $root 'artifacts/verify.log'
Set-Content -Path $log -Value "" -Encoding utf8
function Log($s) { $s | Out-File -FilePath $log -Append -Encoding utf8; Write-Output $s }

Log "# Lean4 math formalization - verification log"
Log ("time: " + (Get-Date -Format 'yyyy-MM-dd HH:mm:ss'))
Log ""
Log "## 1. lake build"
& "$bin/lake.exe" build 2>&1 | Tee-Object -FilePath $log -Append
Log ("build exit = " + $LASTEXITCODE)
Log ""
Log "## 2. source files and line counts"
Get-ChildItem -Path 'Proofs/*.lean' | ForEach-Object {
  $n = (Get-Content $_.FullName).Count
  Log ("  " + $_.Name + ": " + $n + " lines")
}
$total = (Get-ChildItem -Path 'Proofs/*.lean' | ForEach-Object { (Get-Content $_.FullName).Count } | Measure-Object -Sum).Sum
Log ("  total: " + $total + " lines")
$thm = (Select-String -Path 'Proofs/*.lean' -Pattern '^(private )?(theorem|def|inductive) ').Count
Log ("  theorem/def/inductive declarations: " + $thm)
Log ""
Log "## 3. forbidden keyword scan (sorry / admit / native_decide / bare axiom)"
$hits = Select-String -Path 'Proofs/*.lean','tools/*.lean','Proofs.lean' -Pattern '\bsorry\b|\badmit\b|native_decide|^axiom '
if ($hits) { $hits | ForEach-Object { Log ("  HIT " + $_.Filename + ":" + $_.LineNumber + " " + $_.Line.Trim()) } }
else { Log "  OK: no sorry / admit / native_decide / new axiom found" }
Log ""
Log "## 4. #print axioms (all main theorems)"
& "$bin/lake.exe" env lean verify/Axioms.lean 2>&1 | Tee-Object -FilePath $log -Append
Log ("axioms exit = " + $LASTEXITCODE)
Log ""
Log "## 5. independent kernel replay (leanchecker)"
$env:LEAN_PATH = Join-Path $root '.lake/build/lib/lean'
& "$bin/leanchecker.exe" Proofs 2>&1 | Tee-Object -FilePath $log -Append
Log ("leanchecker exit = " + $LASTEXITCODE)
Log ""
Log "## 6. conclusion"
Log "  If build/axioms exit=0 and no HIT above, every theorem is kernel-checked."
