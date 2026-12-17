param([Parameter(Mandatory=$true)][string]$Checker)
$ErrorActionPreference = 'Stop'
foreach ($line in Get-Content -LiteralPath (Join-Path $PSScriptRoot 'SHA256.txt')) {
    $digest, $file = $line -split '  ', 2
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $PSScriptRoot $file)).Hash -ne $digest) {
        throw "Hash mismatch for $file"
    }
}
$src = Join-Path $PSScriptRoot 'SidonEntropy.lean'
$out = & node $Checker --strict $src -D warningAsError=true
$exitcode = $LASTEXITCODE
$out
if ($exitcode -ne 0) { throw "Lean checker exited with $exitcode" }
$required = @('minEntropy','renyiStrict','globalFormula','uniqueDenominator','roundedMaximum','strictRounding','noHeterogeneousTie','allMaximizers')
foreach ($name in $required) {
    if ($out -notcontains "'Direct.$name' depends on axioms: [propext, Classical.choice, Quot.sound]") {
        throw "Missing or unexpected dependencies for $name"
    }
}
if ($out -match 'sorryAx') { throw 'Unfinished proof detected' }
$saved = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'SidonEntropy.log')
if ($saved.Count -ne 47 -or ($out -join "`n") -cne ($saved -join "`n")) {
    throw 'Dependency report differs from the archived audit'
}
Write-Output 'PASS (47 dependency reports)'
