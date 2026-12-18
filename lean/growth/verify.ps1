param([Parameter(Mandatory=$true)][string]$Checker)
$ErrorActionPreference = 'Stop'
foreach ($line in Get-Content -LiteralPath (Join-Path $PSScriptRoot 'SHA256.txt')) {
    $digest, $file = $line -split '  ', 2
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $PSScriptRoot $file)).Hash -ne $digest) {
        throw "Hash mismatch for $file"
    }
}
$src = Join-Path $PSScriptRoot 'Proportional.lean'
$out = & node $Checker $src --strict -D warningAsError=true
$exitcode = $LASTEXITCODE
$out
if ($exitcode -ne 0) { throw "Lean checker exited with $exitcode" }
if ($out -match 'sorryAx') { throw 'Unfinished proof detected' }
$saved = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'Proportional.log')
foreach ($row in $out) {
    if ($row -cnotmatch "^'[^']+' depends on axioms: \[propext(, Classical.choice, Quot.sound)?\]$") {
        throw "Unexpected dependencies or output in $row"
    }
}
if ($saved.Count -ne 74 -or ($out -join '|') -cne ($saved -join '|')) {
    throw 'Dependency report differs from the archived audit'
}
Write-Output 'PASS (74 dependency reports)'

