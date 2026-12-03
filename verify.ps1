$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    & lake build *> verification/build.txt
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed; see verification/build.txt' }
    & lake env lean verification/Audit.lean *> verification/axioms.txt
    if ($LASTEXITCODE -ne 0) { throw 'Axiom audit failed; see verification/axioms.txt' }
    $auditLines = Get-Content -LiteralPath verification/axioms.txt
    $audited = @($auditLines | Where-Object { $_ -match "does not depend on any axioms|depends on axioms:" })
    $expected = @(Get-Content -LiteralPath verification/declarations.json -Raw | ConvertFrom-Json).Count
    if ($audited.Count -ne $expected) { throw "Expected $expected audit entries, got $($audited.Count)" }
    foreach ($auditLine in $audited) {
        if ($auditLine -match 'depends on axioms: \[(.*)\]') {
            foreach ($axiomName in ($Matches[1] -split ', ')) {
                if ($axiomName -notin @('propext', 'Classical.choice', 'Quot.sound')) {
                    throw "Unexpected axiom: $axiomName"
                }
            }
        }
    }
    Write-Output "Verified build and $expected declarations. Only propext, Classical.choice, Quot.sound are allowed."
} finally {
    Pop-Location
}
