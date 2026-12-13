# H-SC — formal proof companion

This companion accompanies *Exact Scale–Time Observability Thresholds in Local Dynamical Systems*, version 1.0. It contains the unchanged Lean modules from the formalization and the instructions for checking them. See the [package overview](../README.md) and [rights information](../LICENSES.md).

## Scope
The central declarations are in HSC/Main.lean. They classify the exact earliest departure-count distinction for the SC class and Full/Sym panels. HSC_blind quantifies over all seeds and positive transitions below the threshold; HSC_causal covers earlier transitions at every scale; HSC_attain and attain_counts supply the symmetric witness and exact counts; HSC_exact and HSC_scale_minima give the horizons and minima. HSC_main_raw and HSC_main_fin expose the raw and finite-alphabet versions; raw_iff_sc establishes the equivalence. HSC/Bridge.lean provides the second proof route using the earlier arithmetic argument. HSC/Checks.lean contains closed checks, not hypotheses of the general theorem. HSC/Report.lean prints types and axiom dependencies.

The theorem concerns a common initial configuration, a single L/R contrast, fixed-point-free successor map, labelled ring, synchronous updates, the specified active short cycle, and departures from the old observed symbol. N=n+1 in Lean, and readout at t uses the state after t-1 steps. No general claim about state reconstruction, other panels or all observation channels is made.

## Files
- HSC/{Basic,Dynamics,Orbit,Blind,Attain,Main,Bridge,Checks,Report}.lean
- lean-toolchain (Lean 4.36.0; only Init and local modules)
- SOURCES.sha256 (SHA-256 of those ten canonical files)
- this English reproduction guide

No build products, private research records or environment logs are required. The source checksums are from the frozen formal proof package; the guide is new. Use a disposable copy of the directory, not the original release.

## Reproduction on native Windows
Install Lean 4.36.0 by your usual authorized method, including leanchecker; the source package does not install software. The verified native toolchain used commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Point HSC_LEAN_TOOLCHAIN at the directory containing bin and lib/lean. The following PowerShell sequence reproduces the observed build/check procedure; run from the root of a fresh disposable copy, where build and logs do not exist. The working directory must be writable. For another platform the analogous commands use the platform's executable suffix and LEAN_PATH separator; that platform has not been tested here.

~~~powershell
$ErrorActionPreference='Stop'
$root=(Get-Location).Path
$tc=$env:HSC_LEAN_TOOLCHAIN
if(!$tc){throw 'Set HSC_LEAN_TOOLCHAIN first'}
$lean=Join-Path $tc 'bin\lean.exe'
$chk=Join-Path $tc 'bin\leanchecker.exe'
$ver=(& $lean --version | Out-String)
if($LASTEXITCODE -ne 0 -or $ver -notmatch 'version 4\.36\.0' -or
   $ver -notmatch '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'){
    throw "Unexpected Lean version: $ver"
}
foreach($line in Get-Content -LiteralPath 'SOURCES.sha256'){
    $h,$p=$line -split '  ',2
    if((Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash -ne $h){
        throw "Source checksum mismatch: $p"
    }
}
if((Test-Path 'build') -or (Test-Path 'logs')){
    throw 'Use a fresh disposable copy'
}
New-Item -ItemType Directory -Path 'build\HSC','logs' | Out-Null
$env:LEAN_PATH="$(Join-Path $root 'build');$(Join-Path $tc 'lib\lean')"
$mods='Basic','Dynamics','Orbit','Blind','Attain','Main','Bridge','Checks'
$ErrorActionPreference='Continue'
foreach($m in $mods){
    & $lean --root=. -o "build/HSC/$m.olean" "HSC/$m.lean" *> "logs/build-$m.txt"
    if($LASTEXITCODE -ne 0){throw "Build failed: $m"}
}
& $lean --root=. HSC/Report.lean *> logs/report-axioms.txt
if($LASTEXITCODE -ne 0){throw 'Report failed'}
foreach($m in $mods){
    & $chk "HSC.$m" *> "logs/checker-$m.txt"
    if($LASTEXITCODE -ne 0){throw "Kernel replay failed: $m"}
}
& $chk HSC.NoSuchModuleX *> logs/checker-negative.txt
if($LASTEXITCODE -eq 0){throw 'Negative control unexpectedly passed'}
$rows=@(Select-String -LiteralPath 'logs/report-axioms.txt' -Pattern 'depends on axioms')
$ax=@(foreach($row in $rows){
    if($row.Line -match 'axioms: \[(.*?)\]'){
        $Matches[1] -split ',' | ForEach-Object {$_.Trim()}
    }
}) | Sort-Object -Unique
if($rows.Count -ne 59 -or
   @($ax|Where-Object {$_ -notin @('propext','Classical.choice','Quot.sound')}).Count -gt 0){
    throw 'Unexpected axiom report'
}
if(Select-String -LiteralPath 'logs/report-axioms.txt' -Pattern 'sorryAx'){
    throw 'sorryAx in report'
}
if(Select-String -Path 'HSC\*.lean' -Pattern '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|trustCompiler|implemented_by|@\[\s*extern'){
    throw 'Forbidden source pattern'
}
"OK: $($rows.Count) axiom-report rows; axioms=$($ax -join ',')"
~~~

For manuscript v0.1, the initial reproduction used an equivalent sequence of operations; the subsequent non-blind manuscript audit ran the literal PowerShell block above successfully in PowerShell 7.6.11 and Windows PowerShell 5.1 (in a clean session). Start from a clean PowerShell session: Windows PowerShell 5.1 launched from PowerShell 7 may inherit an incompatible PSModulePath. The results were 9/9 successful compilation steps (eight modules plus Report), 8/8 successful leanchecker replays, negative control exit 1, 60 axiom-report entries (59 dependency rows with only Classical.choice, propext and Quot.sound, and one entry with no axioms), and no forbidden source or sorryAx hits. The block counts the 59 dependency rows, not all 60 entries. Version 1.0 retains the same block and formal payload as v0.2. The replay results are inherited from the earlier manuscript preparation and audit. There were 32 existing compiler warnings (deprecated syntax or unused elements), not failures. This verifies the formal source within the stated theorem and toolchain assumptions, not all possible environments, the human manuscript by itself, or a full software security model.

For exact native binary identity, the replayed lean.exe had SHA-256 f567cc855e5f8006f65076bc813711d581edbae54f1d1d138462e7114351b532 and leanchecker.exe had SHA-256 51f6b4098bb0d5b4a4de5c5f8501fac0c53d7236137b3f32d56b7e2717d05853. Other builds of the same version are not expected to share binary hashes. The toolchain/library and kernel remain part of the trust base.
