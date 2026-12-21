# Installs the `entia` developer tool on Windows: builds it once and puts
# entia.exe in %USERPROFILE%\.cargo\bin, which rustup already added to PATH.
# Run from anywhere:  powershell -ExecutionPolicy Bypass -File scripts\install.ps1
# Run it again after pulling changes to update the tool.
# It is deliberately chatty: every step is announced, cargo shows its own
# progress, and each step reports how long it took.
$ErrorActionPreference = "Stop"
$repo = Split-Path -Parent $PSScriptRoot
$started = Get-Date

function Step($text) {
    Write-Host ""
    Write-Host ("[{0:HH:mm:ss}] == {1}" -f (Get-Date), $text) -ForegroundColor Cyan
}
function Info($text) { Write-Host "             $text" }
function Warn($text) { Write-Host "             $text" -ForegroundColor Yellow }
function Took($since) {
    $t = (Get-Date) - $since
    Info ("(took {0}m {1:00}s)" -f [int][math]::Floor($t.TotalMinutes), $t.Seconds)
}
function Found($name, $command) {
    $c = Get-Command $command -ErrorAction SilentlyContinue
    if ($c) { Info "found    $name ($($c.Source))"; return $true }
    Warn "MISSING  $name"
    return $false
}

Step "Installing the entia developer tool from $repo"

Step "Step 1: looking for Rust (cargo)"
if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) {
    Warn "cargo was not found, so entia cannot be built here."
    # No Rust: use a prebuilt bin\entia.exe when there is one (it is not in
    # git and may be older than the sources).
    $prebuilt = Join-Path $repo "bin\entia.exe"
    Step "Step 2: looking for a prebuilt entia.exe at $prebuilt"
    if (-not (Test-Path $prebuilt)) {
        Warn "There is no prebuilt entia.exe either."
        Write-Host "Rust is not installed. Install it from https://rustup.rs (pick the defaults), open a new terminal, and run this script again."
        exit 1
    }
    Info ("found it, last changed {0}. It may be older than the sources." -f (Get-Item $prebuilt).LastWriteTime)
    $target = Join-Path $env:USERPROFILE ".entia\bin"
    Step "Step 3: copying it to $target"
    New-Item -ItemType Directory -Force $target | Out-Null
    Copy-Item $prebuilt $target -Force
    Step "Step 4: making sure $target is on your PATH"
    $path = [Environment]::GetEnvironmentVariable("Path", "User")
    if (-not (($path -split ";") -contains $target)) {
        [Environment]::SetEnvironmentVariable("Path", "$path;$target", "User")
        Info "added it to your user PATH"
    } else {
        Info "it already was"
    }
    Step "Done"
    Write-Host "Installed the prebuilt entia.exe in $target. Open a new terminal, then:"
    Write-Host "  cd $repo\examples\orders"
    Write-Host "  entia run shipOrder"
    exit 0
}
Info "found    $((& cargo --version) -join ' ')"
Info "found    $((& rustc --version) -join ' ')"

# The repo pins its Rust version in rust-toolchain.toml. Name that version on
# the cargo command line (cargo +<version>) so rustup does not warn that the
# pin "implicitly overrode" the default toolchain. Same Rust either way.
$tc = @()
$pin = Select-String -Path (Join-Path $repo "rust-toolchain.toml") -Pattern '^\s*channel\s*=\s*"([^"]+)"' -ErrorAction SilentlyContinue | Select-Object -First 1
if ($pin -and (Get-Command rustup -ErrorAction SilentlyContinue)) {
    $channel = $pin.Matches[0].Groups[1].Value
    $tc = @("+$channel")
    Info "using    Rust $channel (pinned in rust-toolchain.toml)"
    if (-not ((& rustup toolchain list) -match "^$([regex]::Escape($channel))-")) {
        Info "Rust $channel is not installed yet; installing it with rustup."
        $ErrorActionPreference = "Continue"
        & rustup toolchain install $channel --profile minimal --component rustfmt --component clippy
        $ErrorActionPreference = "Stop"
        if ($LASTEXITCODE -ne 0) { Warn "rustup could not install Rust $channel."; exit $LASTEXITCODE }
    }
}

Step "Step 2: checking what the Z3 prover build needs"
# CMake and Python are only needed to compile Z3 itself. When an earlier run
# already compiled it (its library is in the cargo target folder), cargo reuses
# it, so only the Visual Studio C++ build tools (for linking) are still needed.
$crate = Join-Path $repo "crates\entia_cli"
$z3built = Test-Path (Join-Path $repo "target\release\build\z3-sys-*\out\lib\*z3*.lib")
$ok = $true
if ($z3built) {
    Info "Z3 was already built by an earlier run, so CMake and Python are not needed."
} else {
    Info "Z3 has not been built yet, so it will be compiled from source; that needs"
    Info "CMake, Python and the Visual Studio C++ build tools."
    if (-not (Found "CMake" "cmake")) { $ok = $false }
    if (-not ((Found "Python" "python") -or (Found "Python (py launcher)" "py"))) { $ok = $false }
}
$vswhere = Join-Path ${env:ProgramFiles(x86)} "Microsoft Visual Studio\Installer\vswhere.exe"
$vc = $null
if (Test-Path $vswhere) {
    $vc = & $vswhere -latest -products * -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath
}
if ($vc) { Info "found    Visual Studio C++ build tools ($vc)" } else { Warn "MISSING  Visual Studio C++ build tools ('Desktop development with C++')"; $ok = $false }
if ($ok) {
    Info "Everything the prover needs looks present."
} else {
    Warn "Something the prover needs looks missing, so the build with the prover will"
    Warn "probably fail. The script will then build entia WITHOUT the prover instead."
}

Step "Step 3: building entia WITH the Z3 prover"
Info "command: cargo $tc install --path $crate --locked --force"
if ($z3built) {
    Info "Z3 was built before, so this should be fairly quick."
} else {
    Info "This looks like the first build: Z3 is compiled from source, which can take"
    Info "30 minutes or more. While the bar below says 'z3-sys(build)' it is compiling Z3;"
    Info "it is not stuck even if nothing moves for a long time."
}
Info "cargo's own output follows:"
Write-Host ""
$ErrorActionPreference = "Continue"
$t = Get-Date
cargo @tc install --path $crate --locked --force
$withProver = ($LASTEXITCODE -eq 0)
Write-Host ""
if ($withProver) {
    Info "Build with the prover succeeded."
    Took $t
} else {
    # Z3 needs CMake, the Visual Studio C++ build tools and Python. Without
    # them, install the tool without the prover so that everything else works.
    Warn "The build with the prover FAILED (cargo exit code $LASTEXITCODE, see the messages above)."
    Took $t
    Step "Step 4: FALLING BACK to building entia WITHOUT the prover (--no-default-features)"
    Info "command: cargo $tc install --path $crate --locked --force --no-default-features"
    Info "cargo's own output follows:"
    Write-Host ""
    $t = Get-Date
    cargo @tc install --path $crate --locked --force --no-default-features
    if ($LASTEXITCODE -ne 0) {
        Warn "The build without the prover failed too (cargo exit code $LASTEXITCODE). Nothing was installed."
        exit $LASTEXITCODE
    }
    Write-Host ""
    Info "Build without the prover succeeded."
    Took $t
}
$ErrorActionPreference = "Stop"

Step "Checking the installed tool"
$exe = Get-Command entia -ErrorAction SilentlyContinue
if ($exe) { Info "entia is at $($exe.Source)" } else { Info "entia is not on PATH in this window yet; open a new terminal." }

Step "Done"
$total = (Get-Date) - $started
Write-Host ("Total time: {0}m {1:00}s" -f [int][math]::Floor($total.TotalMinutes), $total.Seconds)
if (-not $withProver) {
    Write-Host ""
    Write-Host "Installed WITHOUT the prover: programs with 'invariant' in a value or 'requires' on a function are refused." -ForegroundColor Yellow
    Write-Host "To get the prover, install CMake (https://cmake.org/download, tick 'add to PATH'), the 'Desktop development with C++' part of Visual Studio Build Tools, and Python, then run this script again." -ForegroundColor Yellow
}
Write-Host ""
Write-Host "Installed. Try it (in a new terminal if 'entia' is not found):"
Write-Host "  cd $repo\examples\orders"
Write-Host "  entia run"
Write-Host "  entia run shipOrder"
