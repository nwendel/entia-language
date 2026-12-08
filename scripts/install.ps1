# Installs the `entia` developer tool on Windows: builds it once and puts
# entia.exe in %USERPROFILE%\.cargo\bin, which rustup already added to PATH.
# Run from anywhere:  powershell -ExecutionPolicy Bypass -File scripts\install.ps1
# Run it again after pulling changes to update the tool.
$ErrorActionPreference = "Stop"
$repo = Split-Path -Parent $PSScriptRoot

if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) {
    # No Rust: use a prebuilt bin\entia.exe when there is one (it is not in
    # git and may be older than the sources).
    $prebuilt = Join-Path $repo "bin\entia.exe"
    if (-not (Test-Path $prebuilt)) {
        Write-Host "Rust is not installed. Install it from https://rustup.rs (pick the defaults), open a new terminal, and run this script again."
        exit 1
    }
    $target = Join-Path $env:USERPROFILE ".entia\bin"
    New-Item -ItemType Directory -Force $target | Out-Null
    Copy-Item $prebuilt $target -Force
    $path = [Environment]::GetEnvironmentVariable("Path", "User")
    if (-not (($path -split ";") -contains $target)) {
        [Environment]::SetEnvironmentVariable("Path", "$path;$target", "User")
    }
    Write-Host "Installed the prebuilt entia.exe in $target. Open a new terminal, then:"
    Write-Host "  cd $repo\examples\orders"
    Write-Host "  entia run shipOrder"
    exit 0
}

Write-Host "Building entia. The first build also builds the Z3 prover from source, which can take 30 minutes or more; later builds are quick."
$ErrorActionPreference = "Continue"
cargo install --path (Join-Path $repo "crates\entia_cli") --locked --force --quiet
$withProver = ($LASTEXITCODE -eq 0)
if (-not $withProver) {
    # Z3 needs CMake, the Visual Studio C++ build tools and Python. Without
    # them, install the tool without the prover so that everything else works.
    Write-Host ""
    Write-Host "The build with the prover failed (see the messages above). Building without it..."
    cargo install --path (Join-Path $repo "crates\entia_cli") --locked --force --quiet --no-default-features
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    Write-Host ""
    Write-Host "Installed WITHOUT the prover: programs with 'invariant' in a value or 'requires' on a function are refused."
    Write-Host "To get the prover, install CMake (https://cmake.org/download, tick 'add to PATH'), the 'Desktop development with C++' part of Visual Studio Build Tools, and Python, then run this script again."
}
$ErrorActionPreference = "Stop"

Write-Host ""
Write-Host "Installed. Try it (in a new terminal if 'entia' is not found):"
Write-Host "  cd $repo\examples\orders"
Write-Host "  entia run"
Write-Host "  entia run shipOrder"
