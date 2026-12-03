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

Write-Host "Building entia (the first build takes a few minutes)..."
cargo install --path (Join-Path $repo "crates\entia_cli") --locked --force --quiet
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host ""
Write-Host "Installed. Try it (in a new terminal if 'entia' is not found):"
Write-Host "  cd $repo\examples\orders"
Write-Host "  entia run"
Write-Host "  entia run shipOrder"
