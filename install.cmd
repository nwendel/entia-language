@echo off
rem Installs the `entia` developer tool. Double-click it, or run `install` in this folder.
powershell -NoProfile -ExecutionPolicy Bypass -File "%~dp0scripts\install.ps1"
echo %cmdcmdline% | find /i "%~0" >nul && pause
