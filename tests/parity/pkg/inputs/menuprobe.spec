Name:           menuprobe
Version:        1.0
Release:        1
Summary:        Fixture for MenuXDGCheck -j invariance guard (issue #1627)
License:        MIT
BuildArch:      noarch

%description
Fixture for the partition-invariance guard: the -app subpackage ships
two desktop files, one whose Exec binary and Icon a sibling package
provides (under a hard Requires edge) and one whose binary and icon no
package provides; the source RPM gates the verdict.

%package -n menuprobe-app
Summary:        Menu fixture (app subpackage)
Requires:       menuprobe

%description -n menuprobe-app
App subpackage of the MenuXDGCheck fixture: ships the desktop files
whose Exec/Icon the guard judges.

%install
mkdir -p %{buildroot}/usr/bin
cat > %{buildroot}/usr/bin/menuprobe-bin <<'EOF'
#!/bin/sh
exit 0
EOF
chmod 0755 %{buildroot}/usr/bin/menuprobe-bin
mkdir -p %{buildroot}/usr/share/icons/hicolor/48x48/apps
echo "icon placeholder" > %{buildroot}/usr/share/icons/hicolor/48x48/apps/menuprobe.png
mkdir -p %{buildroot}/usr/share/applications
cat > %{buildroot}/usr/share/applications/menuprobe.desktop <<'EOF'
[Desktop Entry]
Type=Application
Name=Test
Exec=menuprobe-bin
Icon=/usr/share/icons/hicolor/48x48/apps/menuprobe.png
EOF
cat > %{buildroot}/usr/share/applications/menuprobe-missing.desktop <<'EOF'
[Desktop Entry]
Type=Application
Name=Test
Exec=menuprobe-missing
Icon=/usr/share/icons/hicolor/48x48/apps/missing.png
EOF

%files
%defattr(-,root,root,-)
/usr/bin/menuprobe-bin
/usr/share/icons/hicolor/48x48/apps/menuprobe.png

%files -n menuprobe-app
%defattr(-,root,root,-)
/usr/share/applications/menuprobe.desktop
/usr/share/applications/menuprobe-missing.desktop

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the MenuXDGCheck partition-invariance guard.
