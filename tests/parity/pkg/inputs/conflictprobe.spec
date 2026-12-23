Name:           conflictprobe
Version:        1.0
Release:        1
Summary:        Fixture for FileConflictsCheck partition guard
License:        MIT
BuildArch:      noarch

%description
Fixture for the partition-invariance guard: the main package and the
-devel subpackage ship the same path with identical content but
differing mode (0644 vs 0600); the
source RPM gates the verdict.

%package -n conflictprobe-devel
Summary:        File conflict fixture (devel subpackage)

%description -n conflictprobe-devel
Devel subpackage of the FileConflictsCheck fixture: ships the shared
path with identical content but mode 0600, against the main
package's 0644 — a mode conflict.

%install
mkdir -p %{buildroot}/usr/share/conflictprobe
echo "main content" > %{buildroot}/usr/share/conflictprobe/shared.txt

%files
%defattr(-,root,root,-)
/usr/share/conflictprobe/shared.txt

%files -n conflictprobe-devel
%defattr(-,root,root,-)
%attr(0600,root,root) /usr/share/conflictprobe/shared.txt

%changelog
* Wed Dec 23 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the FileConflictsCheck partition-invariance guard.
