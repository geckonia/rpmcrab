Name:           sourceprobe
Version:        1.0
Release:        1
Summary:        Fixture for SourceCheck -j invariance guard (issue #1627)
License:        MIT
BuildArch:      noarch
Source0:        prebuilt-true

%description
Fixture for the partition-invariance guard: the source RPM carries a
prebuilt binary as a source, and the main binary package ships the
same bytes — that fires prebuilt-binary-shipped. The -false
subpackage ships a different binary (the build container's
/bin/false, copied in %install, not a source), whose bytes match no
source in the run, so it stays quiet. (The source is the pinned
prebuilt-true blob committed beside the spec; the binary payload
keeps its bytes.)

%package -n sourceprobe-false
Summary:        Source fixture (differing binary)

%description -n sourceprobe-false
Binary package of the SourceCheck fixture: ships a binary whose
bytes differ from every source in the run.

%install
mkdir -p %{buildroot}/usr/bin
cp %{SOURCE0} %{buildroot}/usr/bin/sourceprobe-true
cp /bin/false %{buildroot}/usr/bin/sourceprobe-false
chmod 0755 %{buildroot}/usr/bin/sourceprobe-true %{buildroot}/usr/bin/sourceprobe-false

%files
%defattr(-,root,root,-)
/usr/bin/sourceprobe-true

%files -n sourceprobe-false
%defattr(-,root,root,-)
/usr/bin/sourceprobe-false

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the SourceCheck partition-invariance guard.
