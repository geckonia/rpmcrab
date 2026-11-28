Name:           spellprobe
Version:        1.0
Release:        1
Summary:        Fixture with a rpmcrab word
License:        MIT
BuildArch:      noarch
URL:            https://example.com/spellprobe

%description
Fixture for the spelling credit.

%package -n spellprobe-bin
Summary:        Spelling fixture (program credit)

%description -n spellprobe-bin
The program credit package for the spelling fixture.

%install
mkdir -p %{buildroot}/usr/share/doc/spellprobe
echo "spellprobe documentation placeholder" > %{buildroot}/usr/share/doc/spellprobe/README
mkdir -p %{buildroot}/usr/bin
cat > %{buildroot}/usr/bin/rpmcrab <<'EOF'
#!/bin/sh
exit 0
EOF
chmod 0755 %{buildroot}/usr/bin/rpmcrab

%files
%defattr(-,root,root,-)
/usr/share/doc/spellprobe/README

%files -n spellprobe-bin
%defattr(-,root,root,-)
/usr/bin/rpmcrab

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the TagsCheck spelling partition-invariance guard.
