Name:           pkgconfigprobe
Version:        1.0
Release:        1
Summary:        Fixture for PkgConfigCheck -j invariance guard (issue #1627)
License:        MIT
BuildArch:      noarch

%description
Fixture for the partition-invariance guard: the -devel subpackage ships
two .pc files, one whose -l token a sibling library provides and one
whose library only a versioned soname covers; the source RPM gates the
verdict.

%package -n pkgconfigprobe-devel
Summary:        Pkg-config fixture (devel subpackage)

%description -n pkgconfigprobe-devel
Devel subpackage of the PkgConfigCheck fixture: ships the foo/bar .pc
files whose -l tokens the guard judges.

%install
mkdir -p %{buildroot}/usr/lib64/pkgconfig
cat > %{buildroot}/usr/lib64/pkgconfig/foo.pc <<'EOF'
prefix=/usr
libdir=${prefix}/lib64
Name: foo
Description: fixture
Version: 1.0
Libs: -L${libdir} -lfoo
EOF
cat > %{buildroot}/usr/lib64/pkgconfig/bar.pc <<'EOF'
prefix=/usr
libdir=${prefix}/lib64
Name: bar
Description: fixture
Version: 1.0
Libs: -L${libdir} -lbar
EOF
mkdir -p %{buildroot}/usr/lib64
echo "foo library placeholder" > %{buildroot}/usr/lib64/libfoo.so
echo "bar library placeholder" > %{buildroot}/usr/lib64/libbar.so.1

%files
%defattr(-,root,root,-)
/usr/lib64/libfoo.so
/usr/lib64/libbar.so.1

%files -n pkgconfigprobe-devel
%defattr(-,root,root,-)
/usr/lib64/pkgconfig/foo.pc
/usr/lib64/pkgconfig/bar.pc

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the PkgConfigCheck partition-invariance guard.
