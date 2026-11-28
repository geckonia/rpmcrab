Name:           libdepprobe
Version:        1.0
Release:        1
Summary:        Fixture for LibraryDependencyCheck -j invariance guard (issue #1627)
License:        MIT
BuildArch:      noarch

%description
Fixture for the partition-invariance guard, mirroring the captured
libdep-devel case: the -devel subpackage ships an unversioned .so
symlink whose versioned target no package ships on its own; the
sibling lib package ships the target, and the devel requires the
sibling by name, which credits the link.

%package -n libdepprobe-devel
Summary:        Library dependency fixture (devel subpackage)
Requires:       libdepprobe

%description -n libdepprobe-devel
Devel subpackage of the LibraryDependencyCheck fixture: ships the
unversioned libdepprobe.so symlink whose target the guard judges.

%install
mkdir -p %{buildroot}/usr/lib64
echo "libdepprobe library placeholder" > %{buildroot}/usr/lib64/libdepprobe.so.1
ln -s libdepprobe.so.1 %{buildroot}/usr/lib64/libdepprobe.so

%files
%defattr(-,root,root,-)
/usr/lib64/libdepprobe.so.1

%files -n libdepprobe-devel
%defattr(-,root,root,-)
/usr/lib64/libdepprobe.so

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the LibraryDependencyCheck partition-invariance guard.
