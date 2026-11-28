Name:           libslpprobe1
Version:        1.0
Release:        1
Summary:        Fixture for SharedLibraryPolicyCheck -j invariance guard (issue #1627)
License:        MIT
BuildArch:      noarch

%description
Fixture for the partition-invariance guard: the lib package ships a
versioned shared library, and the two -devel subpackages pair with it
by name — one without a versioned require (fires
shlib-devel-unversioned-requires) and one with a versioned require on
the sibling (stays quiet).

%package -n libslpprobe-devel
Summary:        Shared library policy fixture (unversioned devel)

%description -n libslpprobe-devel
Devel subpackage of the SharedLibraryPolicyCheck fixture: pairs with
libslpprobe1 by name but carries no versioned require on it.

%package -n libslpprobe1-devel
Summary:        Shared library policy fixture (versioned devel)
Requires:       libslpprobe1 >= 1.0-1

%description -n libslpprobe1-devel
Devel subpackage of the SharedLibraryPolicyCheck fixture: pairs with
libslpprobe1 by name and carries a versioned require on it, which
credits the pairing.

%install
mkdir -p %{buildroot}/usr/lib64
echo "slpprobe library placeholder" > %{buildroot}/usr/lib64/libslpprobe.so.1
mkdir -p %{buildroot}/usr/include
echo "/* slpprobe header placeholder */" > %{buildroot}/usr/include/slpprobe.h
echo "/* slpprobe1 header placeholder */" > %{buildroot}/usr/include/slpprobe1.h

%files
%defattr(-,root,root,-)
/usr/lib64/libslpprobe.so.1

%files -n libslpprobe-devel
%defattr(-,root,root,-)
/usr/include/slpprobe.h

%files -n libslpprobe1-devel
%defattr(-,root,root,-)
/usr/include/slpprobe1.h

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the SharedLibraryPolicyCheck partition-invariance guard.
