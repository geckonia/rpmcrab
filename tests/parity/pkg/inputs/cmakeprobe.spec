Name:           cmakeprobe
Version:        1.0
Release:        1
Summary:        Fixture for CMakeConfigCheck -j invariance guard (issue #1627)
License:        MIT
BuildArch:      noarch

%description
Fixture for the partition-invariance guard: the -devel subpackage ships a
CMake export file with two imported locations, one the sibling lib package
provides and one no package provides; the source RPM gates the verdict.

%package -n cmakeprobe-devel
Summary:        CMake export fixture (devel subpackage)

%description -n cmakeprobe-devel
Devel subpackage of the CMakeConfigCheck fixture: ships the CMakeProbe
config/export files whose imported locations the guard judges.

%install
mkdir -p %{buildroot}/usr/lib64/cmake/CMakeProbe
cat > %{buildroot}/usr/lib64/cmake/CMakeProbe/CMakeProbeConfig.cmake <<'EOF'
include("${CMAKE_CURRENT_LIST_DIR}/CMakeProbeTargets.cmake")
EOF
cat > %{buildroot}/usr/lib64/cmake/CMakeProbe/CMakeProbeTargets.cmake <<'EOF'
get_filename_component(_IMPORT_PREFIX "${CMAKE_CURRENT_LIST_FILE}" PATH)
get_filename_component(_IMPORT_PREFIX "${_IMPORT_PREFIX}" PATH)
get_filename_component(_IMPORT_PREFIX "${_IMPORT_PREFIX}" PATH)
get_filename_component(_IMPORT_PREFIX "${_IMPORT_PREFIX}" PATH)
EOF
cat > %{buildroot}/usr/lib64/cmake/CMakeProbe/CMakeProbeTargets-release.cmake <<'EOF'
set_target_properties(CMakeProbe::provided PROPERTIES
  IMPORTED_LOCATION_RELEASE "${_IMPORT_PREFIX}/lib/libprovided.so"
)
set_target_properties(CMakeProbe::missing PROPERTIES
  IMPORTED_LOCATION_RELEASE "${_IMPORT_PREFIX}/lib/libmissing.so"
)
EOF
mkdir -p %{buildroot}/usr/lib
echo "provided library placeholder" > %{buildroot}/usr/lib/libprovided.so

%files
%defattr(-,root,root,-)
/usr/lib/libprovided.so

%files -n cmakeprobe-devel
%defattr(-,root,root,-)
/usr/lib64/cmake/CMakeProbe/CMakeProbeConfig.cmake
/usr/lib64/cmake/CMakeProbe/CMakeProbeTargets.cmake
/usr/lib64/cmake/CMakeProbe/CMakeProbeTargets-release.cmake

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the CMakeConfigCheck partition-invariance guard.
