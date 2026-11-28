Name:           python3-pyprobe-consumer
Version:        1.0
Release:        1
Summary:        Fixture for PythonCheck -j invariance guard (issue #1627)
License:        MIT
BuildArch:      noarch
Requires:       python3-bar
Requires:       python3-foo

%description
Fixture for the partition-invariance guard: the consumer package's
dist-info declares a requirement on foo and the package Requires
python3-bar, which no dist-info accounts for — a leftover candidate.
Its code imports barmod, which nothing proves on its own; the
provider subpackage's dist-info attributes the barmod module to the
bar distribution, which suppresses the leftover.

%package -n python3-bar
Summary:        Python leftover fixture (provider)

%description -n python3-bar
Provider package of the PythonCheck fixture: its dist-info attributes
the barmod module to the bar distribution.

%install
mkdir -p %{buildroot}/usr/lib/python3.13/site-packages/pyprobe_consumer-1.0.dist-info
cat > %{buildroot}/usr/lib/python3.13/site-packages/pyprobe_consumer-1.0.dist-info/METADATA <<'EOF'
Metadata-Version: 2.1
Name: pyprobe-consumer
Version: 1.0
Requires-Dist: foo
EOF
mkdir -p %{buildroot}/usr/lib/python3.13/site-packages/pyprobe_consumer
cat > %{buildroot}/usr/lib/python3.13/site-packages/pyprobe_consumer/__init__.py <<'EOF'
import barmod
EOF
mkdir -p %{buildroot}/usr/lib/python3.13/site-packages/bar-1.0.dist-info
cat > %{buildroot}/usr/lib/python3.13/site-packages/bar-1.0.dist-info/METADATA <<'EOF'
Metadata-Version: 2.1
Name: bar
Version: 1.0
EOF
cat > %{buildroot}/usr/lib/python3.13/site-packages/bar-1.0.dist-info/top_level.txt <<'EOF'
barmod
EOF

%files
%defattr(-,root,root,-)
/usr/lib/python3.13/site-packages/pyprobe_consumer-1.0.dist-info
/usr/lib/python3.13/site-packages/pyprobe_consumer

%files -n python3-bar
%defattr(-,root,root,-)
/usr/lib/python3.13/site-packages/bar-1.0.dist-info

%changelog
* Sat Nov 28 2026 Tomas Chvatal <tomas.chvatal@gmail.com> - 1.0-1
- Fixture for the PythonCheck partition-invariance guard.
