#!/usr/bin/env bash
# Builds .deb and .rpm Linux packages for Taut without external Ruby/fpm dependencies.
# Usage:
#   build_linux_pkgs.sh <version> <deb_arch> <rpm_arch> <bin_dir> <out_dir>
set -euo pipefail

VERSION="$1"
DEB_ARCH="$2"
RPM_ARCH="$3"
BIN_DIR="$4"
OUT_DIR="$5"

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
mkdir -p "${OUT_DIR}"

# Convert semver pre-release (0.1.0-alpha.1) into dpkg/rpm-friendly version strings
DEB_VER="$(echo "${VERSION}" | sed 's/-/~/g')"
RPM_VER="$(echo "${VERSION}" | cut -d'-' -f1)"
if [[ "${VERSION}" == *-* ]]; then
  RPM_REL="0.$(echo "${VERSION}" | cut -d'-' -f2- | tr '-' '.')"
else
  RPM_REL="1"
fi

# 1. Build Debian package (.deb)
DEB_STAGE="$(mktemp -d)"
trap 'rm -rf "${DEB_STAGE}"' EXIT

mkdir -p "${DEB_STAGE}/DEBIAN" "${DEB_STAGE}/usr/bin" "${DEB_STAGE}/usr/share/taut/packages" "${DEB_STAGE}/usr/share/doc/taut"
cp "${BIN_DIR}/taut" "${DEB_STAGE}/usr/bin/taut"
if [ -f "${BIN_DIR}/tautc" ]; then
  cp "${BIN_DIR}/tautc" "${DEB_STAGE}/usr/bin/tautc"
else
  cp "${BIN_DIR}/taut" "${DEB_STAGE}/usr/bin/tautc"
fi
chmod 0755 "${DEB_STAGE}/usr/bin/taut" "${DEB_STAGE}/usr/bin/tautc"
cp -R "${ROOT_DIR}/std" "${DEB_STAGE}/usr/share/taut/std"
if [ -d "${ROOT_DIR}/api" ]; then
  cp -R "${ROOT_DIR}/api" "${DEB_STAGE}/usr/share/taut/api"
fi
for tool_pkg in taut-kernel taut-pkg taut-polyglot taut-evolve taut-wasm taut-gpu; do
  if [ -d "${ROOT_DIR}/packages/${tool_pkg}" ]; then
    cp -R "${ROOT_DIR}/packages/${tool_pkg}" "${DEB_STAGE}/usr/share/taut/packages/${tool_pkg}"
  fi
done
if [ -d "${ROOT_DIR}/packages/taut-compiler/syntax" ]; then
  mkdir -p "${DEB_STAGE}/usr/share/taut/packages/taut-compiler"
  cp -R "${ROOT_DIR}/packages/taut-compiler/syntax" "${DEB_STAGE}/usr/share/taut/packages/taut-compiler/syntax"
  if [ -f "${ROOT_DIR}/packages/taut-compiler/taut.toml" ]; then
    cp "${ROOT_DIR}/packages/taut-compiler/taut.toml" "${DEB_STAGE}/usr/share/taut/packages/taut-compiler/taut.toml"
  fi
fi
cp "${ROOT_DIR}/LICENSE" "${DEB_STAGE}/usr/share/doc/taut/copyright"

cat > "${DEB_STAGE}/DEBIAN/control" <<EOF
Package: taut
Version: ${DEB_VER}
Section: devel
Priority: optional
Architecture: ${DEB_ARCH}
Maintainer: Taut Maintainers <maintainers@taut-lang.org>
Recommends: z3, clang, llvm
Homepage: https://taut-lang.github.io/
Description: Taut systems, GPU, and AI programming language with formal verification
 Zero-GC systems language featuring refinement types, executable StateMachine
 model checking, erased ghost fields, Perceus RC, and single-source GPU kernels.
EOF

DEB_OUT="${OUT_DIR}/taut_${VERSION}_${DEB_ARCH}.deb"
dpkg-deb --build --root-owner-group "${DEB_STAGE}" "${DEB_OUT}"
echo "Built ${DEB_OUT}"

# 2. Build RPM package (.rpm)
RPM_TOP="$(mktemp -d)"
mkdir -p "${RPM_TOP}/BUILD" "${RPM_TOP}/RPMS" "${RPM_TOP}/SOURCES" "${RPM_TOP}/SPECS" "${RPM_TOP}/SRPMS"

cat > "${RPM_TOP}/SPECS/taut.spec" <<EOF
%global debug_package %{nil}
%global __strip /bin/true
Name:           taut
Version:        ${RPM_VER}
Release:        ${RPM_REL}
Summary:        Taut systems, GPU, and AI programming language with formal verification
License:        MIT
URL:            https://taut-lang.github.io/
AutoReqProv:    no
Recommends:     z3 clang llvm

%description
Zero-GC systems language featuring refinement types, executable StateMachine
model checking, erased ghost fields, Perceus RC, and single-source GPU kernels.

%install
mkdir -p %{buildroot}/usr/bin %{buildroot}/usr/share/taut/packages %{buildroot}/usr/share/doc/taut
install -m 0755 "${ROOT_DIR}/${BIN_DIR}/taut" %{buildroot}/usr/bin/taut
if [ -f "${ROOT_DIR}/${BIN_DIR}/tautc" ]; then
  install -m 0755 "${ROOT_DIR}/${BIN_DIR}/tautc" %{buildroot}/usr/bin/tautc
else
  install -m 0755 "${ROOT_DIR}/${BIN_DIR}/taut" %{buildroot}/usr/bin/tautc
fi
cp -R "${ROOT_DIR}/std" %{buildroot}/usr/share/taut/std
if [ -d "${ROOT_DIR}/api" ]; then
  cp -R "${ROOT_DIR}/api" %{buildroot}/usr/share/taut/api
fi
for tool_pkg in taut-kernel taut-pkg taut-polyglot taut-evolve taut-wasm taut-gpu; do
  if [ -d "${ROOT_DIR}/packages/\${tool_pkg}" ]; then
    cp -R "${ROOT_DIR}/packages/\${tool_pkg}" %{buildroot}/usr/share/taut/packages/\${tool_pkg}
  fi
done
if [ -d "${ROOT_DIR}/packages/taut-compiler/syntax" ]; then
  mkdir -p %{buildroot}/usr/share/taut/packages/taut-compiler
  cp -R "${ROOT_DIR}/packages/taut-compiler/syntax" %{buildroot}/usr/share/taut/packages/taut-compiler/syntax
  if [ -f "${ROOT_DIR}/packages/taut-compiler/taut.toml" ]; then
    cp "${ROOT_DIR}/packages/taut-compiler/taut.toml" %{buildroot}/usr/share/taut/packages/taut-compiler/taut.toml
  fi
fi
install -m 0644 "${ROOT_DIR}/LICENSE" %{buildroot}/usr/share/doc/taut/LICENSE

%files
/usr/bin/taut
/usr/bin/tautc
/usr/share/taut/std
/usr/share/taut/api
/usr/share/taut/packages
/usr/share/doc/taut/LICENSE
EOF

rpmbuild -bb --define "_topdir ${RPM_TOP}" --target "${RPM_ARCH}" "${RPM_TOP}/SPECS/taut.spec"
RPM_BUILT="$(find "${RPM_TOP}/RPMS" -name '*.rpm' | head -n 1)"
RPM_OUT="${OUT_DIR}/taut-${VERSION}-${RPM_ARCH}.rpm"
cp "${RPM_BUILT}" "${RPM_OUT}"
rm -rf "${RPM_TOP}"
echo "Built ${RPM_OUT}"
