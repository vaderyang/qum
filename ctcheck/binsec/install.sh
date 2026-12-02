#!/usr/bin/env bash
# Linux x86-64. All downloaded and built tools live under this checkout.
set -euo pipefail
cd "$(dirname "$0")"
work="$PWD/.work"
mkdir -p "$work"/{src,tmp}
export TMPDIR="$work/tmp" OPAMROOT="$work/opam" OPAMSWITCH=ct OPAMJOBS=2 OPAMYES=1
cd "$work/src"
fetch() {
    if [[ ! -f $2 ]]; then
        curl -fLsS --retry 3 "$1" -o "$2.part"
        mv "$2.part" "$2"
    fi
    echo "$3  $2" | sha256sum -c -
}
fetch https://codeload.github.com/binsec/binsec/tar.gz/refs/tags/0.11.3 binsec.tar.gz \
    25e6ae2891c74d60f92b96398c30d5e64e603f878b3dcbba935191b16acbaeea
fetch https://opam.ocaml.org/cache/sha256/46/4618bf579da50064a4b03988b5cc5d0796ede6717f76e47e1928ab2427d9ab04 unisim.tar.bz2 \
    4618bf579da50064a4b03988b5cc5d0796ede6717f76e47e1928ab2427d9ab04
fetch https://files.pythonhosted.org/packages/21/c9/bb51a96af0091324c81b803f16c49f719f9f6ea0b0bb52200f5c97ec4892/z3_solver-4.15.4.0-py3-none-manylinux_2_17_x86_64.manylinux2014_x86_64.whl z3.whl \
    7e103a6f203f505b8b8b8e5c931cc407c95b61556512d4921c1ddc0b3f41b08e
mkdir -p "$work/solver"
unzip -p z3.whl '*/data/bin/z3' > "$work/solver/z3"
chmod +x "$work/solver/z3"
tar -xzf binsec.tar.gz
tar -xjf unisim.tar.bz2
# Use the same opam package repository snapshot as the verification toolchain.
rev=324092d5c8a1dca8a77792a867423ff47fca65ee
if [[ ! -f "$OPAMROOT/config" ]]; then
    fetch "https://codeload.github.com/ocaml/opam-repository/tar.gz/$rev" repo.tgz \
        e25a3ea34201931bee1ccc1041549b89dd759b76718dbef780f16a74568266ea
    tar -xzf repo.tgz
    opam init --bare --no-setup --disable-sandboxing --kind=local default "$PWD/opam-repository-$rev"
fi
if [[ ! -d "$OPAMROOT/ct/.opam-switch" ]]; then
    if [[ $(ocamlc -version 2>/dev/null || true) == 5.3.0 ]]; then
        opam switch create ct ocaml-system.5.3.0
    else
        opam switch create ct ocaml-base-compiler.5.3.0
    fi
fi
opam install --assume-depexts ./unisim_archisec-0.0.14 ./binsec-0.11.3
"$OPAMROOT/ct/bin/binsec" -version
"$work/solver/z3" --version
