#!/bin/sh
# Source after setup to use the isolated toolchain in this shell.
export QUM_TOOLCHAIN="${QUM_TOOLCHAIN:-$HOME/.local/share/qum-toolchain}"
export CARGO_HOME="$QUM_TOOLCHAIN/cargo"
export RUSTUP_HOME="$QUM_TOOLCHAIN/rustup"
export KANI_HOME="$QUM_TOOLCHAIN/kani"
export ELAN_HOME="$QUM_TOOLCHAIN/elan"
export AENEAS="$QUM_TOOLCHAIN/aeneas"
export XDG_CACHE_HOME="$QUM_TOOLCHAIN/cache"
# Charon uses its own variable for the standard library built by Miri.
export CHARON_CACHE_DIR="$XDG_CACHE_HOME/charon"
export PATH="$CARGO_HOME/bin:$ELAN_HOME/bin:$PATH"
