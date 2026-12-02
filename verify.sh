#!/bin/sh
# Run the same verification locally and on CI: Markdown links, tests, Kani,
# constant-time check, Lean proofs and axiom check, and executable spec vectors.
# Stop at the first failed stage.
set -eu
AENEAS=$(realpath -m "${AENEAS:-$HOME/tools/aeneas}")
export AENEAS
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
# Serialize Lake jobs. The project and direct Lean calls also limit elaboration threads.
export LEAN_NUM_THREADS=1

fail() { echo "error: $*" >&2; exit 1; }
if [ "${CI:-}" = true ] && [ "${QUM_SKIP_LEAN:-}" = 1 ]; then
    fail "CI requires the Lean build and axiom check; unset QUM_SKIP_LEAN"
fi
if [ -x "$AENEAS/bin/aeneas" ] && command -v lake >/dev/null; then
    [ -x "$AENEAS/charon/bin/charon" ] || fail "missing $AENEAS/charon/bin/charon"
    check_lean=yes
elif [ "${QUM_SKIP_LEAN:-}" = 1 ]; then
    check_lean=no
else
    fail "missing Aeneas ($AENEAS/bin/aeneas) or Lake; see scripts/setup-toolchain.sh"
fi

./scripts/verify-native.sh

if [ "$check_lean" = no ]; then
    echo "SKIPPED (QUM_SKIP_LEAN=1): Lean proofs were NOT checked" >&2
    exit 0
fi
echo "== re-extract Lean model from current Rust sources"
cd proofs/lean
./extract.sh
echo "== build Lean functional correctness proofs"
lake build
echo "== check axioms of every main theorem"
axioms=$(lake env lean -j1 QumProofs/Axioms.lean) || { echo "$axioms" >&2; fail "axiom query failed"; }
printf '%s\n' "$axioms"
# Match each #print by theorem name, reject truncated lists and compare axiom
# names literally. Keep the minimum as a guard against accidental deletions.
printf '%s\n' "$axioms" | awk '
    NR == FNR { if ($1 == "#print" && $2 == "axioms") expected[$3] = 1; next }
    /^\047[^\047]+\047 (depends on axioms: \[[^][]+\]|does not depend on any axioms)$/ {
        split($0, fields, "\047")
        seen[fields[2]] = 1
        if ($0 ~ / depends on axioms:/) {
            sub(/^.*\[/, ""); sub(/\]$/, "")
            n = split($0, axioms, /, */)
            for (i = 1; i <= n; i++)
                if (axioms[i] != "propext" && axioms[i] != "Classical.choice" && axioms[i] != "Quot.sound")
                    bad = 1
        }
        next
    }
    /depends on axioms|does not depend on any axioms/ { bad = 1 }
    END {
        for (name in expected) { count++; if (!(name in seen)) bad = 1 }
        exit (bad || count < 369)
    }
' QumProofs/Axioms.lean - || fail "missing theorem, malformed output or unexpected axiom"
echo "Lean proofs and axioms checked"
echo "== Lean executable specifications (NIST, RFC 7693/7748/8439/9106, X-Wing, ML-KEM, ML-DSA and SLH-DSA KATs)"
lake exe checkPrimitives
lake env lean -j1 --run CheckKem.lean
lake exe checkMldsa
lake exe checkSlhdsa
echo "== QUM v3 byte-exact envelopes and rejection fixtures"
lake env lean -j1 --run CheckFormatV3.lean
echo "== FrodoKEM-1344-SHAKE executable specification"
lake exe checkFrodokem
