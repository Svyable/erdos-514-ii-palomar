#!/usr/bin/env bash
# Explicit replay gate for the envelope stack. Run from repository root.
set -euo pipefail
test "$(git rev-parse HEAD)" = "${1:?pass the exact expected commit SHA}"
export LAKE_CONFIG="$PWD/lake-cache-config.toml"
lake build EnvelopeSpectra
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
for module in EnvelopeCoding RelationalTransport EnvelopeSpectra; do
  lake env lean "$module.lean" | tee -a "$audit"
done
python3 - "$audit" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
names = [
    "envelope_coding", "envelope_four_maps", "envelope_relational_equivalence",
    "transport", "indexed_equivalence", "envelope_indexed_spectra",
    "envelope_cardinal_spectra", "theoremBC_via_transport",
]
for name in names:
    matches = re.findall(r"'[^'\n]*\b" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", s, re.S)
    if not matches:
        assert re.search(r"'[^'\n]*\b" + re.escape(name) + r"' does not depend on any axioms", s), name
    for group in matches:
        assert set(x.strip() for x in group.split(",") if x.strip()) <= {
            "propext", "Classical.choice", "Quot.sound"
        }, (name, group)
PY
if grep -nE '\b(sorry|admit)\b|^axiom ' EnvelopeCoding.lean RelationalTransport.lean EnvelopeSpectra.lean; then
  exit 1
fi
