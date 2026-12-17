# Comparing the Lean Statements

`Challenge.lean` states the `15` substantive target declarations of `RegularMezardParisi` (`14` unconditional pure-Mathlib core engines plus the conditional BSDE equality reduction `prop_A1_concetti_bsde_equality`) relative to the shared definitions in `RegularMezardParisi/Defs/Core.lean` and `RegularMezardParisi/Defs/Interfaces.lean`. Each challenge theorem carries a `sorry` placeholder; the library in `lean/` supplies complete proofs. The comparison permits only subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checks definitional declaration-type equality against `Challenge.lean`, and sets `"definition_names": []` because all shared definitions are imported from `RegularMezardParisi.Defs.Core` and `RegularMezardParisi.Defs.Interfaces`.

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository:

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp -R comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$comparison_dir/"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json
lake --no-cache comparator --config=comparator.json --paranoid
```

To run with a standalone external `nanoda` binary (such as `nanoda 0.4.32`) instead of the bundled binary, set `"enable_nanoda": false` and add `"external_kernels": { "nanoda": ["<path-to-nanoda-binary>"] }` in `comparator.json`.

A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `../lean/LICENSE`.
