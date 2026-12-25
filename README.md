# The Projective Geometry of Four-Party Wire Prices and Exact Tensor Restriction Rates

**Ainders Math Lab (`ainders.dk`)** — Version `1.0.0`

Complete projective characterization of all six four-party Strassen spectral wire prices over arbitrary fields $k$, arbitrary-characteristic singleton spectral interpolation, exact asymptotic tensor restriction rates for four-party wire-multigraph sums (with connected target unions and $|S|,|T| \ge 2$), two separating examples (a unique non-Euclidean rational optimizer of rate $3/4$ and a planar-witness pair with irreducible degree-$8$ octic rate $0.3970110407\dots$), an exact quadratic-radical solver for covered perfect-matching sums ($\ge 2$ occupied target columns), and the algebraic non-attainment of the universal equal-marginal cubic floor $r_* = 0.8871777730\dots$ ($53r^3 - 95r^2 + 73r - 27 = 0$).

## Repository Contents

- `PAPER.md` — Complete mathematical paper with full proofs, explicit quantifiers, literature positioning, and formal evidence boundary.
- `lean/` — **45 collision-free Lean `v4.34.1` modules** (`-DwarningAsError=true`, zero `sorry`, exclusively `[propext, Classical.choice, Quot.sound]`), plus `UnconditionalClose.lean` (`--plane`, verified live with **227/227** unconditional standard-axiom receipts in `receipts/lean_unconditional_close.stdout` including `OAI.Hierarchy.HasSpectralFlat.plane`):
  - Foundation & sharp ladder: `CrownJewel1`, `CrownJewel1OAIBridge`, `Rate`, `CJ1Rate`, `Sharp`, `Bridge`, `Discrete`, `SiteBridge`
  - Matching cone, cubic floor & non-attainment: `MatchTarget`, `Rays`, `Flags`, `Envelope`, `Check`, `Universal`, `BalancedTarget`, `BalancedCheck`, `Paper3NonAttainment`
  - Six-wire geometry, general operational rates & kite octic: `Target`, `Angles`, `Flatten`, `Plane`, `Split`, `Wire`, `LimitTarget`, `Graphs`, `Limit`, `Octic`, `KiteTarget`, `Kite`
  - Arbitrary-characteristic singleton interpolation & global-equality counterexample: `Goal`, `Strong`, `Average`, `Cover`, `Moves`, `Simple`, `Columns`, `Transfer`, `Balanced`, `Weight`, `Boundary`, `Obstruction`, `Amplify`, `Select`, `Interpolate`, `Discharge`
- `python/` — Zero-dependency Python 3 (stdlib only, tested on Python `3.9`–`3.13`, `-O -E -B` safe):
  - `exact.py` — Exact quadratic-radical limiting-rate solver for covered matching-tensor pairs ($\ge 2$ occupied target columns, $|S|,|T| \ge 2$)
  - `verify_matching_rates.py` — Regression & cross-check suite ($53{,}726$ multisets, $2{,}230$ ordered pairs, $30{,}625$ signed-radical decimal regression comparisons, $192$ mixed pairs / $3{,}023$ ray checks / $96{,}192$ integer-grid inequalities)
  - `verify_six_wire.py` — Exhaustive $\{0,\dots,6\}^6$ check ($117{,}649$ sextuples), unique $(2,2,2,4,3,3)$ witness check, kite octic Frobenius mod-$5$ irreducibility & interval check
  - `verify_finite_controls.py` — $\mathbb{F}_2$ subspace-averaging & swap-only negative controls ($6{,}834$ averages across $67$ subspaces)
- `scripts/verify_all.sh` — Portable verifier (comment-stripped forbidden-token scan + toolchain/commit pin check + Python suites + 45-module Lean `v4.34.1` build + exact axiom count & cleanliness audit; supports `--plane` for fail-closed unconditional `OAI.Hierarchy.Flat` discharge).
- `receipts/` — Captured build, Python, and SHA-256 verification receipts (`SHA256SUMS.txt`).

## Verification

1. **Zero-dependency Python suites (Python `3.9`–`3.13`, standard library only):**
   ```bash
   cd python
   python3 -O -E -B verify_matching_rates.py
   python3 -O -E -B verify_six_wire.py
   python3 -O -E -B verify_finite_controls.py
   ```
2. **Full Lean `v4.34.1` + Python verification** (requires a Lean `v4.34.1` harness with pinned `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`):
   ```bash
   OAI_HARNESS=/path/to/oai_v4341_harness bash scripts/verify_all.sh
   # Unconditional plane closure (requires prebuilt OAI.Hierarchy.Flat in OAI_HARNESS):
   OAI_HARNESS=/path/to/oai_v4341_harness bash scripts/verify_all.sh --plane
   ```

## License

MIT License — see `LICENSE`.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
