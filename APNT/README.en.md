# APNT — explicit AP-PNT and a conditional Goldbach chain (Lean 4)

One file, `Basic2.lean`: **4607 lines, 241 declarations** (202 theorems/lemmas, 29 defs, 9 structures),
**no placeholders**, axioms only `propext` / `Classical.choice` / `Quot.sound`.

## Build

    cd <goldbach-proofs>/lean
    lake env lean APNT\Basic2.lean     # ~45-160 s
    lake build APNT                    # needs [[lean_lib]] name = "APNT" in lakefile.toml

Lean 4.36.0 with Mathlib `fc4f59e577`.

## Two threads

### A. Explicit AP-PNT

* Two-sided psi bound: `psi_lower_explicit_693 : 0.693*x <= psi x`, `psi_upper_explicit_13869 : psi x <= 1.3869*x` for `x >= 8e9`
* Unconditional correction term: `correctionExplicit_holds`
* Nine reductions to `BMORExplicit`

### B. Goldbach chain

| Layer | Declarations |
|---|---|
| Definitions | `goldbachRep`, `goldbachWeight`, `goldbachException` |
| Unconditional | `goldbachWeight_nonneg`, `goldbachRep_mul_log2_sq_le_weight`, `goldbachWeight_le_rep_mul_log_sq`, `goldbachRep_ten`, `goldbachRep_le_13869` (`r <= 2.89*N*log N`) |
| Singular series | `singularFactor`, `singularSeriesTrunc`, and their evaluation/positivity/vanishing lemmas |
| Ledger | `GoldbachLedger'`, `GoldbachLedger''`, `goldbach_lower_of_ledger''` |
| Conditional | `goldbach_large_even_relaxed`, `goldbachRep_ge_one`, `goldbachException_le_const`, `almost_all_goldbach` |
| GRH | four statements copied verbatim from `grh-compact/src/Statements.lean` |

## The single open gap

`GoldbachLedger''.hmain`: `(1-eps)*N*S(N) - delta*N <= goldbachWeight N` (circle-method major arc).
Mathlib has no circle method; see Hardy-Wright Ch. 19, Montgomery-Vaughan Ch. 9.

## Status of GRH

The four `def`s are copied verbatim from `lsernau/grh-lean` (783 bytes) and compile unchanged here.
**Statements only, not proofs**: that project pins Lean 4.35.0 and Mathlib `56a00585`, incompatible
with this one. GRH supports *almost all* even numbers, not *every* even number.