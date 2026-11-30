# APNT — a Lean 4 skeleton for the explicit AP-PNT

Target (BMOR-type explicit von Mangoldt bound in arithmetic progressions):

    |ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x),    3 ≤ q ≤ 105, gcd(a,q)=1, x ≥ 8·10⁹

This is the analytic input of the goldbach-proofs route `L-goldbach-fixed-ap-bmor-psi`.

## Build

    cd goldbach-work/lean
    lake env lean APNT/Basic2.lean     # check directly
    lake build APNT                    # then `import APNT.Basic2`

Lean 4.36.0, Mathlib `fc4f59e577`. Current: 1205 lines,
68 declarations, 0 placeholders, axioms `propext / Classical.choice / Quot.sound`.
SHA-256 `1A09919E850101A6BF53EB3686BAAC9A34276C4A1BAC02E7C6AB801EB880B617`.

## Main theorem

    bmor_of_two     : PsiExplicit → (∀ q, NonPrincipalExplicit q) → BMORExplicit
    cut_task_of_two : the same hypotheses give the desk's frozen cut statement

## Closed unconditionally

* `correctionExplicit_holds` — the coprime-correction term
  `C(x,q) ≤ x/(2520·log x)`, proved from prime-power counting, `ω(q) ≤ 3`
  and one numerical inequality (see `CORRECTION.md`).
* `nonPrincipal_of_card_one` / `nonPrincipal_two` — the trivial-character regime.
* `psiAP_tendsto`, `psiAP_asymptotic`, `psiAP_error_eventually` — qualitative side,
  matching Mathlib's PNT in arithmetic progressions.
* `psi_div_tendsto_of_explicit` — the quantitative hypothesis implies the qualitative PNT.
* `sum_psiAP_ge` — explicit lower bound `0.693x − log(x+2)` for the class average.
* `psiAP_le_log4_sqrt` — explicit upper bound `1.386x + 2√x·log x`.

## Open (research level)

* `PsiExplicit` — explicit PNT at relative accuracy `1/(2520·log x)`
  (`psiExplicit_relative`). Chebyshev-type bounds cap at `1.386x`, i.e. about
  `2.2·10⁴` times too weak.
* `NonPrincipalExplicit q` for `q ≥ 3` — per-character explicit bounds,
  isolated by `nonPrincipal_of_each`.

## Files

`Basic2.lean` (main), `MANIFEST.md` (hashes + verification), `CORRECTION.md`
(correction chain), `NOTES.md` (structure + pitfalls + gap table),
`README.md` / `README.en.md`, `ImportTest.lean`.