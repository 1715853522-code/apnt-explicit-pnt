# apnt-explicit-pnt

A Lean 4 skeleton for the **explicit von Mangoldt bound in arithmetic progressions**
(the BMOR-type input of the goldbach-proofs route L-goldbach-fixed-ap-bmor-psi):

    |ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x),    3 ≤ q ≤ 105, gcd(a,q)=1, x ≥ 8·10⁹

## Status

1955 lines, 91 declarations, **0 placeholders**, axioms only
propext / Classical.choice / Quot.sound (checked declaration by declaration).
SHA-256 6029A006CC40729F….

## Reduction lattice (nine paths)

| theorem | inputs | domain |
|---|---|---|
| mor_of_components | PNT 1/3, χ 1/3, correction 1/3 | q ≤ 105 |
| mor_of_two | PNT 1/3, χ 1/3 | q ≤ 105 |
| mor_of_pnt_and_equi | PNT 1/3, equidistribution 2/3 | q ≤ 105 |
| mor_of_pnt_and_chi | PNT, χ | q ≤ 105 |
| mor_of_budgets | a + b ≤ 1 | q ≤ 105 |
| mor_of_three_budgets | a + b + c ≤ 1 | q ≤ 105 |
| mor_q10_budgets | a + b ≤ 7/9 | q ≤ 10 |
| mor_q10_relaxed / mor_q10_pnt59 | frontier endpoints | q ≤ 10 |

Closed unconditionally: correctionExplicit_holds, correction_q10,

onPrincipal_of_card_one. Open (research level): PsiExplicit (explicit PNT)
and NonPrincipalExplicit q for q ≥ 3.

## Build

    lake exe cache get      # Mathlib oleans (a few GB), once
    lake build APNT

Lean 4.36.0, Mathlib c4f59e577.

## Why publish

The structural work — decomposition, character orthogonality, the correction term,
the reduction lattice — is reusable and machine-checked. The two remaining inputs
are paper-scale formalisations; publishing this skeleton avoids duplicating the
1900+ lines that are already done.