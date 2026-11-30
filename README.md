# apnt-explicit-pnt

A Lean 4 skeleton for the **explicit von Mangoldt bound in arithmetic progressions**
(the BMOR-type input of the goldbach-proofs route `L-goldbach-fixed-ap-bmor-psi`):

    |ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x),    3 ≤ q ≤ 105, gcd(a,q)=1, x ≥ 8·10⁹

## Status

1267 lines, 68 declarations, **0 placeholders**, axioms only
`propext / Classical.choice / Quot.sound` (verified declaration by declaration).

Main theorem:

    bmor_of_two      : PsiExplicit → (∀ q, NonPrincipalExplicit q) → BMORExplicit
    cut_task_of_two  : the same hypotheses give the desk's frozen cut statement

Closed unconditionally: the correction term (`correctionExplicit_holds`), the
trivial-character regime (`nonPrincipal_one`, `nonPrincipal_two`), the whole
qualitative side (`psiAP_tendsto`, `psiAP_asymptotic`, `psiAP_error_eventually`,
`psi_div_tendsto_of_explicit`), and explicit two-sided bounds
(`sum_psiAP_ge`, `psiAP_le_log4_sqrt`).

Open (research level): `PsiExplicit` (explicit PNT) and `NonPrincipalExplicit q`
for `q ≥ 3` (explicit per-character bounds / zero-free region).

See `APNT/NOTES.md` for the layer structure, the pitfalls list and the
numerical gap table; `APNT/CORRECTION.md` for the fully closed correction-term
chain; `APNT/MANIFEST.md` for hashes and the verification record.

## Build

    lake exe cache get      # Mathlib oleans (a few GB), once
    lake build APNT

Lean 4.36.0, Mathlib `fc4f59e577`.

## Why publish

The structural work — decomposition, character orthogonality, the correction
term, the reduction interface — is reusable. The two remaining inputs are
paper-scale formalisations; publishing this skeleton avoids duplicating the
1267 lines that are already done and machine-checked.