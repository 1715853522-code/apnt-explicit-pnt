# APNT — a Lean 4 skeleton for the explicit AP-PNT

Target: `|ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x)`, `3 ≤ q ≤ 105`, `x ≥ 8·10⁹`.

Build: `lake build APNT` then `import APNT.Basic2` (Lean 4.36.0, Mathlib `fc4f59e577`).

Status: 1955 lines, 91 declarations, 0 placeholders, axioms only
`propext / Classical.choice / Quot.sound` (checked declaration by declaration).
SHA-256 `6029A006CC40729F7854DC3D12FFD4B3FA878EFCDBA529CB8D2C21480B0D6795`.

## Reduction lattice

Nine paths to `BMORExplicit`: `bmor_of_components` (three 1/3 budgets),
`bmor_of_two`, `bmor_of_pnt_and_equi` (1/3 + 2/3), `bmor_of_pnt_and_chi`,
`bmor_of_budgets` (`a + b ≤ 1`), `bmor_of_three_budgets` (`a + b + c ≤ 1`),
and for the desk's actual domain `q ≤ 10`: `bmor_q10_budgets` (`a + b ≤ 7/9`)
with endpoints `bmor_q10_relaxed` (4/9, 1/3) and `bmor_q10_pnt59` (5/9, 2/9).

Closed unconditionally: `correctionExplicit_holds`, `correction_q10`,
`nonPrincipal_of_card_one`. Open (research level): `PsiExplicit`,
`NonPrincipalExplicit q` for `q ≥ 3`.