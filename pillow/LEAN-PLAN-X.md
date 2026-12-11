# Lean blueprint: the exact theorem `D_π = L · χ_r` for odd pillows

Paper proof: `pillow/q-Kissen-Hanusa-exakt.md` (German; Sections 1–6 = "Satz A"), which continues
`pillow/q-Kissen-Beweis.md` (called [I], fully formalised in `Mathebeweise/QPillow/*.lean`).
General rules, notation and coordinates: `pillow/LEAN-PLAN-Q.md` (sections "Rules for everyone working on a
module" and "Notation"). They apply unchanged. In particular: work only in your own file, never change a
frozen statement, at most ONE Lean process at a time, never `lake build`, no git, no `sorry`/`axiom`/
`native_decide` at the end.

New shared definitions (frozen): `Mathebeweise/QPillow/XDefs.lean`:
`piS h n = (-1)^(n+h)` (the sign `π`), `Fchi`, `chi` (`χ_r`, `r = n + h - 1`), `wtPi`, `sChi`,
`IsPS`, `IsQS`, `IsSol`, `sgl`, `gen`, `Grel`, `pair`, `shS` (`Θ`), `rotS`, `IsC1`, `fullExt`, `TC`, `chiC`.

## The Lean proof differs from the paper in one point

The paper uses the injective module `N = O[1/x]/O`. Lean works at finite level with the rings
`A = Ak μ₀ k = ℂ[X]/(X − μ₀)^k`, which are injective over themselves (module XB). Over `A` the left kernel of
the cylinder matrix need not have the parity `−π` (Lemma 2.2 fails when `χ(μ₀) = 0`), so Lemma 4.1 is
replaced by `c1_rot` (module XP): for `a` with `(Θ − ε)a ∈ G` there is `y` with `χ(εμ)·y = 0` and
`R a − επ·a − y ∈ G`. In the assembly one uses that for `k ≥ ord D + ord χ(εX)` every kernel function over
`Ak` is pointwise divisible by `(X − μ₀)^{ord χ(εX)}` (because `D̄ φ = 0`), so `y` pairs to zero with it.
The eigenvalue `−1` is treated directly with `ε = −1` (the paper uses the twist `J`).

Why `c1_rot` holds (`ε = 1`): let `(Θ − 1)a = Σ_d z_d g_d`, `z` finitely supported on Q-cells of the strip.
Site sums `ρ(z)(m') = Σ_{d over m'} z_d` satisfy `ρ(z)·B(μ) = 0` (apply `ρ`: `ρ((Θ−1)a) = 0`,
`ρ(g_d) = row m' of B`). Rotation: `(Θ − 1) R a = Σ_d z'_d g_d` with `z'_d = −z_{R(d − shift)}`, and
`ρ(z')(m') = −ρ(z)(−m')`. For `z'' = z' − π z`: `ρ(z'') = −π·(ρ(z) + π·flip ρ(z))`, a `π`-symmetric left
kernel vector of `B`; its half is a left kernel vector of the square block `Fchi`, hence killed by
`χ(μ)` (adjugate). Choose `z⁰` supported on one fixed Q-cell per site with `ρ(z⁰) = ρ(z'')`; then
`z'' − z⁰ = (Θ − 1) z'''` (a finitely supported function with all orbit sums zero is in the image of
`Θ − 1`). Put `y = (R a − π a) − Σ_d z'''_d g_d`. Then `(Θ − 1) y = Σ_d z⁰_d g_d`, so
`(Θ − 1)(χ(μ)·y) = 0`, so `χ(μ)·y = 0` (`Θ − 1` is injective on finitely supported functions).
For `ε = −1`: the twist `e_c ↦ (−1)^{c.2} e_c` maps `g_d(μ)` to `± g_d(−μ)`, `Θ` to `−Θ`, `R` to `−R`.

## Modules

| file | content | imports |
|---|---|---|
| `XTrace.lean` | `dim_formula` (Lemma 5.1, both eigenvalues, as a dimension formula) | Mathlib |
| `XBaer.lean` | `Ak_extension`, `Ak_mul_eq_zero` | XDefs |
| `XCyl.lean` | `chi_eval_zero`, `cyl_exists`, `fmap_rot`, `finrank_eig` | XDefs |
| `XDual.lean` | `fullExt_*`, `pair_Grel`, `duality` | XDefs |
| `XPure.lean` | `c1_rot` | XDefs |
| `XMain.lean` | assembly: purity, order formula, `D_π = L·χ`, `L` even, tilings | all |
