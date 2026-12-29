/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProductOfStructureSheavesNotQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.Tags.StacksAttribute

/-!
# A countable product of structure sheaves which is not quasi-coherent

Let `R` be a commutative ring, `Y = Spec R` and `t ∈ R`. The countable product
`∏_{n ≥ 0} 𝒪_Y` — the product taken in the category of sheaves of `𝒪_Y`-modules — is *not*
quasi-coherent as soon as no equation `t^j = t^{j+1} b` holds in `R`; for instance it is not
quasi-coherent on `Spec ℤ`, with `t = 2`. Conversely, if every `t ∈ R` satisfies such an equation
— for instance if `R` is a field — the product is quasi-coherent.

This is the obstruction of [Stacks, Tag 0GEU], whose full statement is
`DCAG.Duality.AffineLine.uncoheratedTrace_example`. For `Y = Spec R` and `X = 𝐀¹_R`, with
`L = 𝒪_X` and `K = 𝒪_Y`, the target `R𝓗om_{𝒪_Y}(Rf_*L, K)` of the sheafy trace map of
[Stacks, Tag 0B6H] is `∏_{n ≥ 0} 𝒪_Y`, while its source lies in `D_QCoh(𝒪_Y)`. So the trace
map cannot be an isomorphism, and the coherator `DQ_Y` in the statement of
[Stacks, Tag 0A9Q] — `DCAG.Duality.isIso_coherator_map_sheafyTrace_of_qcqs` — cannot be dropped.

The argument is the one of the source, in the equivalent form: a quasi-coherent module on
`Spec R` has localizing sections, so each of its sections over the standard open `D(t)` is a
global section divided by a *single* power of `t`. A section of `∏_{n ≥ 0} 𝒪_Y` over `D(t)` may
have `1/t^n` as its `n`-th coordinate, and no single power of `t` clears all those denominators
at once.

## Main results

* `DCAG.Duality.exists_pow_smul_eq_succ` — the algebraic heart. If a map `rU` out of an
  `R`-module `A` is a localization at the powers of `t`, if the same holds of a map `rP` out of
  `A'`, and if the sections of `rP` surject onto sequences of sections of `rU` compatibly, then
  some `e : A` satisfies `t^j • e = t^{j+1} • b`.

## Implementation notes

*Where the rest of the example is.* The identification of `R𝓗om_{𝒪_Y}(Rf_*𝒪_X, 𝒪_Y)` with
`∏_{n ≥ 0} 𝒪_Y` for the affine line, the quasi-coherence of the other side and the assembled
statement are in `StacksFrontier/AlgebraicGeometry/Duality/AffineLineUncoheratedTrace.lean`.

*Why the condition on `t`.* Tag 0GEU writes `Y = Spec(R)` for an unspecified `R`, but the
assertion is false for some rings: on `Spec k` for a field `k` the space is a point and every
sheaf of modules is quasi-coherent. `DCAG.Duality.isQuasicoherent_piStructureSheaf_iff` says
exactly for which rings it holds: those with an element `t` admitting no equation
`t^j = t^{j+1} b`, such as `ℤ` with `t = 2`.

*Quasi-coherence is used through `AlgebraicGeometry.IsLocalizing`.* Mathlib's
`CategoryTheory.SheafOfModules.IsQuasicoherent` is the existence of local presentations;
`AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ` and
`AlgebraicGeometry.isIso_fromTildeΓ_iff_isLocalizing` turn it into the statement that sections
localize, which is the form the argument refutes.

## References

* [Stacks Project, Tag 0GEU](https://stacks.math.columbia.edu/tag/0GEU)
* [Stacks Project, Tag 0A9Q](https://stacks.math.columbia.edu/tag/0A9Q)
* [Stacks Project, Tag 0B6H](https://stacks.math.columbia.edu/tag/0B6H)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.Duality

universe u

/-! ### The algebraic obstruction -/

/-- **No single power of `t` clears infinitely many growing denominators.** Let `t` be an element
of a commutative ring `R`, let `rU : A ⟶ B` be a localization of `R`-modules at the powers of
`t`, and let `rP : A' ⟶ B'` be another. Suppose given `R`-linear coordinate maps `qT n` and
`qD n` compatible with `rU` and `rP`, and suppose every sequence of elements of `B` is the
sequence of coordinates of an element of `B'`. Then for every `e : A` there are `j` and `b` with
`t^j • e = t^{j+1} • b`.

Indeed `B'` contains an element whose `n`-th coordinate is `e/t^n`; clearing its denominators
with one power `t^k` forces, in the coordinate `k + 1`, the equation `t^k • e = t^{k+1} • b` up
to `t`-torsion, which is the statement after absorbing the torsion exponent into `j`. -/
public theorem exists_pow_smul_eq_succ
    {R : Type*} [CommRing R] (t : R)
    {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
    [Module R A] [Module R B] [Module R A'] [Module R B']
    {rU : A →ₗ[R] B} (hU : IsLocalizedModule (Submonoid.powers t) rU)
    {rP : A' →ₗ[R] B'} (hP : IsLocalizedModule (Submonoid.powers t) rP)
    (qT : ℕ → A' →ₗ[R] A) (qD : ℕ → B' →ₗ[R] B)
    (hnat : ∀ (n : ℕ) (x : A'), qD n (rP x) = rU (qT n x))
    (hsurj : Function.Surjective (fun (s : B') (n : ℕ) => qD n s))
    (e : A) :
    ∃ (j : ℕ) (b : A), t ^ j • e = t ^ (j + 1) • b := by
  have := hU
  have := hP
  have hmem : ∀ n : ℕ, t ^ n ∈ Submonoid.powers t := fun n => ⟨n, rfl⟩
  have hσ : ∀ n : ℕ, (t ^ n) • IsLocalizedModule.mk' rU e ⟨t ^ n, hmem n⟩ = rU e := fun n =>
    IsLocalizedModule.mk'_cancel' rU e ⟨t ^ n, hmem n⟩
  obtain ⟨s, hs⟩ := hsurj (fun n => IsLocalizedModule.mk' rU e ⟨t ^ n, hmem n⟩)
  obtain ⟨⟨a, c⟩, hac⟩ := IsLocalizedModule.surj (Submonoid.powers t) rP s
  obtain ⟨k, hk⟩ := c.2
  have hac' : (t ^ k) • s = rP a := by
    rw [show t ^ k = (c : R) from hk]; exact hac
  have h1 : (t ^ k) • qD (k + 1) s = rU (qT (k + 1) a) := by
    rw [← map_smul, hac', hnat]
  have h2 : qD (k + 1) s = IsLocalizedModule.mk' rU e ⟨t ^ (k + 1), hmem (k + 1)⟩ :=
    congrFun hs (k + 1)
  rw [h2] at h1
  have h3 : rU ((t ^ k) • e) = rU ((t ^ (k + 1)) • qT (k + 1) a) := by
    rw [map_smul, map_smul, ← h1, ← hσ (k + 1), smul_smul, smul_smul, mul_comm]
  obtain ⟨c', hc'⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers t) rU).mp h3
  obtain ⟨m, hm⟩ := c'.2
  refine ⟨m + k, qT (k + 1) a, ?_⟩
  have hc'' : (t ^ m) • ((t ^ k) • e) = (t ^ m) • ((t ^ (k + 1)) • qT (k + 1) a) := by
    rw [show t ^ m = (c' : R) from hm]; exact hc'
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add] at hc''
  exact hc''

end DCAG.Duality

end
