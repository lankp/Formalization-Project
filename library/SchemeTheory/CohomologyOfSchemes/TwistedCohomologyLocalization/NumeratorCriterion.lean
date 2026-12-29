/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/NumeratorCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.CanonicalMap
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.GradedModule
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.AffineBaseCase

/-!
# The comparison map of [Stacks, Tag 09MR] in terms of its numerators

Let `X` be a scheme, `ℒ` an invertible `𝒪_X`-module, `s ∈ Γ(X, ℒ)` a global section, `ℱ` an
`𝒪_X`-module, `p` a degree and `U ⊆ X` an open. The comparison map

`canonicalMap : H^p_*(U, ℒ, ℱ)₍s₎ ⟶ H^p(U ∩ X_s, ℱ)`,  `ξ / sⁿ ↦ s^{-n} ξ`

is bijective as soon as two statements about its numerators hold, and **those statements mention
neither the localization nor the graded module**: they speak only of the restriction maps

`H^p(U, ℱ ⊗ ℒ^{⊗ n}) ⟶ H^p(U ∩ X_s, ℱ ⊗ ℒ^{⊗ n})`

and of multiplication by powers of `s`.

## Main definitions

* `DCAG.Cohomology.TwistedLocalizationMap.RestrictKernelTorsion`: a class on `U` restricting
  to zero on `U ∩ X_s` is killed by a power of `s`.
* `DCAG.Cohomology.TwistedLocalizationMap.RestrictPowerSurjective`: every class on `U ∩ X_s`
  becomes, after multiplication by some `sⁿ`, the restriction of a class of the `n`-th twist on
  `U`.

## Main results

* `DCAG.Cohomology.TwistedLocalizationMap.restrictKernelTorsion_of_isAffineOpen` and
  `DCAG.Cohomology.TwistedLocalizationMap.restrictPowerSurjective_of_isAffineOpen`: the two
  statements over an affine open in positive degree, where both groups vanish.

## Implementation notes

A fraction vanishes exactly when a power of the denominator kills its numerator
(`DCAG.SheafOfModules.eq_zero_iff_exists_pow_smul_eq_zero`), which is why the kernel statement
is allowed to produce a power of `s` rather than an outright zero.

## References

* [Stacks Project, Tag 09MR](https://stacks.math.columbia.edu/tag/09MR)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Cohomology DCAG.SheafOfModules DirectSum
open DCAG.Cohomology.TwistedGradedModule
open scoped DirectSum

universe u

namespace DCAG.Cohomology.TwistedLocalizationMap

attribute [local instance] DCAG.SheafOfModules.sectionDegreeVAdd

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

variable (s : L.sections) (F : X.Modules) (p : ℕ) (U : X.Opens)

/-- **Multiplying a homogeneous class by `s^k`** is the action of the `k`-th power section on the
cohomology of the twist, which raises the degree by `k`. -/
theorem smul_pow_of (k n : ℕ) (ξ : gradedPiece X L F p U (n : ℤ)) :
    (homogeneousSection X L s ^ k •
        (DirectSum.of _ (n : ℤ) ξ : twistedCohomologyModule X L F p U)) =
      DirectSum.of _ ((k + n : ℕ) : ℤ)
        (act X L F p U (k : ℤ) (n : ℤ)
          (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) ξ) := by
  rw [← DCAG.Cohomology.PowerSection.of_powerSectionValue]
  exact of_smul_of X L F p U k (n : ℤ)
    (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) ξ

/-- **The kernel of restriction to `U ∩ X_s` is `s`-power torsion.** A cohomology class of the
`n`-th twist over `U` whose restriction to `U ∩ X_s` vanishes is killed by some power of `s`.
This is the injectivity half of [Stacks, Tag 09MR] over `U`, written without the
localization. -/
def RestrictKernelTorsion : Prop :=
  ∀ (n : ℕ) (ξ : gradedPiece X L F p U (n : ℤ)),
    (ConcreteCategory.hom (restrictTwist X L s F p U (n : ℤ))) ξ = 0 →
      ∃ k : ℕ, act X L F p U (k : ℤ) (n : ℤ)
        (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) ξ = 0

/-- **Every class on `U ∩ X_s` is `s^{-n}` times a class on `U`.** For every class `y` of
`H^p(U ∩ X_s, ℱ)` there are an `n` and a class `ξ` of `H^p(U, ℱ ⊗ ℒ^{⊗ n})` whose restriction to
`U ∩ X_s` is `sⁿ y`. This is the surjectivity half of [Stacks, Tag 09MR] over `U`, written
without the localization. -/
def RestrictPowerSurjective : Prop :=
  ∀ y : (Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p F : Type u),
    ∃ (n : ℕ) (ξ : gradedPiece X L F p U (n : ℤ)),
      (ConcreteCategory.hom (restrictTwist X L s F p U (n : ℤ))) ξ =
        (ConcreteCategory.hom (untwistIso X L s F p U n).hom) y

/-! ### The affine case

Over an affine open and in positive degree both cohomology groups vanish, so both numerator
statements hold trivially. -/

section Affine

variable [F.IsQuasicoherent]

/-- **The kernel statement over an affine open in positive degree.** -/
theorem restrictKernelTorsion_of_isAffineOpen (hU : IsAffineOpen U) (hp : 0 < p) :
    RestrictKernelTorsion X L s F p U := by
  intro n ξ _
  have hsub : Subsingleton (gradedPiece X L F p U (n : ℤ)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      (DCAG.Cohomology.TwistedLocalization.isZero_hgroup_twistedModule_of_isAffineOpen
        X L F U hU p hp (n : ℤ))
  exact ⟨0, by rw [Subsingleton.elim ξ 0]; exact map_zero _⟩

/-- **The surjectivity statement over an affine open in positive degree.** -/
theorem restrictPowerSurjective_of_isAffineOpen (hU : IsAffineOpen U) (hp : 0 < p) :
    RestrictPowerSurjective X L s F p U := by
  intro y
  have hsub : Subsingleton
      (Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p F : Type u) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      (DCAG.Cohomology.TwistedLocalization.isZero_hgroup_nonvanishingOpen_of_isAffineOpen
        X L F s U hU p hp)
  refine ⟨0, 0, ?_⟩
  rw [Subsingleton.elim y 0, map_zero, map_zero]

end Affine

end DCAG.Cohomology.TwistedLocalizationMap

end
