/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/NumeratorCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.AffineBaseCase
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.CanonicalMap

/-!
# Restriction to the open where a section does not vanish

Let `s` be a section of an invertible module `L` on a scheme `X`, `F` a module and `U` an open.  Two
properties describe the restriction from `U` to `U ∩ X_s`: a class that restricts to zero is killed
by a power of `s`, and for every class `y` over `U ∩ X_s` some `sⁿ y` is a restriction.  Both hold
for an affine open `U` in positive degrees.

## Main definitions

* `RestrictKernelTorsion`: the first property.
* `RestrictPowerSurjective`: the second property.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09MR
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

/-- The product of a homogeneous class and `sᵏ` is the product with the section `sᵏ` of `Lᵏ`. -/
theorem smul_pow_of (k n : ℕ) (ξ : gradedPiece X L F p U (n : ℤ)) :
    (homogeneousSection X L s ^ k •
        (DirectSum.of _ (n : ℤ) ξ : twistedCohomologyModule X L F p U)) =
      DirectSum.of _ ((k + n : ℕ) : ℤ)
        (act X L F p U (k : ℤ) (n : ℤ)
          (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) ξ) := by
  rw [← DCAG.Cohomology.PowerSection.of_powerSectionValue]
  exact of_smul_of X L F p U k (n : ℤ)
    (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) ξ

/-- Every class in `Hᵖ(U, F ⊗ Lⁿ)` that restricts to zero on `U ∩ X_s` is killed by a power of `s`.
-/
def RestrictKernelTorsion : Prop :=
  ∀ (n : ℕ) (ξ : gradedPiece X L F p U (n : ℤ)),
    (ConcreteCategory.hom (restrictTwist X L s F p U (n : ℤ))) ξ = 0 →
      ∃ k : ℕ, act X L F p U (k : ℤ) (n : ℤ)
        (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) ξ = 0

/-- For every class `y` in `Hᵖ(U ∩ X_s, F)` some `sⁿ y` is the restriction of a class in
`Hᵖ(U, F ⊗ Lⁿ)`. -/
def RestrictPowerSurjective : Prop :=
  ∀ y : (Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p F : Type u),
    ∃ (n : ℕ) (ξ : gradedPiece X L F p U (n : ℤ)),
      (ConcreteCategory.hom (restrictTwist X L s F p U (n : ℤ))) ξ =
        (ConcreteCategory.hom (untwistIso X L s F p U n).hom) y

/-! ### Affine opens -/

section Affine

variable [F.IsQuasicoherent]

/-- The first property holds for affine opens in positive degrees. -/
theorem restrictKernelTorsion_of_isAffineOpen (hU : IsAffineOpen U) (hp : 0 < p) :
    RestrictKernelTorsion X L s F p U := by
  intro n ξ _
  have hsub : Subsingleton (gradedPiece X L F p U (n : ℤ)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      (DCAG.Cohomology.TwistedLocalization.isZero_hgroup_twistedModule_of_isAffineOpen
        X L F U hU p hp (n : ℤ))
  exact ⟨0, by rw [Subsingleton.elim ξ 0]; exact map_zero _⟩

/-- The second property holds for affine opens in positive degrees. -/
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
