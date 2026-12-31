/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/CurveInputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.SheavesOfModules.ProjectionFormula.HigherDirectImage
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Cohomology
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.Varieties.Curve.DivisorDegreeTwist
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.EulerCharTruncation.Basic

/-!
# Tensor powers and degree on a proper curve

On a proper curve over a field the degree of a tensor power is `deg(𝓛^{⊗ n}) = n · deg(𝓛)`, an
ample invertible module has positive degree, and the dimension of `H⁰(X, 𝓛^{⊗ n})` grows at least
linearly in `n` if the degree of `𝓛` is positive.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `invertibleCurveDegree_tensorPower_pos_of_nonvanishingLocus_ne_univ`: `deg(𝓛^{⊗ n}) > 0` if
  `𝓛^{⊗ n}` has a global section that vanishes somewhere, but not everywhere.
* `invertibleCurveDegree_tensorPower_eq_mul`: `deg(𝓛^{⊗ n}) = n · deg(𝓛)`.
* `invertibleCurveDegree_pos_of_isAmple_of_isCurve`: an ample invertible module has positive degree.
* `le_finrank_cohomologyOverField_zero_tensorPower`:
  `n · deg(𝓛) + χ(X, 𝒪_X) ≤ dim_k H⁰(X, 𝓛^{⊗ n})`.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules (nonvanishingLocus tensorProduct_isInvertible)
open DCAG.SheafOfModules.TensorPower (tensorPower isInvertible_tensorPower tensorPowerSuccIso)

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Let `𝓛` be an invertible module on a proper curve over a field and let `n ≥ 1`. If `𝓛^{⊗ n}` has
a global section whose nonvanishing locus is neither empty nor the whole curve, then `deg(𝓛^{⊗ n}) >
0`. See also [Stacks, Tag 0B40]. -/
theorem invertibleCurveDegree_tensorPower_pos_of_nonvanishingLocus_ne_univ [IsCurve k f]
    [IsProper f] (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    ∀ n : ℕ, 1 ≤ n → ∀ s : (tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        (∃ x : X, x ∈ nonvanishingLocus (X := X.toLocallyRingedSpace.toRingedSpace)
          (tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s) →
        nonvanishingLocus (X := X.toLocallyRingedSpace.toRingedSpace)
          (tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ≠ Set.univ →
        0 < @invertibleCurveDegree k _ X f _ hdim
          (tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ))
          (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) := by
  intro n _ s ⟨x, hx⟩ hne
  exact invertibleCurveDegree_pos_of_eval_top_ne_zero
    (hL := DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (n : ℤ)) k f hdim _ s
    (eval_top_ne_zero_of_mem_nonvanishingLocus _ s hx)
    (Set.ne_univ_iff_exists_notMem _ |>.mp hne)

attribute [local instance] isInvertible_tensorPower

/-- The structure sheaf is an invertible module. -/
local instance : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
    (SheafOfModules.unit X.ringCatSheaf) :=
  Scheme.Modules.isInvertible_unit X

/-- `deg(𝓛^{⊗ n}) = n · deg(𝓛)` on a proper scheme of dimension at most one over a
field, for every integer `n`. -/
theorem invertibleCurveDegree_tensorPower_eq_mul [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℤ) :
    @invertibleCurveDegree k _ X f _ hdim
        (tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L n)
        (isInvertible_tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L n) =
      n * invertibleCurveDegree k f hdim L := by
  have step (a : ℤ) : invertibleCurveDegree k f hdim (tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (a + 1)) =
      invertibleCurveDegree k f hdim (tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L a) + invertibleCurveDegree k f hdim L := by
    have := tensorProduct_isInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property (tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L a) L
    exact (invertibleCurveDegree_eq_of_iso k f hdim (tensorPowerSuccIso X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L a)).symm.trans
      (invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k f hdim _ _)
  induction n using Int.induction_on with
  | zero => exact (invertibleCurveDegree_unit_eq_zero k f hdim).trans (zero_mul _).symm
  | succ m ih =>
    rw [step m, ih]
    ring
  | pred m ih =>
    have h := step (-(m : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    linarith

/-- An ample invertible module on a proper curve over a field has positive degree. This is one
direction of [Stacks, Tag 0B5X]. -/
@[stacks 0B5X "an ample module has positive degree"]
theorem invertibleCurveDegree_pos_of_isAmple_of_isCurve [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    0 < invertibleCurveDegree k f hdim L := by
  obtain ⟨-, hpt⟩ := hL
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨n, hn, s, hxs, haff⟩ := hpt x
  have h := invertibleCurveDegree_tensorPower_pos_of_nonvanishingLocus_ne_univ k f hdim L n hn s
    ⟨x, hxs⟩ fun h ↦ haff.ne_top_of_isCurve k f
      (TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_top.symm))
  rw [invertibleCurveDegree_tensorPower_eq_mul k f hdim L n] at h
  exact pos_of_mul_pos_right h (Int.natCast_nonneg n)

/-! ### The growth of `H⁰` along the powers -/

/-- Let `𝓛` be an invertible module on a proper curve `X` over a field `k`. Then `n · deg(𝓛) + dim_k
H⁰(X, 𝒪_X) - dim_k H¹(X, 𝒪_X) ≤ dim_k H⁰(X, 𝓛^{⊗ n})` for every integer `n`. -/
theorem le_finrank_cohomologyOverField_zero_tensorPower [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℤ) :
    n * invertibleCurveDegree k f hdim L +
          (Module.finrank k
            (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) : ℤ) -
        (Module.finrank k
          (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1) : ℤ) ≤
      (Module.finrank k (cohomologyOverField k f
        (tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L n) 0) : ℤ) := by
  have hdeg := invertibleCurveDegree_tensorPower_eq_mul k f hdim L n
  have hsub := @invertibleCurveDegree_eq_finrank_sub k _ X f _ hdim _
    (isInvertible_tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L n)
  have hnn : (0 : ℤ) ≤ (Module.finrank k (cohomologyOverField k f
      (tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L n) 1) : ℤ) := Int.natCast_nonneg _
  linarith [hdeg, hsub, hnn]

end AlgebraicGeometry
