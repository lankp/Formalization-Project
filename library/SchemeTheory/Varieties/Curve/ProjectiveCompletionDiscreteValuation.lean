/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/ProjectiveCompletionDiscreteValuation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.NormalizationQuotient.Defs
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
public import SchemeTheory.Varieties.Curve.ProjectiveCompletion
public import SchemeTheory.Varieties.Defs.Dimension.Specialization

/-!
# The local rings at the non-generic points of a scheme of dimension one

On a scheme of dimension at most one, locally of finite type over a field, the local ring at a point
that is not the generic point of an irreducible component has Krull dimension one. This is a step in
the proof of [Stacks, Tag 0BXW], where these local rings are discrete valuation rings.

## Main results

* `DCAG.CurveProjectiveCompletion.ringKrullDim_stalk_eq_one_of_notMem_genericPoints`: the Krull
  dimension of the local ring.

## References

* [Stacks Project, Tag 0BXW](https://stacks.math.columbia.edu/tag/0BXW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.CurveProjectiveCompletion

/-! ### The local ring at a point which is not generic -/

/-- Let `Z` be a scheme of dimension at most one, locally of finite type over a field, and let `U`
be a subset that contains the generic points of all irreducible components. Then the local ring of
`Z` at every point outside `U` has Krull dimension one. -/
theorem ringKrullDim_stalk_eq_one_of_notMem_genericPoints (k : Type u) [Field k]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (hdim : topologicalKrullDim (Z : Type u) ≤ 1) {U : Set Z}
    (hgeneric : genericPoints Z ⊆ U) {z : Z} (hz : z ∉ U) :
    ringKrullDim (Z.presheaf.stalk z) = 1 := by
  obtain ⟨η, hηz, hηU⟩ := exists_specializes_mem_of_genericPoints_subset hgeneric z
  have hne : η ≠ z := fun h ↦ hz (h ▸ hηU)
  have hlt := krullDimOfRing_stalk_lt_of_specialization k Z g hηz hne
  have hle : ringKrullDim (Z.presheaf.stalk z) ≤ 1 :=
    (DCAG.AlgebraicGeometry.NormalizationQuotient.ringKrullDim_stalk_le_topologicalKrullDim
      Z z).trans hdim
  have hpos : 0 < ringKrullDim (Z.presheaf.stalk z) :=
    lt_of_le_of_lt (ringKrullDim_nonneg_of_nontrivial) hlt
  cases hd : ringKrullDim (Z.presheaf.stalk z) with
  | bot => simp [hd] at hpos
  | coe d =>
    cases d with
    | top =>
      have hfalse : (1 : WithBot ℕ∞) = ⊤ := by simpa [hd] using hle
      exact absurd (WithBot.coe_injective hfalse) (WithTop.coe_ne_top (a := (1 : ℕ)))
    | coe m =>
      have hm : m = 1 := by
        norm_num [hd] at hpos hle
        lia
      simp [hm]

end DCAG.CurveProjectiveCompletion
