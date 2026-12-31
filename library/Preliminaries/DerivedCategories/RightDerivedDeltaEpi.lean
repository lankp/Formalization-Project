/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedDeltaEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedDelta

/-!
# Epimorphisms in the long exact sequence of right derived functors

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence and `Q` an additive functor.

## Main results

* `DCAG.Cohomology.RightDerivedDelta.Horseshoe.epi_rightDerived_map_g`,
  `DCAG.Cohomology.RightDerivedDelta.epi_rightDerived_map_g`: if `Rⁿ⁺¹Q(X₁) = 0`, then
  `RⁿQ(X₂) ⟶ RⁿQ(X₃)` is an epimorphism.
* `DCAG.Cohomology.RightDerivedDelta.epi_map_g_of_isZero_rightDerived_one`: if `Q` is left exact and
  `R¹Q(X₁) = 0`, then `Q(X₂) ⟶ Q(X₃)` is an epimorphism.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v₁ v₂ u₁ u₂

namespace DCAG.Cohomology.RightDerivedDelta

variable {B : Type u₁} [Category.{v₁} B] [Abelian B]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

namespace Horseshoe

variable {S : ShortComplex B} (H : Horseshoe S) (Q : B ⥤ D) [Q.Additive]
  [HasInjectiveResolutions B]

include H in
/-- Let `S` be a short complex with a horseshoe resolution. If `Rⁿ⁺¹Q(X₁) = 0`, then
`RⁿQ(X₂) ⟶ RⁿQ(X₃)` is an epimorphism. -/
theorem epi_rightDerived_map_g (n : ℕ) (h' : IsZero ((Q.rightDerived (n + 1)).obj S.X₁)) :
    Epi ((Q.rightDerived n).map S.g) := by
  have hepi : Epi (HomologicalComplex.homologyMap (H.mapSequence Q).g n) :=
    (ShortComplex.exact_iff_epi _
      ((h'.of_iso (H.J₁.isoRightDerivedObj' Q (n + 1)).symm).eq_of_tgt _ 0)).1
      ((H.shortExact_mapSequence Q).homology_exact₃ n (n + 1) (ComplexShape.up_rel_succ n))
  rw [H.rightDerived_map_g Q n]
  infer_instance

end Horseshoe

section Existence

variable [EnoughInjectives B] {S : ShortComplex B} (hS : S.ShortExact) (Q : B ⥤ D) [Q.Additive]

include hS in
/-- If `Rⁿ⁺¹Q(X₁) = 0`, then `RⁿQ(X₂) ⟶ RⁿQ(X₃)` is an epimorphism. -/
theorem epi_rightDerived_map_g (n : ℕ) (h' : IsZero ((Q.rightDerived (n + 1)).obj S.X₁)) :
    Epi ((Q.rightDerived n).map S.g) :=
  (horseshoe hS).epi_rightDerived_map_g Q n h'

include hS in
/-- If `Q` is left exact and `R¹Q(X₁) = 0`, then `Q(X₂) ⟶ Q(X₃)` is an epimorphism. -/
theorem epi_map_g_of_isZero_rightDerived_one [PreservesFiniteLimits Q]
    (h : IsZero ((Q.rightDerived 1).obj S.X₁)) : Epi (Q.map S.g) := by
  have := epi_rightDerived_map_g hS Q 0 h
  have hepi : Epi (Q.rightDerivedZeroIsoSelf.hom.app S.X₂ ≫ Q.map S.g) := by
    rw [← Q.rightDerivedZeroIsoSelf.hom.naturality S.g]
    infer_instance
  exact epi_of_epi (Q.rightDerivedZeroIsoSelf.hom.app S.X₂) (Q.map S.g)

end Existence

end DCAG.Cohomology.RightDerivedDelta

end
