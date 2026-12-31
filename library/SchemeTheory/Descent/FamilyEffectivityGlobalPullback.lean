/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityGlobalPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.Descent.FamilyEffectivityGlobalProjection

/-!
# The components of a descent datum as base changes of the glued scheme

Let `D` be a descent datum for an fpqc covering family with target `S` whose restrictions to the
affine opens of `S` are effective.  The components of `D` are the base changes of the scheme glued
from the charts of these restrictions.

## Main definitions

* `AlgebraicGeometry.Scheme.affinePreimageCover`: the open covering of a scheme over `S` by the
  preimages of the affine opens of `S`.

## Main results

* `AlgebraicGeometry.DescentData.isPullback_globalProj`: the components are base changes.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace MorphismOfSchemeFamilies

/-- The open covering of a scheme over `S` by the preimages of the affine opens of `S`. -/
def Scheme.affinePreimageCover {S T : Scheme.{u}} (g : T ⟶ S) : T.OpenCover where
  I₀ := S.affineOpens
  X U := (g ⁻¹ᵁ U.1).toScheme
  f U := (g ⁻¹ᵁ U.1).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨V, hV, hxV, -⟩ :=
      Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens S) (U := ⊤) (Opens.mem_top (g x))
    exact ⟨⟨V, hV⟩, ⟨⟨x, hxV⟩, rfl⟩⟩

namespace DescentData

variable {S : Scheme.{u}}

section GlobalPullback

attribute [local implicit_reducible] MorphismOfSchemeFamilies.ofRestrictBase
  MorphismOfSchemeFamilies.pulledBackDatum

variable {𝒰 : PreZeroHypercover.{u} S}
  (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) (D : DescentData 𝒰.f)
  (hD : ∀ U : S.affineOpens, ((MorphismOfSchemeFamilies.pullbackFunctor
    (MorphismOfSchemeFamilies.ofRestrictBase 𝒰 U.1)).functor.obj D).IsFamilyEffective)
  {X : Scheme.{u}} (p : X ⟶ S)
  (c : ∀ U : S.affineOpens, (affineChart D hD U).base.left ⟶ X)
  (hcres : ∀ {V U : S.affineOpens} (h : V.1 ≤ U.1), res h𝒰 D hD h ≫ c U = c V)

/-- The projection to the glued scheme, on a component of the restriction to an affine open `U`,
is the projection of the chart over `U` followed by `c U`. -/
@[reassoc]
lemma fst_comp_globalProj (U : S.affineOpens) (i : 𝒰.I₀) :
    pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U.1).ι) ≫ globalProj h𝒰 D hD c hcres i =
      (affineChart D hD U).proj i ≫ c U := by
  refine (cancel_epi (restrictBaseObjIso 𝒰 D U.1 i).hom).mp ?_
  rw [← Category.assoc, restrictBaseObjIso_hom_fst]
  exact ι_globalProj h𝒰 D hD c hcres U i

include hcres hD h𝒰 p in
/-- Every component of the descent datum is the base change of the glued scheme. -/
lemma isPullback_globalProj
    (hc : ∀ U : S.affineOpens, IsPullback (affineChart D hD U).base.hom (c U) U.1.ι p)
    (i : 𝒰.I₀) :
    IsPullback (globalProj h𝒰 D hD c hcres i) (D.obj i).hom p (𝒰.f i) := by
  refine (Scheme.isPullback_of_openCover (D.obj i).hom (globalProj h𝒰 D hD c hcres i)
    (𝒰.f i) p (Scheme.affinePreimageCover (𝒰.f i)) fun U ↦ ?_).flip
  have h1 : IsPullback (pullback.snd (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U.1).ι))
      (pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U.1).ι) ≫ globalProj h𝒰 D hD c hcres i)
      ((((𝒰.f i) ⁻¹ᵁ U.1).ι) ≫ 𝒰.f i) p := by
    rw [fst_comp_globalProj h𝒰 D hD c hcres U i, ← morphismRestrict_ι (𝒰.f i) U.1]
    exact (((affineChart D hD U).isPullback i).flip).paste_vert (hc U)
  exact h1

end GlobalPullback

end DescentData

end AlgebraicGeometry

end

end
