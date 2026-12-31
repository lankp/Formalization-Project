/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityGlobalProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import SchemeTheory.Descent.AffineBaseFamilyEffectivity
public import SchemeTheory.Descent.Scheme.EffectiveCriterion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.Descent.FamilyEffectivityAffineChartGluing
public import SchemeTheory.Schemes.AffinePreimageGluing

/-!
# The projections to the glued scheme

Let `D` be a descent datum for an fpqc covering family with target `S` whose restrictions to the
affine opens of `S` are effective, and let `X` be the scheme glued from their charts.  The
projections of the charts, on the parts of a component of `D` over the affine opens, glue to a
morphism from the component to `X`.

## Main definitions

* `AlgebraicGeometry.DescentData.restrictBaseObjIso`: a component of the restriction of `D` to `U`
  is the part over `U` of the component of `D`.
* `AlgebraicGeometry.DescentData.globalProj`: the projection to the glued scheme.

## Main results

* `AlgebraicGeometry.DescentData.ι_globalProj`: its restriction to the part over an affine open.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits MorphismOfSchemeFamilies

namespace DescentData

variable {S : Scheme.{u}}

section Preimage

attribute [local implicit_reducible] MorphismOfSchemeFamilies.ofRestrictBase
  MorphismOfSchemeFamilies.pulledBackDatum

/-- The part over `U` of the `i`-th component of a descent datum is the `i`-th component of its
restriction to `U`. -/
def restrictBaseObjIso (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f) (U : S.Opens)
    (i : 𝒰.I₀) :
    ((((D.obj i).hom ≫ 𝒰.f i) ⁻¹ᵁ U).toScheme) ≅
      pullback (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) :=
  (pullbackRestrictIsoRestrict (D.obj i).hom ((𝒰.f i) ⁻¹ᵁ U)).symm

/-- The isomorphism `restrictBaseObjIso` followed by the first projection is the inclusion. -/
@[reassoc]
lemma restrictBaseObjIso_hom_fst (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f)
    (U : S.Opens) (i : 𝒰.I₀) :
    (restrictBaseObjIso 𝒰 D U i).hom ≫ pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
      ((((D.obj i).hom ≫ 𝒰.f i) ⁻¹ᵁ U).ι) :=
  pullbackRestrictIsoRestrict_inv_fst (D.obj i).hom ((𝒰.f i) ⁻¹ᵁ U)

/-- The isomorphism `restrictBaseObjIso` followed by the second projection is the restriction of
the structure morphism. -/
@[reassoc]
lemma restrictBaseObjIso_hom_snd (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f)
    (U : S.Opens) (i : 𝒰.I₀) :
    (restrictBaseObjIso 𝒰 D U i).hom ≫ pullback.snd (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
      (D.obj i).hom ∣_ ((𝒰.f i) ⁻¹ᵁ U) :=
  (Iso.inv_comp_eq _).2
    (pullbackRestrictIsoRestrict_hom_morphismRestrict (D.obj i).hom ((𝒰.f i) ⁻¹ᵁ U)).symm

/-- The isomorphisms `restrictBaseObjIso` carry the inclusions to the morphisms
`restrictBaseObjMap`. -/
lemma homOfLE_comp_restrictBaseObjIso (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f)
    {V U : S.Opens} (h : V ≤ U) (i : 𝒰.I₀) :
    (D.obj i).left.homOfLE (((D.obj i).hom ≫ 𝒰.f i).preimage_mono h) ≫
        (restrictBaseObjIso 𝒰 D U i).hom =
      (restrictBaseObjIso 𝒰 D V i).hom ≫ restrictBaseObjMap 𝒰 D h i := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, restrictBaseObjIso_hom_fst, Scheme.homOfLE_ι, Category.assoc,
      restrictBaseObjMap_fst, restrictBaseObjIso_hom_fst]
  · rw [Category.assoc, restrictBaseObjIso_hom_snd, Category.assoc, restrictBaseObjMap_snd,
      restrictBaseObjIso_hom_snd_assoc]
    exact (morphismRestrict_homOfLE (D.obj i).hom ((𝒰.f i) ⁻¹ᵁ V) ((𝒰.f i) ⁻¹ᵁ U)
      ((𝒰.f i).preimage_mono h)).symm

end Preimage

section Global

attribute [local implicit_reducible] MorphismOfSchemeFamilies.ofRestrictBase
  MorphismOfSchemeFamilies.pulledBackDatum

variable {𝒰 : PreZeroHypercover.{u} S}
  (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) (D : DescentData 𝒰.f)
  (hD : ∀ U : S.affineOpens, ((MorphismOfSchemeFamilies.pullbackFunctor
    (MorphismOfSchemeFamilies.ofRestrictBase 𝒰 U.1)).functor.obj D).IsFamilyEffective)
  {X : Scheme.{u}}
  (c : ∀ U : S.affineOpens, (affineChart D hD U).base.left ⟶ X)
  (hcres : ∀ {V U : S.affineOpens} (h : V.1 ≤ U.1), res h𝒰 D hD h ≫ c U = c V)

/-- The projection of the `i`-th component of a descent datum to the glued scheme. -/
def globalProj (i : 𝒰.I₀) : (D.obj i).left ⟶ X :=
  Scheme.glueOverAffinePreimages ((D.obj i).hom ≫ 𝒰.f i)
    (fun U ↦ (restrictBaseObjIso 𝒰 D U.1 i).hom ≫ (affineChart D hD U).proj i ≫ c U)
    (fun U V hUV ↦ by
      rw [← Category.assoc, homOfLE_comp_restrictBaseObjIso 𝒰 D hUV i, Category.assoc]
      exact whisker_eq _ ((proj_comp_res_assoc h𝒰 D hD hUV i (c V)).symm.trans
        (whisker_eq _ (hcres hUV))))

/-- On the part over an affine open `U`, the morphism `globalProj` is the projection of the chart
over `U` followed by `c U`. -/
@[reassoc]
lemma ι_globalProj (U : S.affineOpens) (i : 𝒰.I₀) :
    ((((D.obj i).hom ≫ 𝒰.f i) ⁻¹ᵁ U.1).ι) ≫ globalProj h𝒰 D hD c hcres i =
      (restrictBaseObjIso 𝒰 D U.1 i).hom ≫ (affineChart D hD U).proj i ≫ c U :=
  Scheme.ι_glueOverAffinePreimages _ _ _ U

end Global

end DescentData

end AlgebraicGeometry

end

end
