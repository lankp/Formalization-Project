/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityAffineChartGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Descent.RelativeGluingOverBasis
public import SchemeTheory.Descent.FamilyEffectivityRestrictionTransport

/-!
# Gluing charts over the affine opens of the base

Let `D` be a descent datum for an fpqc covering family with target `S` whose restrictions to the
affine opens of `S` are effective.  The schemes of charts of these restrictions, with the morphisms
between them for inclusions of affine opens, glue to a scheme over `S`.

## Main definitions

* `AlgebraicGeometry.DescentData.affineChart`: a chart of the restriction to an affine open.
* `AlgebraicGeometry.DescentData.res`: the morphism between the schemes over nested affine opens.
* `AlgebraicGeometry.DescentData.basisGluingData`: the gluing datum.

## Main results

* `AlgebraicGeometry.DescentData.res_trans`: the morphisms compose.
* `AlgebraicGeometry.DescentData.exists_glued_chart`: the glued scheme.

## References

* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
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

/-- The morphism between the components of the restrictions of a descent datum to opens `V ≤ U`. -/
def restrictBaseObjMap (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f) {V U : S.Opens}
    (h : V ≤ U) (i : 𝒰.I₀) :
    pullback (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ V).ι) ⟶
      pullback (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) :=
  pullback.map _ _ _ _ (𝟙 _) ((𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h)) (𝟙 _)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (by rw [Category.comp_id, Scheme.homOfLE_ι])

/-- The first projection of `restrictBaseObjMap`. -/
@[reassoc (attr := simp)]
lemma restrictBaseObjMap_fst (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f)
    {V U : S.Opens} (h : V ≤ U) (i : 𝒰.I₀) :
    restrictBaseObjMap 𝒰 D h i ≫ pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
      pullback.fst (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ V).ι) := by
  rw [restrictBaseObjMap, pullback.lift_fst, Category.comp_id]

/-- The second projection of `restrictBaseObjMap`. -/
@[reassoc (attr := simp)]
lemma restrictBaseObjMap_snd (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f)
    {V U : S.Opens} (h : V ≤ U) (i : 𝒰.I₀) :
    restrictBaseObjMap 𝒰 D h i ≫ pullback.snd (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ U).ι) =
      pullback.snd (D.obj i).hom (((𝒰.f i) ⁻¹ᵁ V).ι) ≫
        (𝒰.X i).homOfLE ((𝒰.f i).preimage_mono h) :=
  pullback.lift_snd _ _ _

/-- The morphisms `restrictBaseObjMap` compose. -/
lemma restrictBaseObjMap_trans (𝒰 : PreZeroHypercover.{u} S) (D : DescentData 𝒰.f)
    {W V U : S.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (i : 𝒰.I₀) :
    restrictBaseObjMap 𝒰 D (hWV.trans hVU) i =
      restrictBaseObjMap 𝒰 D hWV i ≫ restrictBaseObjMap 𝒰 D hVU i := by
  refine pullback.hom_ext ?_ ?_
  · rw [restrictBaseObjMap_fst, Category.assoc, restrictBaseObjMap_fst, restrictBaseObjMap_fst]
  · rw [restrictBaseObjMap_snd, Category.assoc, restrictBaseObjMap_snd,
      restrictBaseObjMap_snd_assoc, Scheme.homOfLE_homOfLE]

section Chosen

attribute [local implicit_reducible] MorphismOfSchemeFamilies.ofRestrictBase
  MorphismOfSchemeFamilies.pulledBackDatum

variable {𝒰 : PreZeroHypercover.{u} S}
  (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) (D : DescentData 𝒰.f)
  (hD : ∀ U : S.affineOpens, ((MorphismOfSchemeFamilies.pullbackFunctor
    (MorphismOfSchemeFamilies.ofRestrictBase 𝒰 U.1)).functor.obj D).IsFamilyEffective)

/-- A chart of the restriction of a descent datum to an affine open of the base. -/
def affineChart (U : S.affineOpens) : (pulledBackDatum (ofRestrictBase 𝒰 U.1) D).Chart :=
  (nonempty_chart_of_isFamilyEffective _ (hD U)).some

include h𝒰 in
/-- For affine opens `V ≤ U`, the scheme of the chart over `V` is the part over `V` of that over
`U`, compatibly with the projections. -/
lemma exists_res {V U : S.affineOpens} (h : V.1 ≤ U.1) :
    ∃ r : (affineChart D hD V).base.left ⟶ (affineChart D hD U).base.left,
      IsPullback r (affineChart D hD V).base.hom (affineChart D hD U).base.hom
          (S.homOfLE h) ∧
        ∀ i, (affineChart D hD V).proj i ≫ r =
          restrictBaseObjMap 𝒰 D h i ≫ (affineChart D hD U).proj i := by
  obtain ⟨r, hr, hrproj⟩ := exists_isPullback_restrictBase 𝒰 D h (affineChart D hD U)
    (fun i ↦ ((𝒰.f i) ⁻¹ᵁ V.1).ι) (fun i ↦ (morphismRestrict_ι (𝒰.f i) V.1).symm)
    (funext fun i ↦ (Scheme.homOfLE_ι (𝒰.X i) ((𝒰.f i).preimage_mono h)).symm)
    (PreZeroHypercover.mem_fpqcPrecoverage_restrictBase 𝒰 V.1 h𝒰) (affineChart D hD V)
  exact ⟨r, hr, fun i ↦ hrproj i (restrictBaseObjMap 𝒰 D h i)
    (restrictBaseObjMap_fst 𝒰 D h i) (restrictBaseObjMap_snd 𝒰 D h i)⟩

/-- The morphism between the schemes of the charts over affine opens `V ≤ U`. -/
def res {V U : S.affineOpens} (h : V.1 ≤ U.1) :
    (affineChart D hD V).base.left ⟶ (affineChart D hD U).base.left :=
  (exists_res h𝒰 D hD h).choose

/-- The morphism `res` exhibits the scheme over `V` as the part over `V` of the scheme over `U`. -/
lemma isPullback_res {V U : S.affineOpens} (h : V.1 ≤ U.1) :
    IsPullback (res h𝒰 D hD h) (affineChart D hD V).base.hom
      (affineChart D hD U).base.hom (S.homOfLE h) :=
  (exists_res h𝒰 D hD h).choose_spec.1

/-- The morphism `res` is compatible with the projections of the charts. -/
@[reassoc]
lemma proj_comp_res {V U : S.affineOpens} (h : V.1 ≤ U.1) (i : 𝒰.I₀) :
    (affineChart D hD V).proj i ≫ res h𝒰 D hD h =
      restrictBaseObjMap 𝒰 D h i ≫ (affineChart D hD U).proj i :=
  (exists_res h𝒰 D hD h).choose_spec.2 i

/-- The morphisms `res` compose. -/
lemma res_trans {W V U : S.affineOpens} (hWV : W.1 ≤ V.1) (hVU : V.1 ≤ U.1) :
    res h𝒰 D hD (hWV.trans hVU) = res h𝒰 D hD hWV ≫ res h𝒰 D hD hVU := by
  refine Chart.hom_ext_of_comp_eq_of_fpqc
    (PreZeroHypercover.mem_fpqcPrecoverage_restrictBase 𝒰 W.1 h𝒰) (affineChart D hD W)
    (S.homOfLE (hWV.trans hVU)) (affineChart D hD U).base.hom
    (isPullback_res h𝒰 D hD (hWV.trans hVU)).w ?_ fun i ↦ ?_
  · rw [Category.assoc, (isPullback_res h𝒰 D hD hVU).w, ← Category.assoc,
      (isPullback_res h𝒰 D hD hWV).w, Category.assoc, Scheme.homOfLE_homOfLE]
  · exact (proj_comp_res h𝒰 D hD (hWV.trans hVU) i).trans <|
      (eq_whisker (restrictBaseObjMap_trans 𝒰 D hWV hVU i) _).trans <|
        (Category.assoc _ _ _).trans <| (whisker_eq _ (proj_comp_res h𝒰 D hD hVU i).symm).trans
          (proj_comp_res_assoc h𝒰 D hD hWV i _).symm

/-- The gluing datum over the affine opens of the base formed by the schemes of the charts. -/
def basisGluingData : Scheme.BasisGluingData S S.affineOpens where
  obj U := (affineChart D hD U).base.left
  proj U := (affineChart D hD U).base.hom
  res h := res h𝒰 D hD h
  isPullback_res h := isPullback_res h𝒰 D hD h
  res_trans hWV hVU := res_trans h𝒰 D hD hWV hVU

/-- The schemes of the charts over the affine opens of the base glue to a scheme over the base,
of which they are the parts over the affine opens. -/
lemma exists_glued_chart :
    ∃ (X : Scheme.{u}) (p : X ⟶ S)
      (c : ∀ U : S.affineOpens, (affineChart D hD U).base.left ⟶ X),
      (∀ U : S.affineOpens,
          IsPullback (affineChart D hD U).base.hom (c U) U.1.ι p) ∧
        ∀ {V U : S.affineOpens} (h : V.1 ≤ U.1), res h𝒰 D hD h ≫ c U = c V :=
  Scheme.BasisGluingData.exists_isPullback_res_comp (Scheme.isBasis_affineOpens S)
    (basisGluingData h𝒰 D hD)

end Chosen

end DescentData

end AlgebraicGeometry

end

end
