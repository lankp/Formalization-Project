/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuotientByFiniteRelation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent

/-!
# The relative Proj of an algebraic space

Let `X` be an algebraic space with an étale presentation `R ⇉ U`, and `𝒜` a quasi-coherent
graded `𝒪_X`-algebra.  Let `P_U` and `P_R` be the relative Proj of `𝒜` on `U` and on `R`.  Then
`P_R ⇉ P_U` is an étale equivalence relation, its quotient is `Proj_X(𝒜)`, and `P_U` is the base
change of `Proj_X(𝒜)` to `U`.

## Main definitions

* `Space.RelativeProjGlueingData`: a presentation of `X`, the schemes `P_U` and `P_R` and the
  descent datum.
* `Space.RelativeProjGlueingData.toBaseQuotient`: the morphism `Proj_X(𝒜) ⟶ U/R`.

## Main results

* `Space.RelativeProjGlueingData.isPullback_chart_toBase`: `P_U` is the fibre product of `Proj_X(𝒜)`
  and `U` over `X`.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

open DCAG.Groupoids

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A presentation `R ⇉ U` of `X`, the schemes `P_U` and `P_R`, each the relative Proj of a graded
algebra, and the descent datum which makes `P_R` the base change of `P_U` along both morphisms
`R ⟶ U`. -/
structure RelativeProjGlueingData (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) extends ProjDescentData B S hS X hX where
  /-- The relative Proj situation the algebra induces on the presenting scheme. -/
  chartSituation : DCAG.RelativeProj.Situation.{u}
  /-- The relative Proj situation the algebra induces on the relation scheme. -/
  relationSituation : DCAG.RelativeProj.Situation.{u}
  /-- The presenting scheme is the base of its situation. -/
  chartBaseIso :
    (BigFppfOver.toScheme B S hS).obj presentation.U ≅ chartSituation.base
  /-- The relation scheme is the base of its situation. -/
  relationBaseIso :
    (BigFppfOver.toScheme B S hS).obj presentation.R ≅ relationSituation.base
  /-- `P_U` is the relative Proj of the situation on the chart. -/
  projChartIso :
    (BigFppfOver.toScheme B S hS).obj projChart ≅ chartSituation.relativeProj
  /-- The structure morphism is that of the relative Proj. -/
  projChartHom_comp :
    (BigFppfOver.toScheme B S hS).map projChartHom ≫ chartBaseIso.hom =
      projChartIso.hom ≫ DCAG.RelativeProj.Situation.relativeProjToBase chartSituation
  /-- `P_R` is the relative Proj of the situation on the relation scheme. -/
  projRelationIso :
    (BigFppfOver.toScheme B S hS).obj projRelation ≅ relationSituation.relativeProj
  /-- The structure morphism is that of the relative Proj. -/
  projRelationHom_comp :
    (BigFppfOver.toScheme B S hS).map projRelationHom ≫ relationBaseIso.hom =
      projRelationIso.hom ≫ DCAG.RelativeProj.Situation.relativeProjToBase relationSituation

namespace RelativeProjGlueingData

variable {B S hS} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
  (d : RelativeProjGlueingData B S hS X hX)

/-- A cartesian square of the site is one of `S`-schemes. -/
theorem isPullback_post {W Y Z T : BigFppfOver B S hS} {f : W ⟶ Y} {g : W ⟶ Z}
    {h : Y ⟶ T} {i : Z ⟶ T} (H : IsPullback f g h i) :
    IsPullback ((Over.post B.inclusion).map f) ((Over.post B.inclusion).map g)
      ((Over.post B.inclusion).map h) ((Over.post B.inclusion).map i) :=
  IsPullback.of_map_of_faithful (Over.forget _)
    ((BigFppfOver.toScheme B S hS).map_isPullback H)

/-- The relation `R ⇉ U`. -/
noncomputable abbrev baseRel : PreRelation ((Over.post B.inclusion).obj d.presentation.R)
    ((Over.post B.inclusion).obj d.presentation.U) :=
  relation B S hS d.presentation.source d.presentation.target

/-- The target morphism of `R ⇉ U`. -/
theorem baseRel_target :
    d.baseRel.target = (Over.post B.inclusion).map d.presentation.target :=
  prod.lift_fst _ _

/-- The source morphism of `R ⇉ U`. -/
theorem baseRel_source :
    d.baseRel.source = (Over.post B.inclusion).map d.presentation.source :=
  prod.lift_snd _ _

/-- `R ⇉ U` is an étale equivalence relation. -/
instance isEtaleEquivalenceRelation_baseRel : IsEtaleEquivalenceRelation d.baseRel :=
  d.presentation.isEtaleEquivalenceRelation

/-- `P_R ⟶ R` and `P_U ⟶ U` commute with the source morphisms. -/
theorem projRelationHom_comp_baseRel_source :
    (Over.post B.inclusion).map d.projRelationHom ≫ d.baseRel.source =
      d.pre.source ≫ (Over.post B.inclusion).map d.projChartHom := by
  rw [d.baseRel_source, d.pre_source, ← Functor.map_comp, ← Functor.map_comp,
    d.isPullback_projSource.w]

/-- `P_R ⟶ R` and `P_U ⟶ U` commute with the target morphisms. -/
theorem projRelationHom_comp_baseRel_target :
    (Over.post B.inclusion).map d.projRelationHom ≫ d.baseRel.target =
      d.pre.target ≫ (Over.post B.inclusion).map d.projChartHom := by
  rw [d.baseRel_target, d.pre_target, ← Functor.map_comp, ← Functor.map_comp,
    d.isPullback_projTarget.w]

/-- `P_R` is the base change of `P_U` along the source morphism, as `S`-schemes. -/
theorem isPullback_pre_source :
    IsPullback ((Over.post B.inclusion).map d.projRelationHom) d.pre.source
      d.baseRel.source ((Over.post B.inclusion).map d.projChartHom) := by
  rw [d.pre_source, d.baseRel_source]
  exact isPullback_post d.isPullback_projSource.flip

section Quotient

/-- The quotient `U/R`. -/
noncomputable def baseQuotient : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.baseRel).obj

/-- The quotient map `h_U ⟶ U/R`. -/
noncomputable def baseChart : yoneda.obj d.presentation.U ⟶ d.baseQuotient :=
  quotientMap B S hS d.presentation.source d.presentation.target

/-- The quotient map in terms of the points of `U`. -/
theorem baseChart_eq : d.baseChart = yonedaToPoints (Over.post B.inclusion) d.presentation.U ≫
    toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.baseRel :=
  yonedaEquiv_symm_app_toQuotientSheaf _ _ _ _

/-- The morphism `Proj_X(𝒜) ⟶ U/R`. -/
noncomputable def toBaseQuotient : d.relativeProj ⟶ d.baseQuotient :=
  (quotientSheafMap (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.pre d.baseRel
    ((Over.post B.inclusion).map d.projRelationHom)
    ((Over.post B.inclusion).map d.projChartHom)
    d.projRelationHom_comp_baseRel_source d.projRelationHom_comp_baseRel_target).hom

/-- `P_U` is the fibre product of `Proj_X(𝒜)` and `U` over `U/R`. -/
theorem isPullback_chart :
    IsPullback d.chart (yoneda.map d.projChartHom) d.toBaseQuotient d.baseChart := by
  refine (isPullback_toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
    d.pre d.baseRel _ _ d.projRelationHom_comp_baseRel_source
    d.projRelationHom_comp_baseRel_target d.isPullback_pre_source
    (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS _)
    (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS _)).of_iso'
    (asIso (yonedaToPoints (Over.post B.inclusion) d.projChart)) (Iso.refl _)
    (asIso (yonedaToPoints (Over.post B.inclusion) d.presentation.U)) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · exact d.chart_eq.symm.trans (Category.comp_id _).symm
  · exact yonedaToPoints_naturality (Over.post B.inclusion) d.projChartHom
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact d.baseChart_eq.symm.trans (Category.comp_id _).symm

/-- A morphism from `h_U` to a sheaf which is equal on the two images of `R` factors uniquely
through `X`. -/
theorem existsUnique_desc_toSpace (A : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (k : yoneda.obj d.presentation.U ⟶ A.obj)
    (hk : yoneda.map d.presentation.source ≫ k = yoneda.map d.presentation.target ≫ k) :
    ∃! c : X ⟶ A.obj, d.presentation.toSpace ≫ c = k :=
  existsUnique_desc_of_surjective_etale_atlas B S hS hX.isSheaf d.presentation.toSpace
    d.presentation.isPullback.flip d.presentation.surjective d.presentation.etale
    A.property k hk

/-- `X` is isomorphic to `U/R` under `U`. -/
theorem exists_iso_baseQuotient :
    ∃ e : X ≅ d.baseQuotient, d.presentation.toSpace ≫ e.hom = d.baseChart := by
  obtain ⟨e, he⟩ := exists_iso_quotientSheaf_of_descent (BigFppfOver.topology B S hS)
    (Over.post B.inclusion) d.presentation.source d.presentation.target
    d.baseRel_source d.baseRel_target hX.isSheaf d.presentation.toSpace
    d.presentation.isPullback.w.symm d.existsUnique_desc_toSpace
  exact ⟨e, he.trans d.baseChart_eq.symm⟩

/-- The structure morphism `Proj_X(𝒜) ⟶ X` is the composite with `U/R`. -/
private theorem toBase_eq_toBaseQuotient_comp (e : X ≅ d.baseQuotient)
    (he : d.presentation.toSpace ≫ e.hom = d.baseChart) :
    d.toBase = d.toBaseQuotient ≫ e.inv := by
  have hff : (Over.post B.inclusion).op.whiskerLeft
        (yoneda.map ((Over.post B.inclusion).map d.projChartHom)) ≫
      inv (yonedaToPoints (Over.post B.inclusion) d.presentation.U) =
      inv (yonedaToPoints (Over.post B.inclusion) d.projChart) ≫
        yoneda.map d.projChartHom := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact yonedaToPoints_naturality (Over.post B.inclusion) d.projChartHom
  have hbase : toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
        d.baseRel ≫ e.inv =
      inv (yonedaToPoints (Over.post B.inclusion) d.presentation.U) ≫
        d.presentation.toSpace := by
    rw [← cancel_epi (yonedaToPoints (Over.post B.inclusion) d.presentation.U),
      IsIso.hom_inv_id_assoc]
    exact ((reassoc_of% d.baseChart_eq) e.inv).symm.trans (by simp [← he])
  have hmap : toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.pre ≫
      d.toBaseQuotient = (Over.post B.inclusion).op.whiskerLeft
        (yoneda.map ((Over.post B.inclusion).map d.projChartHom)) ≫
      toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.baseRel :=
    toQuotientSheaf_comp_quotientSheafMap (BigFppfOver.topology B S hS)
      (Over.post B.inclusion) d.pre d.baseRel _ _
      d.projRelationHom_comp_baseRel_source d.projRelationHom_comp_baseRel_target
  have hfac : toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.pre ≫
      d.toBaseQuotient ≫ e.inv =
      inv (yonedaToPoints (Over.post B.inclusion) d.projChart) ≫
        yoneda.map d.projChartHom ≫ d.presentation.toSpace :=
    ((reassoc_of% hmap) e.inv).trans
      ((congrArg (_ ≫ ·) hbase).trans ((reassoc_of% hff) d.presentation.toSpace))
  exact d.toBase_eq.trans (Sheaf.hom_ext_iff.mp (quotientSheafDesc_unique
      (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.pre ⟨X, hX.isSheaf⟩ _
      d.sourceMap_comp ⟨d.toBaseQuotient ≫ e.inv⟩ hfac)).symm

/-- `P_U` is the fibre product of `Proj_X(𝒜)` and `U` over `X`. -/
theorem isPullback_chart_toBase :
    IsPullback d.chart (yoneda.map d.projChartHom) d.toBase d.presentation.toSpace := by
  obtain ⟨e, he⟩ := d.exists_iso_baseQuotient
  rw [d.toBase_eq_toBaseQuotient_comp e he]
  exact d.isPullback_chart.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
    (by simp) (by simp) (by simp) (by simp [← he])

end Quotient

end RelativeProjGlueingData

end AlgebraicGeometry.Space
