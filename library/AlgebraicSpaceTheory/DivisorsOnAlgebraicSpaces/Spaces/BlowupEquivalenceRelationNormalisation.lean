/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupEquivalenceRelationNormalisation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupEquivalenceRelation
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat

/-!
# Reflexivity and symmetry of the glueing relation of a blowup

Let `(U, R)` be an étale presentation of an algebraic space `X`, `𝓘` a quasi-coherent sheaf of
ideals of `𝒪_X`, and `P_U`, `P_R` the relative `Proj` of the Rees algebras of `𝓘|_U` and `𝓘|_R`. The
diagonal `U ⟶ R` and the symmetry `R ⟶ R` of the relation induce morphisms `P_U ⟶ P_R` and
`P_R ⟶ P_R`, which make the relation `P_R ⇉ P_U` reflexive and symmetric.

## Main definitions

* `AlgebraicGeometry.Space.presentationDiag` and `AlgebraicGeometry.Space.presentationSym` are the
  diagonal and the symmetry of the relation.
* `AlgebraicGeometry.Space.reesProjDiag` and `AlgebraicGeometry.Space.reesProjSym` are the induced
  morphisms of relative `Proj`.

## Main results

* `AlgebraicGeometry.Space.reflexivity_post_reesProj`: `P_R ⇉ P_U` is reflexive.
* `AlgebraicGeometry.Space.symmetry_post_reesProj`: `P_R ⇉ P_U` is symmetric.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-! ### The diagonal and the symmetry of the relation -/

/-- The diagonal `U ⟶ R` of the relation of an étale presentation. -/
def presentationDiag (P : Presentation B S hS X.obj X.property) : P.U ⟶ P.R :=
  yoneda.preimage (P.isPullback.lift (𝟙 (yoneda.obj P.U)) (𝟙 (yoneda.obj P.U)) rfl)

/-- The diagonal is a section of the target leg. -/
theorem presentationDiag_comp_target (P : Presentation B S hS X.obj X.property) :
    presentationDiag P ≫ P.target = 𝟙 P.U := by
  refine yoneda.map_injective ?_
  rw [CategoryTheory.Functor.map_comp, presentationDiag, yoneda.map_preimage,
    P.isPullback.lift_fst]
  exact (CategoryTheory.Functor.map_id yoneda P.U).symm

/-- The diagonal is a section of the source leg. -/
theorem presentationDiag_comp_source (P : Presentation B S hS X.obj X.property) :
    presentationDiag P ≫ P.source = 𝟙 P.U := by
  refine yoneda.map_injective ?_
  rw [CategoryTheory.Functor.map_comp, presentationDiag, yoneda.map_preimage,
    P.isPullback.lift_snd]
  exact (CategoryTheory.Functor.map_id yoneda P.U).symm

/-- The symmetry `R ⟶ R` of the relation of an étale presentation, which exchanges its two
projections. -/
def presentationSym (P : Presentation B S hS X.obj X.property) : P.R ⟶ P.R :=
  yoneda.preimage (P.isPullback.lift (yoneda.map P.source) (yoneda.map P.target)
    P.isPullback.w.symm)

/-- The symmetry carries the target leg to the source leg. -/
theorem presentationSym_comp_target (P : Presentation B S hS X.obj X.property) :
    presentationSym P ≫ P.target = P.source := by
  refine yoneda.map_injective ?_
  rw [CategoryTheory.Functor.map_comp, presentationSym, yoneda.map_preimage,
    P.isPullback.lift_fst]

/-- The symmetry carries the source leg to the target leg. -/
theorem presentationSym_comp_source (P : Presentation B S hS X.obj X.property) :
    presentationSym P ≫ P.source = P.target := by
  refine yoneda.map_injective ?_
  rw [CategoryTheory.Functor.map_comp, presentationSym, yoneda.map_preimage,
    P.isPullback.lift_snd]

/-! ### Étaleness -/

/-- The diagonal is a section of the target leg, read on the underlying schemes. -/
theorem toScheme_map_presentationDiag_comp_target
    (P : Presentation B S hS X.obj X.property) :
    (BigFppfOver.toScheme B S hS).map (presentationDiag P) ≫
        (BigFppfOver.toScheme B S hS).map P.target =
      𝟙 ((BigFppfOver.toScheme B S hS).obj P.U) := by
  rw [← CategoryTheory.Functor.map_comp, presentationDiag_comp_target,
    CategoryTheory.Functor.map_id]

/-- The diagonal is a section of the source leg, read on the underlying schemes. -/
theorem toScheme_map_presentationDiag_comp_source
    (P : Presentation B S hS X.obj X.property) :
    (BigFppfOver.toScheme B S hS).map (presentationDiag P) ≫
        (BigFppfOver.toScheme B S hS).map P.source =
      𝟙 ((BigFppfOver.toScheme B S hS).obj P.U) := by
  rw [← CategoryTheory.Functor.map_comp, presentationDiag_comp_source,
    CategoryTheory.Functor.map_id]

/-- The symmetry exchanges the two legs, read on the underlying schemes. -/
theorem toScheme_map_presentationSym_comp_target
    (P : Presentation B S hS X.obj X.property) :
    (BigFppfOver.toScheme B S hS).map (presentationSym P) ≫
        (BigFppfOver.toScheme B S hS).map P.target =
      (BigFppfOver.toScheme B S hS).map P.source := by
  rw [← CategoryTheory.Functor.map_comp, presentationSym_comp_target]

/-- The symmetry exchanges the two legs, read on the underlying schemes. -/
theorem toScheme_map_presentationSym_comp_source
    (P : Presentation B S hS X.obj X.property) :
    (BigFppfOver.toScheme B S hS).map (presentationSym P) ≫
        (BigFppfOver.toScheme B S hS).map P.source =
      (BigFppfOver.toScheme B S hS).map P.target := by
  rw [← CategoryTheory.Functor.map_comp, presentationSym_comp_source]

/-- The diagonal of the relation is étale. -/
theorem etale_toScheme_map_presentationDiag (P : Presentation B S hS X.obj X.property) :
    Etale ((BigFppfOver.toScheme B S hS).map (presentationDiag P)) := by
  have := etale_toScheme_map_presentation_target P
  have : Etale ((BigFppfOver.toScheme B S hS).map (presentationDiag P) ≫
      (BigFppfOver.toScheme B S hS).map P.target) := by
    rw [toScheme_map_presentationDiag_comp_target]
    infer_instance
  exact Etale.of_comp _ ((BigFppfOver.toScheme B S hS).map P.target)

/-- The diagonal of the relation is flat. -/
instance flat_toScheme_map_presentationDiag (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map (presentationDiag P)) :=
  have := etale_toScheme_map_presentationDiag P
  inferInstance

/-- The symmetry of the relation is étale. -/
theorem etale_toScheme_map_presentationSym (P : Presentation B S hS X.obj X.property) :
    Etale ((BigFppfOver.toScheme B S hS).map (presentationSym P)) := by
  have := etale_toScheme_map_presentation_target P
  have := etale_toScheme_map_presentation_source P
  have : Etale ((BigFppfOver.toScheme B S hS).map (presentationSym P) ≫
      (BigFppfOver.toScheme B S hS).map P.target) := by
    rw [toScheme_map_presentationSym_comp_target]
    infer_instance
  exact Etale.of_comp _ ((BigFppfOver.toScheme B S hS).map P.target)

/-- The symmetry of the relation is flat. -/
instance flat_toScheme_map_presentationSym (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map (presentationSym P)) :=
  have := etale_toScheme_map_presentationSym P
  inferInstance

/-! ### The diagonal and the symmetry as morphisms of charts -/

/-- The diagonal of the relation as a morphism of étale charts. -/
def presentationRelationDiagHom (P : Presentation B S hS X.obj X.property) :
    presentationChart P ⟶ presentationRelationChart P :=
  ObjectProperty.homMk (CostructuredArrow.homMk (presentationDiag P) (by
    change yoneda.map (presentationDiag P) ≫ yoneda.map P.source ≫ P.toSpace = P.toSpace
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, presentationDiag_comp_source,
      CategoryTheory.Functor.map_id, Category.id_comp]))

/-- The symmetry of the relation as a morphism of étale charts. -/
def presentationRelationSymHom (P : Presentation B S hS X.obj X.property) :
    presentationRelationChart P ⟶ presentationRelationChart P :=
  ObjectProperty.homMk (CostructuredArrow.homMk (presentationSym P) (by
    change yoneda.map (presentationSym P) ≫ yoneda.map P.source ≫ P.toSpace =
      yoneda.map P.source ≫ P.toSpace
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, presentationSym_comp_source]
    exact P.isPullback.w))

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
  (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
  (P : Presentation B S hS X.obj X.property)

/-- The inverse image of `𝓘|_R` along the diagonal is `𝓘|_U`. -/
theorem comap_reesRelationIdeal_diag :
    (reesRelationIdeal N hN P).comap ((BigFppfOver.toScheme B S hS).map (presentationDiag P))
      = reesChartIdeal N hN P :=
  comap_idealSheafDataOfChart B S hS X N hN (presentationRelationDiagHom P)

/-- The inverse image of `𝓘|_R` along the symmetry is `𝓘|_R`. -/
theorem comap_reesRelationIdeal_sym :
    (reesRelationIdeal N hN P).comap ((BigFppfOver.toScheme B S hS).map (presentationSym P))
      = reesRelationIdeal N hN P :=
  comap_idealSheafDataOfChart B S hS X N hN (presentationRelationSymHom P)

/-! ### The induced morphisms of relative `Proj` -/

variable (hcU : B.Contains (reesChartSituation N hN P).relativeProj)
  (hcR : B.Contains (reesRelationSituation N hN P).relativeProj)

/-- The comparison morphism of relative `Proj` along a flat morphism of the site commutes with the
structure morphisms to `S`. -/
theorem reesSituationBaseChange_comp_str {V W : BigFppfOver B S hS}
    (IW : ((BigFppfOver.toScheme B S hS).obj W).IdealSheafData) (g : V ⟶ W)
    [AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map g)]
    {IV : ((BigFppfOver.toScheme B S hS).obj V).IdealSheafData}
    (h : IW.comap ((BigFppfOver.toScheme B S hS).map g) = IV) :
    DCAG.Blowup.reesSituationBaseChange ((BigFppfOver.toScheme B S hS).map g) IW h ≫
        ((DCAG.Blowup.reesSituation IW).relativeProjToBase ≫ B.inclusion.map W.hom) =
      (DCAG.Blowup.reesSituation IV).relativeProjToBase ≫ B.inclusion.map V.hom := by
  have hw : (BigFppfOver.toScheme B S hS).map g ≫ B.inclusion.map W.hom =
      B.inclusion.map V.hom := by
    have h2 := congrArg B.inclusion.map (Over.w g)
    rwa [CategoryTheory.Functor.map_comp] at h2
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ B.inclusion.map W.hom)
      (DCAG.Blowup.reesSituationBaseChange_comp_relativeProjToBase _ _ h)).trans <|
    (Category.assoc _ _ _).trans (congrArg _ hw)

/-- The morphism `P_U ⟶ P_R` over the diagonal `U ⟶ R`. -/
def reesProjDiag : reesProjChart N hN P hcU ⟶ reesProjRelation N hN P hcR :=
  BigFppfOver.homMk B S hS hcR
    ((reesRelationSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.R.hom)
    (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map (presentationDiag P)) (reesRelationIdeal N hN P)
      (comap_reesRelationIdeal_diag N hN P))
    (reesSituationBaseChange_comp_str (reesRelationIdeal N hN P) (presentationDiag P)
      (comap_reesRelationIdeal_diag N hN P))

/-- The morphism `P_R ⟶ P_R` over the symmetry `R ⟶ R`. -/
def reesProjSym : reesProjRelation N hN P hcR ⟶ reesProjRelation N hN P hcR :=
  BigFppfOver.homMk B S hS hcR
    ((reesRelationSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.R.hom)
    (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map (presentationSym P)) (reesRelationIdeal N hN P)
      (comap_reesRelationIdeal_sym N hN P))
    (reesSituationBaseChange_comp_str (reesRelationIdeal N hN P) (presentationSym P)
      (comap_reesRelationIdeal_sym N hN P))

/-! ### Reflexivity and symmetry of the two projections -/

/-- The morphism over the diagonal is a section of the target `P_R ⟶ P_U`. -/
theorem reesProjDiag_comp_reesProjTarget :
    reesProjDiag N hN P hcU hcR ≫ reesProjTarget N hN P hcU hcR =
      𝟙 (reesProjChart N hN P hcU) := by
  have := flat_toScheme_map_presentation_target P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  exact (DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
    (toScheme_map_presentationDiag_comp_target P) (reesChartIdeal N hN P)
    (comap_reesChartIdeal_target N hN P) (comap_reesRelationIdeal_diag N hN P)
    (Scheme.IdealSheafData.comap_id _)).trans
    (DCAG.Blowup.reesSituationBaseChange_id (reesChartIdeal N hN P) _)

/-- The morphism over the diagonal is a section of the source `P_R ⟶ P_U`. -/
theorem reesProjDiag_comp_reesProjSource :
    reesProjDiag N hN P hcU hcR ≫ reesProjSource N hN P hcU hcR =
      𝟙 (reesProjChart N hN P hcU) := by
  have := flat_toScheme_map_presentation_source P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  exact (DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
    (toScheme_map_presentationDiag_comp_source P) (reesChartIdeal N hN P)
    (comap_reesChartIdeal_source N hN P) (comap_reesRelationIdeal_diag N hN P)
    (Scheme.IdealSheafData.comap_id _)).trans
    (DCAG.Blowup.reesSituationBaseChange_id (reesChartIdeal N hN P) _)

/-- The morphism over the symmetry followed by the target is the source. -/
theorem reesProjSym_comp_reesProjTarget :
    reesProjSym N hN P hcR ≫ reesProjTarget N hN P hcU hcR =
      reesProjSource N hN P hcU hcR := by
  have := flat_toScheme_map_presentation_target P
  have := flat_toScheme_map_presentation_source P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp]
  exact DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
    (toScheme_map_presentationSym_comp_target P) (reesChartIdeal N hN P)
    (comap_reesChartIdeal_target N hN P) (comap_reesRelationIdeal_sym N hN P)
    (comap_reesChartIdeal_source N hN P)

/-- The morphism over the symmetry followed by the source is the target. -/
theorem reesProjSym_comp_reesProjSource :
    reesProjSym N hN P hcR ≫ reesProjSource N hN P hcU hcR =
      reesProjTarget N hN P hcU hcR := by
  have := flat_toScheme_map_presentation_target P
  have := flat_toScheme_map_presentation_source P
  refine (BigFppfOver.toScheme B S hS).map_injective ?_
  rw [CategoryTheory.Functor.map_comp]
  exact DCAG.Blowup.reesSituationBaseChange_comp_of_eq _ _
    (toScheme_map_presentationSym_comp_source P) (reesChartIdeal N hN P)
    (comap_reesChartIdeal_source N hN P) (comap_reesRelationIdeal_sym N hN P)
    (comap_reesChartIdeal_target N hN P)

/-- The relation `P_R ⇉ P_U` is reflexive. -/
theorem reflexivity_post_reesProj
    (e : EquivalenceRelation ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source)) :
    DCAG.Descent.reflHom e.toReflexiveRelation
        (isPullback_post_reesProjTarget N hN P hcU hcR) ≫
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) = 𝟙 _ := by
  have hρ₁ : (Over.post B.inclusion).map (reesProjDiag N hN P hcU hcR) ≫
      (Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, reesProjDiag_comp_reesProjTarget,
      CategoryTheory.Functor.map_id]
  have hρ₂ : (Over.post B.inclusion).map (reesProjDiag N hN P hcU hcR) ≫
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, reesProjDiag_comp_reesProjSource,
      CategoryTheory.Functor.map_id]
  rw [← DCAG.Descent.eq_reflHom e.toReflexiveRelation
    (isPullback_post_reesProjTarget N hN P hcU hcR)
    (isPullback_post_reesProjSource N hN P hcU hcR) hρ₁ hρ₂]
  exact hρ₂

/-- The relation `P_R ⇉ P_U` is symmetric. -/
theorem symmetry_post_reesProj
    (e : EquivalenceRelation ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source)) :
    DCAG.Descent.symHom e.toSymmetricRelation
        (isPullback_post_reesProjTarget N hN P hcU hcR)
        (isPullback_post_reesProjSource N hN P hcU hcR) ≫
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) =
    (Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR) := by
  have hσ₁ : (Over.post B.inclusion).map (reesProjSym N hN P hcR) ≫
      (Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR) =
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) := by
    rw [← CategoryTheory.Functor.map_comp, reesProjSym_comp_reesProjTarget]
  have hσ₂ : (Over.post B.inclusion).map (reesProjSym N hN P hcR) ≫
      (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) =
      (Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR) := by
    rw [← CategoryTheory.Functor.map_comp, reesProjSym_comp_reesProjSource]
  rw [← DCAG.Descent.eq_symHom e.toSymmetricRelation
    (isPullback_post_reesProjTarget N hN P hcU hcR)
    (isPullback_post_reesProjSource N hN P hcU hcR) hσ₁ hσ₂]
  exact hσ₂

end AlgebraicGeometry.Space

end
