/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupAffineChartRees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFinality
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category

/-!
# The blowup of an algebraic space over an étale chart

The blowup of an algebraic space `X` in a closed subspace `Z`, pulled back to an étale chart `V`
which is a scheme, is the relative `Proj` of the Rees algebra of the ideal sheaf of `Z` on `V`.

## Main definitions

* `AlgebraicGeometry.Space.selfPresentation` is the étale presentation of a scheme by itself.

## Main results

* `AlgebraicGeometry.Space.exists_iso_relativeProj_of_projSource_eq`: a relative `Proj` glued along
  the identity relation is its chart.
* `AlgebraicGeometry.Space.exists_iso_schemeSpace_reesProjChart_of_isEtale`: the blowup over an
  étale chart.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 085S](https://stacks.math.columbia.edu/tag/085S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### The diagonal is an equivalence relation -/

/-- The diagonal as an equivalence relation on an object `U`, with both projections the identity. -/
def equivalenceRelationId {C : Type*} [Category C] (U : C) :
    CategoryTheory.EquivalenceRelation (𝟙 U) (𝟙 U) where
  right_cancellation _ _ _ _ := by simp
  r := 𝟙 U
  s := 𝟙 U
  c := (IsPullback.of_id_fst (f := 𝟙 U)).cone
  isLimit := (IsPullback.of_id_fst (f := 𝟙 U)).isLimit
  t := 𝟙 U
  transitivity₁ := by simp [IsPullback.cone]
  transitivity₂ := by simp [IsPullback.cone]

/-- The diagonal is an equivalence relation. -/
instance instIsEquivalenceRelationId {C : Type*} [Category C] (U : C) :
    CategoryTheory.IsEquivalenceRelation (𝟙 U) (𝟙 U) :=
  (equivalenceRelationId U).isEquivalenceRelation

/-! ### The presentation of a scheme by itself -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The diagonal of a scheme of the site is an étale equivalence relation. -/
theorem isEtaleEquivalenceRelation_id (V : BigFppfOver B S hS) :
    DCAG.Groupoids.IsEtaleEquivalenceRelation
      (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))) := by
  have hs : DCAG.Groupoids.PreRelation.source
      (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))) =
      𝟙 ((Over.post B.inclusion).obj V) :=
    (prod.lift_snd _ _).trans (CategoryTheory.Functor.map_id _ _)
  have ht : DCAG.Groupoids.PreRelation.target
      (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))) =
      𝟙 ((Over.post B.inclusion).obj V) :=
    (prod.lift_fst _ _).trans (CategoryTheory.Functor.map_id _ _)
  have _ : CategoryTheory.IsEquivalenceRelation
      (DCAG.Groupoids.PreRelation.target
        (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))))
      (DCAG.Groupoids.PreRelation.source
        (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V)))) := by
    rw [hs, ht]; infer_instance
  have _ : Etale (DCAG.Groupoids.PreRelation.source
      (prod.lift ((Over.post B.inclusion).map (𝟙 V))
        ((Over.post B.inclusion).map (𝟙 V)))).left := by
    rw [hs]; exact inferInstanceAs (Etale (𝟙 _))
  have _ : Etale (DCAG.Groupoids.PreRelation.target
      (prod.lift ((Over.post B.inclusion).map (𝟙 V))
        ((Over.post B.inclusion).map (𝟙 V)))).left := by
    rw [ht]; exact inferInstanceAs (Etale (𝟙 _))
  exact ⟨⟩

/-- The identity of a scheme of the site has every multiplicative property of morphisms. -/
private theorem presheaf_inverseImage_id (Q : MorphismProperty Scheme.{u}) [Q.IsMultiplicative]
    [Q.RespectsIso] (V : BigFppfOver B S hS) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (𝟙 (yoneda.obj V)) :=
  have : Q.ContainsIdentities := MorphismProperty.IsMultiplicative.toContainsIdentities
  have : (Q.inverseImage (BigFppfOver.toScheme B S hS)).ContainsIdentities :=
    MorphismProperty.ContainsIdentities.inverseImage _
  have : (Q.inverseImage (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  MorphismProperty.presheaf_of_isIso _ (𝟙 (yoneda.obj V))

/-- The étale presentation of a scheme of the site by itself. It is reducible so that its schemes
and morphisms are seen as `V` and the identity. -/
abbrev selfPresentation (V : BigFppfOver B S hS) :
    Presentation B S hS (schemeSpace V).obj (schemeSpace V).property where
  U := V
  R := V
  target := 𝟙 V
  source := 𝟙 V
  isEtaleEquivalenceRelation := isEtaleEquivalenceRelation_id B S hS V
  toSpace := 𝟙 (yoneda.obj V)
  surjective := by exact presheaf_inverseImage_id B S hS @Surjective V
  etale := by exact presheaf_inverseImage_id B S hS @Etale V
  isPullback := by
    rw [CategoryTheory.Functor.map_id]
    exact IsPullback.of_id_fst (f := 𝟙 (yoneda.obj V))

/-! ### Relative `Proj` glued along the diagonal -/

open DCAG.Groupoids in
/-- If the two projections of the relation of a relative `Proj` descent datum coincide, the glued
relative `Proj` is its chart. -/
theorem exists_iso_relativeProj_of_projSource_eq
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    (d : ProjDescentData B S hS X hX) (h : d.projSource = d.projTarget) :
    ∃ e : yoneda.obj d.projChart ≅ d.relativeProj, e.hom = d.chart := by
  obtain ⟨e, he⟩ := exists_iso_quotientSheaf_of_descent (BigFppfOver.topology B S hS)
    (Over.post B.inclusion) d.projSource d.projTarget (prod.lift_snd _ _) (prod.lift_fst _ _)
    (isAlgebraicSpace_yoneda B S hS d.projChart).isSheaf (𝟙 (yoneda.obj d.projChart))
    (by rw [h]) (fun _ k _ ↦
      ⟨k, Category.id_comp k, fun m hm ↦ (Category.id_comp m).symm.trans hm⟩)
  exact ⟨e, ((Category.id_comp _).symm.trans he).trans d.chart_eq.symm⟩

/-- For the presentation of a scheme by itself the two projections `P_R ⇉ P_U` coincide. -/
theorem reesProjSource_eq_reesProjTarget_self (V : BigFppfOver B S hS)
    (N : (SheafOfModules.unit (structureRingSheaf B S hS (schemeSpace V))).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (hcU : B.Contains (reesChartSituation N hN (selfPresentation B S hS V)).relativeProj)
    (hcR : B.Contains (reesRelationSituation N hN (selfPresentation B S hS V)).relativeProj) :
    reesProjSource N hN (selfPresentation B S hS V) hcU hcR =
      reesProjTarget N hN (selfPresentation B S hS V) hcU hcR :=
  rfl

/-! ### The blowup over an étale chart -/

section AffineChart

variable {B S hS}

/-- The blowup of a scheme `V` of the site in a closed subspace `Z`, for the presentation of `V` by
itself, is the relative `Proj` of the Rees algebra of the ideal sheaf of `Z`. -/
private theorem exists_iso_blowUpAlong'_selfPresentation (V : BigFppfOver B S hS)
    (Z : ClosedSubspaces B S hS (schemeSpace V).obj)
    (hcU : B.Contains (reesChartSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
        (selfPresentation B S hS V)).relativeProj)
    (hcR : B.Contains (reesRelationSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
        (selfPresentation B S hS V)).relativeProj)
    (hcRR : B.Contains (reesDoubleSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
        (selfPresentation B S hS V)).relativeProj) :
    ∃ E : schemeSpace (reesProjChart (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) (selfPresentation B S hS V) hcU) ≅
        blowUpAlong' Z (selfPresentation B S hS V) hcU hcR hcRR,
      E.hom ≫ blowUpAlongHom' Z (selfPresentation B S hS V) hcU hcR hcRR =
        schemeSpaceMap (reesProjChartHom (centreIdeal Z)
          (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
            (selfPresentation B S hS V) hcU) := by
  obtain ⟨e, he⟩ := exists_iso_relativeProj_of_projSource_eq B S hS
    (blowUpGlueingData Z (selfPresentation B S hS V) hcU hcR hcRR).toProjDescentData
    (reesProjSource_eq_reesProjTarget_self B S hS V (centreIdeal Z) _ hcU hcR)
  let E : schemeSpace (reesProjChart (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) (selfPresentation B S hS V) hcU) ≅
      blowUpAlong' Z (selfPresentation B S hS V) hcU hcR hcRR :=
    { hom := ObjectProperty.homMk e.hom
      inv := ObjectProperty.homMk e.inv
      hom_inv_id := ObjectProperty.hom_ext _ e.hom_inv_id
      inv_hom_id := ObjectProperty.hom_ext _ e.inv_hom_id }
  refine ⟨E, ObjectProperty.hom_ext _ ?_⟩
  exact (congrArg (· ≫ _) he).trans <|
    (blowUpGlueingData Z (selfPresentation B S hS V) hcU hcR hcRR).chart_comp_toBase.trans
      (Category.comp_id _)

/-- Let `b : X' ⟶ X` be a blowup of `X` in `Z` and `a : V ⟶ X` étale with `V` a scheme. Then
`X' ×_X V` is the relative `Proj` of the Rees algebra of the ideal sheaf of `a⁻¹(Z)`, over `V`. -/
@[stacks 085R "the isomorphism with the Proj of the Rees algebra"]
theorem exists_iso_schemeSpace_reesProjChart_of_isEtale
    {X X' W : AlgebraicSpaces B S hS} {Z : ClosedSubspaces B S hS X.obj}
    {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    (V : BigFppfOver B S hS) {a : schemeSpace V ⟶ X} (ha : IsEtale B S hS a.hom)
    (hcU : B.Contains (reesChartSituation (centreIdeal (preimageClosedSubspace a Z))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
        (selfPresentation B S hS V)).relativeProj)
    (hcR : B.Contains (reesRelationSituation (centreIdeal (preimageClosedSubspace a Z))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
        (selfPresentation B S hS V)).relativeProj)
    (hcRR : B.Contains (reesDoubleSituation (centreIdeal (preimageClosedSubspace a Z))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
        (selfPresentation B S hS V)).relativeProj)
    {q : W ⟶ schemeSpace V} {r : W ⟶ X'} (sq : IsPullback q r a b) :
    ∃ e : W ≅ schemeSpace (reesProjChart (centreIdeal (preimageClosedSubspace a Z))
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _) (selfPresentation B S hS V) hcU),
      e.hom ≫ schemeSpaceMap (reesProjChartHom (centreIdeal (preimageClosedSubspace a Z))
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
          (selfPresentation B S hS V) hcU) = q := by
  obtain ⟨e, he⟩ := (isBlowupAlong_preimage_of_isPullback_of_isFlat
    (isFlat_of_isEtale B S hS ha) hb sq).exists_iso
    (isBlowupAlong_blowUpAlongHom' _ (selfPresentation B S hS V) hcU hcR hcRR)
  obtain ⟨E, hE⟩ := exists_iso_blowUpAlong'_selfPresentation V (preimageClosedSubspace a Z) hcU hcR
    hcRR
  refine ⟨e ≪≫ E.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, E.inv_comp_eq.2 hE.symm, he]

/-! ### The structure morphism over a chart -/

/-- The structure morphism of `P_U` is, on schemes, that of the relative `Proj` of the Rees
algebra. -/
theorem toScheme_map_reesProjChartHom {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property)
    (hcU : B.Contains (reesChartSituation N hN P).relativeProj) :
    (BigFppfOver.toScheme B S hS).map (reesProjChartHom N hN P hcU) =
      (DCAG.Blowup.reesSituation (reesChartIdeal N hN P)).relativeProjToBase :=
  rfl

end AffineChart

end AlgebraicGeometry.Space

end
