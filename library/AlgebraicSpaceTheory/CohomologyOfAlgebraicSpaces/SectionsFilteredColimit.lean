/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSheaves
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite

/-!
# Sections of a filtered colimit of modules over an affine chart

Let `X` be an algebraic space and `U` an affine scheme étale over `X`.  A section over `U` of a
filtered colimit of `𝒪_X`-modules is the image of a section over `U` of one of the modules.  The
section is a morphism from the structure module of `U` to the restriction of the colimit, and the
structure module of `U` is of finite presentation, so that AxiomMath's form of Stacks 07U7 applies.

## Main definitions

* `AlgebraicGeometry.Space.chartPostcompHom`: a scheme étale over the chart `U`, regarded as a chart
  of `X`, maps to `U`.

## Main results

* `AlgebraicGeometry.Space.exists_unit_hom_val_app_one`: a section over `U` of a module on `X` is a
  morphism from the structure module of `U` to the restriction of the module.
* `AlgebraicGeometry.Space.exists_val_app_eq_of_isColimit`: a section over an affine chart of a
  filtered colimit comes from one of the modules.
* `AlgebraicGeometry.Space.exists_subset_range_val_app_of_isColimit`: the same for finitely many
  sections.

## References

* [Stacks, Tag 07U7]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Charts of a chart -/

/-- A scheme `V` étale over the chart `U` of `X`, regarded as a chart of `X`, maps to `U`. -/
def chartPostcompHom (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS (chartSpace B S hS X U).1) :
    (smallEtalePostcomp B S hS (chartToSpace B S hS X U) (isEtale_chartToSpace B S hS X U)).obj V ⟶
      U :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (show V.1.left ⟶ U.1.left from yoneda.preimage V.1.hom)
    (congrArg (· ≫ U.1.hom) (yoneda.map_preimage V.1.hom)))

/-- The morphisms `V ⟶ U` are compatible with the morphisms of charts of `U`. -/
theorem chartPostcompHom_naturality (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    {V W : SmallEtale B S hS (chartSpace B S hS X U).1} (g : W ⟶ V) :
    chartPostcompHom X U W = (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)).map g ≫ chartPostcompHom X U V := by
  refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
  have h : (yoneda.preimage W.1.hom : W.1.left ⟶ U.1.left) =
      g.hom.left ≫ (yoneda.preimage V.1.hom : V.1.left ⟶ U.1.left) := by
    refine yoneda.map_injective ((yoneda.map_preimage _).trans ?_)
    refine (CostructuredArrow.w g.hom).symm.trans ?_
    refine Eq.trans ?_ (yoneda.map_comp _ _).symm
    exact congrArg (yoneda.map g.hom.left ≫ ·) (yoneda.map_preimage _).symm
  exact h

/-! ### Sections as morphisms from the structure module -/

/-- A section `σ` over the chart `U` of a module on `X` is a morphism from the structure module of
`U` to the restriction of the module, with value the restriction of `σ` at `1`. -/
theorem exists_unit_hom_val_app_one (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    (M : Modules.{u, u} B S hS X.1 X.2) (σ : M.val.obj (op U)) :
    ∃ f : SheafOfModules.unit (structureRingSheaf B S hS (chartSpace B S hS X U)) ⟶
      (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).obj M,
      ∀ V, f.val.app (op V) (1 : (structureRingSheaf B S hS (chartSpace B S hS X U)).obj.obj (op V))
        = M.val.map (chartPostcompHom X U V).op σ := by
  let N := (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
    (isEtale_chartToSpace B S hS X U)).obj M
  let s : N.sections := PresheafOfModules.sectionsMk
    (fun V ↦ M.val.map (chartPostcompHom X U V.unop).op σ) (fun V W g ↦
      (ConcreteCategory.congr_hom (M.val.presheaf.map_comp (chartPostcompHom X U V.unop).op _)
        σ).symm.trans (congrArg (fun k ↦ M.val.presheaf.map k.op σ)
          (chartPostcompHom_naturality X U g.unop).symm))
  exact ⟨N.unitHomEquiv.symm s, fun V ↦ congrArg (fun t : N.sections ↦ t.val (op V))
    (N.unitHomEquiv.apply_symm_apply s)⟩

/-- The chart `U` itself, as a chart of `U`, maps to `U` with a section. -/
theorem exists_section_chartPostcompHom (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1) :
    ∃ (V : SmallEtale B S hS (chartSpace B S hS X U).1) (e : U ⟶ (smallEtalePostcomp B S hS
      (chartToSpace B S hS X U) (isEtale_chartToSpace B S hS X U)).obj V),
      e ≫ chartPostcompHom X U V = 𝟙 U := by
  let V : SmallEtale B S hS (chartSpace B S hS X U).1 := idEtaleChart B S hS U.1.left
  have hV : (yoneda.preimage V.1.hom : V.1.left ⟶ U.1.left) = 𝟙 _ :=
    yoneda.map_injective ((yoneda.map_preimage _).trans (yoneda.map_id _).symm)
  refine ⟨V, ObjectProperty.homMk (CostructuredArrow.homMk (𝟙 U.1.left) ?_), ?_⟩
  · refine (congrArg (· ≫ _) (yoneda.map_id _)).trans ?_
    exact (Category.id_comp _).trans (Category.id_comp _)
  · refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
    exact (Category.id_comp _).trans hV

/-! ### Sections of a filtered colimit -/

/-- A morphism from the structure module of an affine chart `U` to the restriction of a filtered
colimit of modules factors through the restriction of one of them (Stacks 07U7). -/
theorem exists_unit_hom_comp_eq_of_isColimit
    (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1) (hU : IsAffine (chartScheme U))
    {I : Type u} [SmallCategory I] [IsFiltered I] {D : I ⥤ Modules.{u, u} B S hS X.1 X.2}
    {c : Cocone D} (hc : IsColimit c)
    (f : SheafOfModules.unit (structureRingSheaf B S hS (chartSpace B S hS X U)) ⟶
      (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).obj c.pt) :
    ∃ (i : I) (g : SheafOfModules.unit (structureRingSheaf B S hS (chartSpace B S hS X U)) ⟶
      (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).obj (D.obj i)),
      g ≫ (etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).map (c.ι.app i) = f := by
  let h := chartToSpace B S hS X U
  have hh : IsEtale B S hS h.hom := isEtale_chartToSpace B S hS X U
  let R := etaleModulePullback.{u, u} B S hS h hh
  have : PreservesColimit D R := (etaleModulePullbackAdjunction B S hS h
    hh).leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  have hqc : IsQuasiCompactSpace B S hS (chartSpace B S hS X U).1 :=
    isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hU
  have hqs : IsAbsolutelyQuasiSeparated B S hS (chartSpace B S hS X U).1 :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS _).2
      (have : IsAffine (chartScheme U) := hU
      (inferInstance : QuasiSeparatedSpace (chartScheme U)))
  let O : Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2 :=
    SheafOfModules.unit _
  have hO : O.IsFinitePresentation := DCAG.SheafOfModules.Site.unit_isFinitePresentation
  have := preservesColimitsOfShape_coyoneda_of_isFinitePresentation B S hS _
    (chartSpace B S hS X U).2 hqc hqs O I
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op O)) (isColimitOfPreserves R hc)) f

/-- If the restriction of `σ` along `p : U' ⟶ U` is in the image of `φ`, and `p` has a section, then
`σ` is in the image of `φ`. -/
theorem val_app_map_eq_of_comp_eq {X : AlgebraicSpaces B S hS} {U : SmallEtale B S hS X.1}
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) (σ : N.val.obj (op U))
    {U' : SmallEtale B S hS X.1} (p : U' ⟶ U) (e : U ⟶ U') (he : e ≫ p = 𝟙 U)
    (t : M.val.obj (op U')) (ht : φ.val.app (op U') t = N.val.map p.op σ) :
    φ.val.app (op U) (M.val.map e.op t) = σ := by
  refine (PresheafOfModules.naturality_apply φ.val e.op t).trans ?_
  refine (congrArg (fun x ↦ N.val.map e.op x) ht).trans ?_
  refine (ConcreteCategory.congr_hom (N.val.presheaf.map_comp p.op e.op) σ).symm.trans ?_
  refine (congrArg (fun k ↦ N.val.presheaf.map k.op σ) he).trans ?_
  exact ConcreteCategory.congr_hom (N.val.presheaf.map_id (op U)) σ

/-- **A section over an affine chart of a filtered colimit of modules comes from one of the
modules.** -/
theorem exists_val_app_eq_of_isColimit
    (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1) (hU : IsAffine (chartScheme U))
    {I : Type u} [SmallCategory I] [IsFiltered I] {D : I ⥤ Modules.{u, u} B S hS X.1 X.2}
    {c : Cocone D} (hc : IsColimit c) (σ : c.pt.val.obj (op U)) :
    ∃ (i : I) (τ : (D.obj i).val.obj (op U)), (c.ι.app i).val.app (op U) τ = σ := by
  obtain ⟨f, hf⟩ := exists_unit_hom_val_app_one X U c.pt σ
  obtain ⟨i, g, hg⟩ := exists_unit_hom_comp_eq_of_isColimit X U hU hc f
  obtain ⟨V, e, he⟩ := exists_section_chartPostcompHom X U
  exact ⟨i, _, val_app_map_eq_of_comp_eq (c.ι.app i) σ (chartPostcompHom X U V) e he
    (g.val.app (op V) (1 : (structureRingSheaf B S hS (chartSpace B S hS X U)).obj.obj (op V)))
    ((congrArg (fun k ↦ k.val.app (op V) (1 : (structureRingSheaf B S hS
      (chartSpace B S hS X U)).obj.obj (op V))) hg).trans (hf V))⟩

/-- Finitely many sections over an affine chart of a filtered colimit of modules come from one of
the modules. -/
theorem exists_subset_range_val_app_of_isColimit
    (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1) (hU : IsAffine (chartScheme U))
    {I : Type u} [SmallCategory I] [IsFiltered I] {D : I ⥤ Modules.{u, u} B S hS X.1 X.2}
    {c : Cocone D} (hc : IsColimit c) {s : Set (c.pt.val.obj (op U))} (hs : s.Finite) :
    ∃ i : I, s ⊆ Set.range ((c.ι.app i).val.app (op U)) := by
  classical
  choose i τ hτ using exists_val_app_eq_of_isColimit X U hU hc
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (hs.toFinset.image i)
  refine ⟨j, fun σ hσ ↦ ?_⟩
  obtain ⟨k⟩ := hj (Finset.mem_image_of_mem i (hs.mem_toFinset.2 hσ))
  refine ⟨(D.map k).val.app (op U) (τ σ), ?_⟩
  exact (congrArg (fun φ ↦ φ.val.app (op U) (τ σ)) (c.w k)).trans (hτ σ)

end AlgebraicGeometry.Space
