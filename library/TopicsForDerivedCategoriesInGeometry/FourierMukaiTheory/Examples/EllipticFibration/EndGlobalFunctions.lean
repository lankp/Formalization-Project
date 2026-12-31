/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Quot.GlobalFunctionsChartPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GlobalFunctionsOfScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpGlobalFunctions
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Quot.CurvesH01
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Central
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.EndPullback
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.RepresentedGlobalSections

/-!
# Endomorphisms of the structure sheaf and global functions

Let `π : W ⟶ U₀` be a morphism of schemes in the big fppf site and `g : h_W ⟶ h_{U₀}` the
associated morphism of algebraic spaces.  If `Γ(U₀, 𝒪) ⟶ Γ(W, 𝒪)` is injective or surjective, then
so is the structure map `𝒪_{U₀} ⟶ g_*𝒪_W` on global sections.  If it is surjective, then every
endomorphism of `𝒪_W` comes from one of `𝒪_{U₀}`.

The structure map `g^♯ : 𝒪_{U₀} ⟶ g_*𝒪_W` of the small étale ringed topoi is read at the identity
chart `V₀` of `U₀`, a terminal object of the small étale site [Stacks, Tag 03G8].  There it is
the comparison `𝒪(V₀) ⟶ lim 𝒪_W` of AxiomMath's `structureMapApp`, which is pullback of functions
`Γ(U₀) ⟶ H⁰(h_W, 𝒪)` (AxiomMath's `globalFunctionsMap_eq_terminalChartPullback` and
`globalFunctionsYonedaRingEquiv_globalFunctionsMap_schemeSpaceMap`), hence `π^♯`.

## Main results

* `DCAG.Examples.unit_hom_ext_of_isTerminal`: morphisms out of the unit module are
  determined at a terminal object.
* `DCAG.Examples.injective_fSharp_app_schemeSpaceMap`,
  `DCAG.Examples.surjective_fSharp_app_schemeSpaceMap`: the structure map at the
  identity chart is injective or surjective when pullback of functions is.
* `DCAG.Examples.exists_comp_unitStructureMap_eq_of_surjective`: every endomorphism of
  `𝒪_W` comes from one of `𝒪_{U₀}` when pullback of functions is surjective.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03G8, 03DW.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.Cohomology.SiteModules (globalSmul)

namespace DCAG.Examples

universe u v w

/-- **Maps out of the unit module are determined at a terminal object**: two maps
`𝒪 ⟶ M` agree if they agree on `1` at a terminal object of the site. -/
theorem unit_hom_ext_of_isTerminal {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{u} R} {V : C} (hV : IsTerminal V)
    (α β : SheafOfModules.unit R ⟶ M)
    (h : (α.val.app (op V)).hom (1 : R.obj.obj (op V)) =
      (β.val.app (op V)).hom (1 : R.obj.obj (op V))) :
    α = β := by
  apply M.unitHomEquiv.injective
  refine Subtype.ext (funext fun X ↦ ?_)
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
  have key : ∀ γ : SheafOfModules.unit R ⟶ M, (γ.val.app X).hom (1 : R.obj.obj X) =
      M.val.presheaf.map (hV.from X.unop).op ((γ.val.app (op V)).hom (1 : R.obj.obj (op V))) :=
      fun γ ↦ by
    have hn := ConcreteCategory.congr_hom (γ.val.naturality (hV.from X.unop).op)
      (1 : R.obj.obj (op V))
    refine Eq.trans ?_ hn
    exact congrArg (γ.val.app X).hom (map_one (R.obj.map (hV.from X.unop).op).hom).symm
  rw [key α, key β, h]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The comparison of the structure map at an identity chart is onto when pullback of global
functions is**: for `f : X ⟶ Y` and a chart `V` of `Y` whose associated space is the identity,
`structureMapApp f V : 𝒪_Y(V) ⟶ lim 𝒪_X` is surjective if `terminalChartPullback f V` is. -/
theorem surjective_structureMapApp_of_surjective {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) (hV : IsIso ((comparisonFunctor B S hS Y).obj V).1.hom)
    (hs : Function.Surjective (terminalChartPullback B S hS f V hV)) :
    Function.Surjective (structureMapApp B S hS f V) := by
  intro y
  let e := Types.isLimitEquivSections (chartIsLimit B S hS f V)
  let σ := e y
  let c : globalFunctions B S hS X.1 :=
    ⟨fun U ↦ σ.val (terminalChartIndex B S hS f V hV U.unop), fun {U W} h ↦ by
      have hσ := σ.property (StructuredArrow.homMk h (Quiver.Hom.unop_inj
        ((isTerminalChartBaseChange B S hS f V hV).hom_ext _ _)) :
          terminalChartIndex B S hS f V hV U.unop ⟶ terminalChartIndex B S hS f V hV W.unop)
      exact hσ⟩
  obtain ⟨a, ha⟩ := hs c
  refine ⟨a, e.injective (Subtype.ext (funext fun j ↦ ?_))⟩
  have hj : σ.val j = σ.val (terminalChartIndex B S hS f V hV j.right.unop) := by
    have hσ := σ.property (StructuredArrow.homMk (𝟙 j.right) (Quiver.Hom.unop_inj
      ((isTerminalChartBaseChange B S hS f V hV).hom_ext _ _)) :
        j ⟶ terminalChartIndex B S hS f V hV j.right.unop)
    refine Eq.trans ?_ hσ
    exact (congrArg (fun φ ↦ φ (σ.val j))
      ((structureSetSheaf B S hS X).obj.map_id j.right)).symm
  refine (chartProjection_app_apply B S hS f V j _).symm.trans ?_
  refine (chartProjection_structureMapApp B S hS f V j a).trans ?_
  refine (chartPullback_terminalChartIndex B S hS f V hV j a).trans ?_
  exact (congrFun (congrArg Subtype.val ha) j.right).trans hj.symm

/-- **Pullback of functions from an identity chart of `h_{U₀}` to `h_W` is onto when `π^♯` is**:
for `π : W ⟶ U₀` in the site, `terminalChartPullback (schemeSpaceMap π)` at the identity chart of
`U₀` is `π^♯ : Γ(U₀) ⟶ Γ(W)` read through `Γ(h_W, 𝒪) = Γ(W, 𝒪_W)` (AxiomMath's
`globalFunctionsMap_eq_terminalChartPullback` and
`globalFunctionsYonedaRingEquiv_globalFunctionsMap_schemeSpaceMap`). -/
theorem surjective_terminalChartPullback_schemeSpaceMap {U₀ W : BigFppfOver B S hS} (π : W ⟶ U₀)
    (hπ : Function.Surjective ((BigFppfOver.toScheme B S hS).map π).appTop.hom)
    (hV : IsIso ((comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)).1.hom) :
    Function.Surjective (terminalChartPullback B S hS (schemeSpaceMap π)
      (idEtaleChart B S hS U₀) hV) := by
  intro c
  obtain ⟨r, hr⟩ := hπ (globalFunctionsYonedaRingEquiv B S hS W c)
  let s := (globalFunctionsYonedaRingEquiv B S hS U₀).symm r
  refine ⟨globalFunctionsYonedaRingEquiv B S hS U₀ s, ?_⟩
  refine (globalFunctionsMap_eq_terminalChartPullback B S hS U₀ (schemeSpaceMap π) hV
    s).symm.trans ?_
  apply (globalFunctionsYonedaRingEquiv B S hS W).injective
  refine (globalFunctionsYonedaRingEquiv_globalFunctionsMap_schemeSpaceMap π s).trans ?_
  refine Eq.trans ?_ hr
  exact congrArg _ (RingEquiv.apply_symm_apply _ r)

/-- **The structure map of the small étale ringed topoi is onto at a chart where `structureMapApp`
is**: `f^♯ : 𝒪_Y(V) ⟶ (f_*𝒪_X)(V)` is AxiomMath's `structureMapApp f V` followed by the
Kan-extension comparison, a bijection (as in AxiomMath's `bijective_structureMapApp`). -/
theorem surjective_fSharp_app {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) (hs : Function.Surjective (structureMapApp B S hS f V)) :
    Function.Surjective ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op V)).hom := by
  have key : ∀ a, ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op V)).hom a =
      ((smallEtaleDirectImageRanIso B S hS f).inv.app (structureSetSheaf B S hS X)).hom.app (op V)
        (structureMapApp B S hS f V a) := fun a ↦
    congrArg (fun φ ↦ φ.hom.app (op V) a) (forgetRing_map_fSharp B S hS f)
  set i := (smallEtaleDirectImageRanIso B S hS f).symm.app (structureSetSheaf B S hS X)
  have h2 : Function.Bijective (fun b ↦ i.hom.hom.app (op V) b) :=
    ConcreteCategory.bijective_of_isIso (i.hom.hom.app (op V))
  intro y
  obtain ⟨b, hb⟩ := h2.2 y
  obtain ⟨a, rfl⟩ := hs b
  exact ⟨a, (key a).trans hb⟩

/-- **The comparison of the structure map at an identity chart is injective when pullback of global
functions is**: for `f : X ⟶ Y` and a chart `V` of `Y` whose associated space is the identity,
`structureMapApp f V : 𝒪_Y(V) ⟶ lim 𝒪_X` is injective if `terminalChartPullback f V` is. -/
theorem injective_structureMapApp_of_injective {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) (hV : IsIso ((comparisonFunctor B S hS Y).obj V).1.hom)
    (hs : Function.Injective (terminalChartPullback B S hS f V hV)) :
    Function.Injective (structureMapApp B S hS f V) := by
  intro a b hab
  have key : ∀ (U : SmallEtale B S hS X.1) (c : ToType ((structureRingSheaf B S hS Y).obj.obj
      (op V))), (chartProjection B S hS f V (terminalChartIndex B S hS f V hV U)).app
        (structureSetSheaf B S hS X) (structureMapApp B S hS f V c) =
      (terminalChartPullback B S hS f V hV c).val (op U) := fun U c ↦
    chartProjection_structureMapApp B S hS f V (terminalChartIndex B S hS f V hV U) c
  refine hs (Subtype.ext (funext fun U ↦ ?_))
  refine (key U.unop a).symm.trans (Eq.trans ?_ (key U.unop b))
  rw [hab]

/-- **Pullback of functions from an identity chart of `h_{U₀}` to `h_W` is injective when `π^♯`
is**, for `π : W ⟶ U₀` in the site. -/
theorem injective_terminalChartPullback_schemeSpaceMap {U₀ W : BigFppfOver B S hS} (π : W ⟶ U₀)
    (hπ : Function.Injective ((BigFppfOver.toScheme B S hS).map π).appTop.hom)
    (hV : IsIso ((comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)).1.hom) :
    Function.Injective (terminalChartPullback B S hS (schemeSpaceMap π)
      (idEtaleChart B S hS U₀) hV) := by
  have key : ∀ r, globalFunctionsYonedaRingEquiv B S hS W (terminalChartPullback B S hS
      (schemeSpaceMap π) (idEtaleChart B S hS U₀) hV r) =
        ((BigFppfOver.toScheme B S hS).map π).appTop.hom r := fun r ↦ by
    let s := (globalFunctionsYonedaRingEquiv B S hS U₀).symm r
    have hs : globalFunctionsYonedaRingEquiv B S hS U₀ s = r := RingEquiv.apply_symm_apply _ r
    have h1 := globalFunctionsMap_eq_terminalChartPullback B S hS U₀ (schemeSpaceMap π) hV s
    have h2 := globalFunctionsYonedaRingEquiv_globalFunctionsMap_schemeSpaceMap π s
    exact (congrArg _ ((congrArg (terminalChartPullback B S hS (schemeSpaceMap π)
      (idEtaleChart B S hS U₀) hV) hs).symm.trans h1.symm)).trans (h2.trans (congrArg _ hs))
  intro a b hab
  exact hπ ((key a).symm.trans ((congrArg _ hab).trans (key b)))

/-- **The structure map of the small étale ringed topoi is injective at a chart where
`structureMapApp` is.** -/
theorem injective_fSharp_app {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) (hs : Function.Injective (structureMapApp B S hS f V)) :
    Function.Injective ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op V)).hom := by
  have key : ∀ a, ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app (op V)).hom a =
      ((smallEtaleDirectImageRanIso B S hS f).inv.app (structureSetSheaf B S hS X)).hom.app (op V)
        (structureMapApp B S hS f V a) := fun a ↦
    congrArg (fun φ ↦ φ.hom.app (op V) a) (forgetRing_map_fSharp B S hS f)
  let i := (smallEtaleDirectImageRanIso B S hS f).symm.app (structureSetSheaf B S hS X)
  have h2 : Function.Bijective (fun b ↦ i.hom.hom.app (op V) b) :=
    ConcreteCategory.bijective_of_isIso (i.hom.hom.app (op V))
  intro a b hab
  exact hs (h2.1 ((key a).symm.trans (hab.trans (key b))))

/-! ### Morphisms of schemes in the site -/

variable {B S hS}
variable {U₀ W : BigFppfOver B S hS} (π : W ⟶ U₀)

/-- The space over `h_{U₀}` associated with the identity chart of `U₀` is `h_{U₀}` itself. -/
theorem isIso_comparisonFunctor_obj_idEtaleChart (U₀ : BigFppfOver B S hS) :
    IsIso ((comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)).1.hom := by
  change IsIso (𝟙 ((schemeSpaceFunctor B S hS).obj U₀))
  infer_instance

/-- If `Γ(U₀, 𝒪) ⟶ Γ(W, 𝒪)` is surjective, then the structure map `𝒪_{U₀} ⟶ g_*𝒪_W` is surjective
at the identity chart of `U₀`. -/
theorem surjective_fSharp_app_schemeSpaceMap
    (hπ : Function.Surjective ((BigFppfOver.toScheme B S hS).map π).appTop.hom) :
    Function.Surjective ((smallEtaleRingedToposHom B S hS (schemeSpaceMap π)).fSharp.hom.app
      (op (idEtaleChart B S hS U₀))).hom :=
  surjective_fSharp_app B S hS (schemeSpaceMap π) _
    (surjective_structureMapApp_of_surjective B S hS (schemeSpaceMap π) _
      (isIso_comparisonFunctor_obj_idEtaleChart U₀)
      (surjective_terminalChartPullback_schemeSpaceMap B S hS π hπ _))

/-- If `Γ(U₀, 𝒪) ⟶ Γ(W, 𝒪)` is injective, then the structure map `𝒪_{U₀} ⟶ g_*𝒪_W` is injective at
the identity chart of `U₀`. -/
theorem injective_fSharp_app_schemeSpaceMap
    (hπ : Function.Injective ((BigFppfOver.toScheme B S hS).map π).appTop.hom) :
    Function.Injective ((smallEtaleRingedToposHom B S hS (schemeSpaceMap π)).fSharp.hom.app
      (op (idEtaleChart B S hS U₀))).hom :=
  injective_fSharp_app B S hS (schemeSpaceMap π) _
    (injective_structureMapApp_of_injective B S hS (schemeSpaceMap π) _
      (isIso_comparisonFunctor_obj_idEtaleChart U₀)
      (injective_terminalChartPullback_schemeSpaceMap B S hS π hπ _))

/-- **The structure map generates the global functions when pullback of functions is surjective**:
let `g = schemeSpaceMap π` and `g^♯ : 𝒪_{U₀} ⟶ g_*𝒪_W` its structure map (AxiomMath's
`RingedToposHom.unitStructureMap`).  If `Γ(U₀, 𝒪) ⟶ Γ(W, 𝒪)` is surjective, then every endomorphism
`m` of the unit module `𝒪_W` satisfies `s₀ ≫ g^♯ = g^♯ ≫ g_*(m)` for an endomorphism `s₀` of
`𝒪_{U₀}`. -/
theorem exists_comp_unitStructureMap_eq_of_surjective
    (hπ : Function.Surjective ((BigFppfOver.toScheme B S hS).map π).appTop.hom)
    (m : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (schemeSpace W)) ⟶
      SheafOfModules.unit _) :
    ∃ s₀ : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (schemeSpace U₀)) ⟶
        SheafOfModules.unit _,
      s₀ ≫ RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS (schemeSpaceMap π)) =
        RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS (schemeSpaceMap π)) ≫
          (smallEtaleRingedToposHom B S hS (schemeSpaceMap π)).pushforwardModules.map m := by
  let φ := smallEtaleRingedToposHom B S hS (schemeSpaceMap π)
  let V₀ := idEtaleChart B S hS U₀
  have hT : IsTerminal V₀ := isTerminalIdEtaleChart B S hS U₀
  obtain ⟨c₀, hc₀⟩ := surjective_fSharp_app_schemeSpaceMap π hπ
    (((RingedToposHom.unitStructureMap φ ≫ φ.pushforwardModules.map m).val.app (op V₀)).hom
      (1 : (ringedToposStructureRingSheaf B S hS (schemeSpace U₀)).obj.obj (op V₀)))
  obtain ⟨a, ha⟩ := (bijective_globalSectionEval_of_isTerminal
    (ringedToposStructureRingSheaf B S hS (schemeSpace U₀)) hT).2 c₀
  refine ⟨globalSmul _ a (SheafOfModules.unit _), ?_⟩
  refine unit_hom_ext_of_isTerminal hT _ _ ?_
  have h1 : ((globalSmul _ a (SheafOfModules.unit _)).val.app (op V₀)).hom
      (1 : (ringedToposStructureRingSheaf B S hS (schemeSpace U₀)).obj.obj (op V₀)) = c₀ :=
    (mul_one (M := (ringedToposStructureRingSheaf B S hS (schemeSpace U₀)).obj.obj (op V₀))
      _).trans ha
  change ((RingedToposHom.unitStructureMap φ).val.app (op V₀)).hom
    (((globalSmul _ a (SheafOfModules.unit _)).val.app (op V₀)).hom
      (1 : (ringedToposStructureRingSheaf B S hS (schemeSpace U₀)).obj.obj (op V₀))) = _
  rw [h1]
  exact (RingedToposHom.unitStructureMap_val_app φ (op V₀) c₀).trans hc₀

end DCAG.Examples
