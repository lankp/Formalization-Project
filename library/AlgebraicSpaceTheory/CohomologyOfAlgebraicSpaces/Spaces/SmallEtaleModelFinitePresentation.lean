/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModelFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel

/-!
# Finite presentation on a small model of the étale site

The small étale site of an algebraic space `F` is equivalent to a site in the universe of the
schemes, and the `𝒪_F`-modules to the modules on that model.  The equivalence preserves finite
presentation.

## Main results

* `ModelFinitePresentation.isFinitePresentation_pushforward`: reindexing along an equivalence of
  sites preserves finite presentation.
* `isFinitePresentation_modulesEquivModelModules`: the case of the small étale site.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03CH, 07U7
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules.ModelFinitePresentation

universe w u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

/-- An equivalence of sites induces an equivalence between the slices at an object. -/
instance isDenseSubsite_overPost (e : C' ≌ C) [e.functor.IsDenseSubsite J' J] (V : C') :
    (Over.post (X := V) e.functor).IsDenseSubsite (J'.over V) (J.over (e.functor.obj V)) where
  functorPushforward_mem_iff := by
    intro X T
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact e.functor.functorPushforward_mem_iff J' J

variable {R : Sheaf J RingCat.{w}}
  [hsheafify : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
  [hlocBij : ∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [hsheafify' : ∀ X : C', HasSheafify (J'.over X) AddCommGrpCat.{w}]
  [hlocBij' : ∀ X : C', (J'.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Reindexing along an equivalence of sites preserves finite presentation.  The two categories may
lie in different universes. -/
theorem isFinitePresentation_pushforward (e : C' ≌ C) [hdense : e.functor.IsDenseSubsite J' J]
    [hpull : HasPullbacks C] [hpull' : HasPullbacks C'] {S : Sheaf J' RingCat.{w}}
    (φ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J' J).obj R) [IsIso φ]
    (η : (SheafOfModules.pushforward φ).obj (SheafOfModules.unit R) ≅ SheafOfModules.unit S)
    (M : SheafOfModules.{w} R) [M.IsFinitePresentation] :
    ((SheafOfModules.pushforward φ).obj M).IsFinitePresentation := by
  have h : ∀ (X : C') (Y : C) (f : e.functor.obj X ⟶ Y),
      PreservesColimitsOfSize.{w, w} <|
      SheafOfModules.pushforward.{w} (R := (R.over Y))
        (F := Over.post (X := X) e.functor ⋙ Over.map f)
        (((Over.forget X).sheafPushforwardContinuous RingCat.{w} (J'.over X) J').map φ) := by
    intro X Y f
    have _ : (Over.post (X := X) e.functor ⋙ Over.map f).IsContinuous (J'.over X) (J.over Y) :=
      Functor.isContinuous_comp _ _ _ (J.over _) _
    have _ : (Over.post (X := X) e.functor ⋙ Over.map f).IsCocontinuous (J'.over X) (J.over Y) :=
      isCocontinuous_comp _ _ _ (J.over _)
    let a : S.over X ⟶ ((Over.post (X := X) e.functor ⋙ Over.map f).sheafPushforwardContinuous
        RingCat.{w} (J'.over X) (J.over Y)).obj (R.over Y) :=
      ((Over.forget X).sheafPushforwardContinuous RingCat.{w} (J'.over X) J').map φ
    have _ : IsIso a := inferInstanceAs
      (IsIso (((Over.forget X).sheafPushforwardContinuous RingCat.{w} (J'.over X) J').map φ))
    have _ : (SheafOfModules.pushforward.{w} a).IsLeftAdjoint :=
      SheafOfModules.isLeftAdjoint_pushforward_of_isIso a
    infer_instance
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  have _ := hσ
  have _ : (σ.pushforward e.functor φ η h).IsFinitePresentation := by
    refine ⟨fun i ↦ ⟨⟨?_⟩, ⟨?_⟩⟩⟩
    · exact SheafOfModules.GeneratingSections.IsFiniteType.finite
        (σ := (σ.presentation i.2.1).generators)
    · exact SheafOfModules.GeneratingSections.IsFiniteType.finite
        (σ := (σ.presentation i.2.1).relations)
  exact ⟨(σ.pushforward e.functor φ η h).shrink, inferInstance⟩

end DCAG.SheafOfModules.ModelFinitePresentation

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The model of the small étale site has fibre products. -/
instance smallEtaleModel_hasPullbacks : HasPullbacks (SmallEtaleModel B S hS F) :=
  Adjunction.hasLimitsOfShape_of_equivalence (smallEtaleModelEquivalence B S hS F).functor

/-- The equivalence of the model with the small étale site is an equivalence of sites. -/
instance smallEtaleModelEquivalence_functor_isDenseSubsite :
    (smallEtaleModelEquivalence B S hS F).functor.IsDenseSubsite
      (smallEtaleModelTopology B S hS F) (SmallEtale.topology B S hS F) :=
  inferInstanceAs ((equivSmallModel.{u} (SmallEtale B S hS F)).inverse.IsDenseSubsite
    ((equivSmallModel.{u} (SmallEtale B S hS F)).inverse.inducedTopology
      (SmallEtale.topology B S hS F)) (SmallEtale.topology B S hS F))

/-- An `𝒪_F`-module of finite presentation is of finite presentation on the model of the small étale
site. -/
theorem isFinitePresentation_modulesEquivModelModules (hF : IsAlgebraicSpace B S hS F)
    (G : Modules.{u, u} B S hS F hF) [G.IsFinitePresentation] :
    ((modulesEquivModelModules B S hS F hF).functor.obj G).IsFinitePresentation :=
  DCAG.SheafOfModules.ModelFinitePresentation.isFinitePresentation_pushforward
    (hsheafify := smallEtaleRingedSite_hasSheafify_over B S hS F hF)
    (hlocBij := smallEtaleRingedSite_wEqualsLocallyBijective_over B S hS F hF)
    (hdense := smallEtaleModelEquivalence_functor_isDenseSubsite B S hS F)
    (hpull := SmallEtale.instHasPullbacks B S hS F)
    (J' := smallEtaleModelTopology B S hS F) (smallEtaleModelEquivalence B S hS F)
    (𝟙 _) (Iso.refl _) G

end AlgebraicGeometry.Space

end
