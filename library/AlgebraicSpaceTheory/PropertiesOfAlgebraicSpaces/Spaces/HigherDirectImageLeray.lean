/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageLeray.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardGlobalSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectivePushforwardAcyclicity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsInitialForget
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# Cohomology along a composite whose first factor has no higher direct images

Let `a : X₁ ⟶ X₂` and `b : X₂ ⟶ Y` be morphisms of algebraic spaces and `W` a terminal étale chart
of `Y`. If the higher direct images of an `𝒪_{X₁}`-module `N` along `a` vanish, then
`R^p Γ(W, (a ≫ b)_* −)(N) = R^p Γ(W, b_* −)(a_* N)` for all `p`. This is the degenerate case of the
Leray spectral sequence.

## Main definitions

* `AlgebraicGeometry.Space.pushforwardEvaluationRightDerivedCompIso`: the isomorphism above.
* `AlgebraicGeometry.Space.evaluationRightDerivedIso`: `R^n Γ(W, f_* −)(F) = Γ(W, R^n f_* F)` if the
  higher direct images of `F` are acyclic for `Γ(W, −)`.

## Main results

* `AlgebraicGeometry.Space.acyclic_pushforwardGlobalSections_modulePushforward_of_injective`: the
  direct image along `a` of an injective module is acyclic for `Γ(Y, b_* −)`.
*
  `Space.isZero_rightDerived_pushforwardEvaluation_of_isZero_rightDerived_evaluation`:
  the vanishing of cohomology over a terminal chart passes to the direct image.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 0731](https://stacks.math.columbia.edu/tag/0731)
* [Stacks Project, Tag 0733](https://stacks.math.columbia.edu/tag/0733)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X₁ X₂ Y : AlgebraicSpaces B S hS}

/-- Let `T ⋙ G ≅ T' ⋙ G'` with `G` and `G'` exact. If `G'` of the `n`-th right derived functor of
`T'` vanishes at `K`, then so does `G` of that of `T`. -/
private theorem isZero_obj_rightDerived_of_iso {A D D' C : Type*} [Category A] [Category D]
    [Category D'] [Category C] [Abelian A] [Abelian D] [Abelian D'] [Abelian C]
    [HasInjectiveResolutions A] (T : A ⥤ D) (T' : A ⥤ D') (G : D ⥤ C) (G' : D' ⥤ C)
    [T.Additive] [T'.Additive] [G.Additive] [G'.Additive] [G.PreservesHomology]
    [G'.PreservesHomology] (e : T ⋙ G ≅ T' ⋙ G') (n : ℕ) (K : A)
    (h : IsZero (G'.obj ((T'.rightDerived n).obj K))) : IsZero (G.obj ((T.rightDerived n).obj K)) :=
  h.of_iso (((Functor.rightDerivedCompIso T G n).app K).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso e n).app K ≪≫ (Functor.rightDerivedCompIso T' G' n).app K)

/-- A module is zero if its underlying abelian group is. -/
private theorem isZero_of_isZero_obj_uliftForget {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (h : IsZero ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u}).obj M)) : IsZero M := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact @Equiv.subsingleton _ _ (Equiv.ulift.{u + 1, u}).symm
    (AddCommGrpCat.isZero_iff_subsingleton.1 h)

/-- For `a : X₁ ⟶ X₂`, `b : X₂ ⟶ Y` and an injective `𝒪_{X₁}`-module `Z`, the higher right derived
functors of `Γ(Y, b_* −)` vanish at `a_* Z`. -/
theorem acyclic_pushforwardGlobalSections_modulePushforward_of_injective (a : X₁ ⟶ X₂)
    (b : X₂ ⟶ Y) (Z : Modules.{u, u} B S hS X₁.1 X₁.2) [Injective Z] :
    have := enoughInjectives_modules B S hS X₂.1 X₂.2
    DCAG.RightDerivedComp.acyclic (modulePushforward B S hS b ⋙
      globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
      ((modulePushforward B S hS a).obj Z) := by
  intro _ n hn
  have := hasInjectiveResolutions_modules B S hS X₂.1 X₂.2
  have := modulePushforward_additive B S hS b
  let T := modulePushforward B S hS b ⋙ globalSectionsFunctor.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
  let Γ₂ := globalSectionsFunctor.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X₂.1 X₂.2).O))
  have h₀ : IsZero ((forget₂ _ AddCommGrpCat.{u + 1}).obj
      ((Γ₂.rightDerived n).obj ((modulePushforward B S hS a).obj Z))) :=
    Functor.map_isZero _
      (acyclic_globalSectionsFunctor_modulePushforward_of_injective B S hS a Z n hn)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact AddCommGrpCat.isZero_iff_subsingleton.1 (isZero_obj_rightDerived_of_iso T Γ₂
    (forget₂ _ AddCommGrpCat.{u + 1}) (forget₂ _ AddCommGrpCat.{u + 1})
    (globalSectionsModulePushforwardIso B S hS b) n _ h₀)

section TerminalChart

variable {W : SmallEtale B S hS Y.1} (hW : IsTerminal W)

include hW in
/-- For `a : X₁ ⟶ X₂`, `b : X₂ ⟶ Y`, a terminal chart `W` of `Y` and an injective `𝒪_{X₁}`-module
`Z`, the higher right derived functors of `Γ(W, b_* −)` vanish at `a_* Z`. -/
theorem acyclic_pushforwardEvaluation_modulePushforward_of_injective (a : X₁ ⟶ X₂)
    (b : X₂ ⟶ Y) (Z : Modules.{u, u} B S hS X₁.1 X₁.2) [Injective Z] :
    have := enoughInjectives_modules B S hS X₂.1 X₂.2
    DCAG.RightDerivedComp.acyclic (modulePushforward B S hS b ⋙
      SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (Opposite.op W))
      ((modulePushforward B S hS a).obj Z) := by
  intro _ n hn
  have := hasInjectiveResolutions_modules B S hS X₂.1 X₂.2
  have := modulePushforward_additive B S hS b
  let O := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
  have : (SheafOfModules.evaluation O (Opposite.op W)).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let T := modulePushforward B S hS b ⋙ SheafOfModules.evaluation O (Opposite.op W)
  let T' := modulePushforward B S hS b ⋙ globalSectionsFunctor.{u + 1, u, u, u} O
  let G := forget₂ (ModuleCat.{u} (O.obj.obj (Opposite.op W))) AddCommGrpCat.{u} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}
  let e : T' ⋙ forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1} ≅
      T ⋙ G :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (modulePushforward B S hS b)
      (globalSectionsFunctorForgetIsoEvaluation.{u + 1, u, u, u} O (Opposite.op W) hW.op) ≪≫
      (Functor.associator _ _ _).symm
  have h₀ := acyclic_pushforwardGlobalSections_modulePushforward_of_injective B S hS a b Z n hn
  exact isZero_of_isZero_obj_uliftForget (isZero_obj_rightDerived_of_iso T T' G
    (forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1}) e.symm n _
    (Functor.map_isZero _ h₀))

include hW in
/-- If `R^n Γ(Y, −)` vanishes at `K`, then so does the `n`-th right derived functor of the sections
over a terminal chart of `Y`. -/
theorem isZero_rightDerived_evaluation_of_isZero_rightDerived_globalSectionsFunctor
    (K : Modules.{u, u} B S hS Y.1 Y.2) (n : ℕ)
    (h : have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
      IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived n).obj K)) :
    have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
    IsZero (((SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (Opposite.op W)).rightDerived
        n).obj K) := by
  have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
  let O := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
  have : (SheafOfModules.evaluation O (Opposite.op W)).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let G := forget₂ (ModuleCat.{u} (O.obj.obj (Opposite.op W))) AddCommGrpCat.{u} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}
  exact isZero_of_isZero_obj_uliftForget (isZero_obj_rightDerived_of_iso
    (SheafOfModules.evaluation O (Opposite.op W)) (globalSectionsFunctor.{u + 1, u, u, u} O) G
    (forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1})
    (globalSectionsFunctorForgetIsoEvaluation.{u + 1, u, u, u} O (Opposite.op W) hW.op).symm n K
    (Functor.map_isZero _ h))

include hW in
/-- For `a : X₁ ⟶ X₂`, `b : X₂ ⟶ Y`, a terminal chart `W` of `Y` and an `𝒪_{X₁}`-module `N` with
`R^q a_* N = 0` for `q > 0`, there is an isomorphism
`R^p Γ(W, (a ≫ b)_* −)(N) ≅ R^p Γ(W, b_* −)(a_* N)` of `𝒪_Y(W)`-modules. -/
def pushforwardEvaluationRightDerivedCompIso (a : X₁ ⟶ X₂) (b : X₂ ⟶ Y)
    (N : Modules.{u, u} B S hS X₁.1 X₁.2)
    (hN : ∀ q, 0 < q →
      have := hasInjectiveResolutions_modules B S hS X₁.1 X₁.2
      IsZero (((modulePushforward B S hS a).rightDerived q).obj N)) (p : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X₁.1 X₁.2
    have := hasInjectiveResolutions_modules B S hS X₂.1 X₂.2
    ((modulePushforward B S hS (a ≫ b) ⋙ SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
          (Opposite.op W)).rightDerived
        p).obj N ≅
      ((modulePushforward B S hS b ⋙ SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
          (Opposite.op W)).rightDerived
        p).obj ((modulePushforward B S hS a).obj N) :=
  have := hasInjectiveResolutions_modules B S hS X₁.1 X₁.2
  have := enoughInjectives_modules B S hS X₂.1 X₂.2
  have := modulePushforward_additive B S hS a
  have := modulePushforward_additive B S hS b
  have := modulePushforward_additive B S hS (a ≫ b)
  have : (SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
      (Opposite.op W)).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  (Functor.rightDerivedIsoOfNatIso
      (Functor.isoWhiskerRight (modulePushforwardCompIso B S hS a b).symm _ ≪≫
        Functor.associator _ _ _) p).app N ≪≫
    DCAG.RightDerivedComp.objIsoOfAcyclicImage (modulePushforward B S hS a)
      (modulePushforward B S hS b ⋙ SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (Opposite.op W)) hN
      (fun Z _ ↦ acyclic_pushforwardEvaluation_modulePushforward_of_injective B S hS hW a b Z) p

include hW in
/-- If every `R^q f_* F` is acyclic for the sections over a terminal chart `W` of `Y`, then
`R^n Γ(W, f_* −)(F) ≅ Γ(W, R^n f_* F)` as `𝒪_Y(W)`-modules. -/
def evaluationRightDerivedIso (f : X₁ ⟶ Y) (F : Modules.{u, u} B S hS X₁.1 X₁.2)
    (hR : ∀ q : ℕ,
      have := hasInjectiveResolutions_modules B S hS X₁.1 X₁.2
      have := enoughInjectives_modules B S hS Y.1 Y.2
      DCAG.RightDerivedComp.acyclic (SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
          (Opposite.op W))
        (((modulePushforward B S hS f).rightDerived q).obj F)) (n : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X₁.1 X₁.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    ((modulePushforward B S hS f ⋙ SheafOfModules.evaluation
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
            (Opposite.op W)).rightDerived
          n).obj F ≅
      (SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
          (Opposite.op W)).obj (((modulePushforward B S hS f).rightDerived n).obj F) :=
  have := enoughInjectives_modules B S hS X₁.1 X₁.2
  have := hasInjectiveResolutions_modules B S hS X₁.1 X₁.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  have := modulePushforward_additive B S hS f
  have : (SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
      (Opposite.op W)).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  (injectiveResolution F).isoRightDerivedObj (modulePushforward B S hS f ⋙
      SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (Opposite.op W)) n ≪≫
    DCAG.Cohomology.RightDerivedCoEdge.homologyIsoMapHomologyOfAcyclic
      (SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (Opposite.op W))
      (DCAG.RightDerivedComp.mapCocomplex (modulePushforward B S hS f)
        (injectiveResolution F))
      (fun q m hm ↦
        have := (injectiveResolution F).injective q
        isZero_rightDerived_evaluation_of_isZero_rightDerived_globalSectionsFunctor
          B S hS hW _ m
          (acyclic_globalSectionsFunctor_modulePushforward_of_injective B S hS f _ m hm))
      (fun q ↦ DCAG.Cohomology.RightDerivedCoEdge.acyclic_of_iso _
        ((injectiveResolution F).isoRightDerivedObj (modulePushforward B S hS f) q) (hR q)) n ≪≫
    (SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (Opposite.op W)).mapIso
      ((injectiveResolution F).isoRightDerivedObj (modulePushforward B S hS f) n).symm

include hW in
/-- Let `b : X₂ ⟶ Y`, and let `W` and `W₂` be terminal charts of `Y` and `X₂`. If the `n`-th right
derived functor of `Γ(W₂, −)` vanishes at `K`, then so does that of `Γ(W, b_* −)`. -/
theorem isZero_rightDerived_pushforwardEvaluation_of_isZero_rightDerived_evaluation
    (b : X₂ ⟶ Y) {W₂ : SmallEtale B S hS X₂.1} (hW₂ : IsTerminal W₂)
    (K : Modules.{u, u} B S hS X₂.1 X₂.2) (n : ℕ)
    (h : have := hasInjectiveResolutions_modules B S hS X₂.1 X₂.2
      IsZero (((SheafOfModules.evaluation
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X₂.1 X₂.2).O))
          (Opposite.op W₂)).rightDerived
          n).obj K)) :
    have := hasInjectiveResolutions_modules B S hS X₂.1 X₂.2
    IsZero (((modulePushforward B S hS b ⋙ SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (Opposite.op W)).rightDerived
        n).obj K) := by
  have := hasInjectiveResolutions_modules B S hS X₂.1 X₂.2
  have := modulePushforward_additive B S hS b
  let O := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
  let O₂ := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X₂.1 X₂.2).O)
  have : (SheafOfModules.evaluation O (Opposite.op W)).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  have : (SheafOfModules.evaluation O₂ (Opposite.op W₂)).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let T := modulePushforward B S hS b ⋙ SheafOfModules.evaluation O (Opposite.op W)
  let G := forget₂ (ModuleCat.{u} (O.obj.obj (Opposite.op W))) AddCommGrpCat.{u} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}
  let G₂ := forget₂ (ModuleCat.{u} (O₂.obj.obj (Opposite.op W₂))) AddCommGrpCat.{u} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}
  let e : T ⋙ G ≅ SheafOfModules.evaluation O₂ (Opposite.op W₂) ⋙ G₂ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (modulePushforward B S hS b)
      (globalSectionsFunctorForgetIsoEvaluation.{u + 1, u, u, u} O (Opposite.op W) hW.op).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ globalSectionsModulePushforwardIso B S hS b ≪≫
      globalSectionsFunctorForgetIsoEvaluation.{u + 1, u, u, u} O₂ (Opposite.op W₂) hW₂.op
  exact isZero_of_isZero_obj_uliftForget
    (isZero_obj_rightDerived_of_iso T (SheafOfModules.evaluation O₂ (Opposite.op W₂)) G G₂ e n K
      (Functor.map_isZero G₂ h))

end TerminalChart

end AlgebraicGeometry.Space
