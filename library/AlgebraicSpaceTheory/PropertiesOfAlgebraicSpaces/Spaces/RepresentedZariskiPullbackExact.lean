/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiPullbackExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp

/-!
# The pullback from the Zariski site of a scheme to the small étale site is exact

Let $X = h_U$ for a scheme $X_0$ of the big fppf site, and let $\varepsilon$ be the morphism from
the small étale topos of $X$ to the Zariski topos of $X_0$.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiModulePullback`: the functor $\varepsilon^*$ on
  modules.
* `AlgebraicGeometry.Space.representedZariskiModulePushforward`: the functor $\varepsilon_*$ on
  modules.
* `AlgebraicGeometry.Space.representedZariskiPushforwardEvaluationIso`: the sections of
  $\varepsilon_*M$ over an open $W$ of $X_0$ are those of $M$ over the étale chart $W$.

## Main results

* `AlgebraicGeometry.Space.representedZariskiModulePullback_exact`: $\varepsilon^*$ is exact.

## References

* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The direct image of sheaves of sets from the small étale site of $X$ to that of $X_0$ is an
equivalence. -/
instance
    isEquivalence_representedSmallEtaleRingedToposHom_pushforward :
    (representedSmallEtaleRingedToposHom
      B S hS U).toToposHom.pushforward.IsEquivalence :=
  inferInstanceAs (Equivalence.sheafCongr (representedSchemeSmallEtaleTopology B S hS U)
    (SmallEtale.topology B S hS (yoneda.obj U))
    (representedSmallEtaleEquivalence B S hS U).symm (Type u)).inverse.IsEquivalence

/-- The identification of the structure sheaves of $X_0$ and $X$ is an isomorphism. -/
instance isIso_representedCommRingStructureMap :
    IsIso (representedCommRingStructureMap B S hS U) :=
  ⟨⟨{ hom := 𝟙 _ }, rfl, rfl⟩⟩

/-- The structure map of the equivalence of the small étale topoi of $X$ and $X_0$ is an
isomorphism. -/
instance isIso_representedSmallEtaleRingedToposHom_fSharp :
    IsIso (representedSmallEtaleRingedToposHom
      B S hS U).fSharp := by
  change IsIso (representedCommRingStructureMap B S hS U ≫ _)
  exact IsIso.comp_isIso' inferInstance (Iso.isIso_inv _)

/-- The pullback of modules from the small étale site of $X_0$ to that of $X$ is exact. -/
theorem representedSmallEtaleRingedToposHom_pullbackModules_exact :
    exactFunctor _ _
      ((representedSmallEtaleRingedToposHom
        B S hS U).toModulesHom.pullbackModules) := by
  have h := RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom
    (representedSmallEtaleRingedToposHom B S hS U)
  rw [h]
  have hiso := RingedToposHom.isIso_fSharpInverseImage
    (representedSmallEtaleRingedToposHom B S hS U)
  exact DCAG.Sheaves.RingedToposModules.exactFunctor_pullbackModules_of_preservesFiniteLimits
    (representedSmallEtaleRingedToposHom B S hS U)
    (DCAG.Sheaves.RingedToposModules.preservesFiniteLimits_extendScalars_of_iso _ _ _ _
      ((sheafCompose (SmallEtale.topology B S hS (yoneda.obj U))
          (forget₂ CommRingCat.{u} RingCat.{u})).mapIso
        (asIso (representedSmallEtaleRingedToposHom
          B S hS U).fSharpInverseImage)) rfl)

/-- The functor $\varepsilon^*$ from the modules on $X_0$ to the modules on $X$. -/
abbrev representedZariskiModulePullback :=
  DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedScheme B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS U).toModulesHom

/-- The functor $\varepsilon_*$ from the modules on $X$ to the modules on $X_0$. -/
abbrev representedZariskiModulePushforward :=
  RingedToposHom.pushforwardModules (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedScheme B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS U)

/-- The functor $\varepsilon^*$ on modules is exact. -/
theorem representedZariskiModulePullback_exact :
    exactFunctor _ _
      (representedZariskiModulePullback B S hS U) := by
  have h₀ := _root_.AlgebraicGeometry.SmallEtale.exactFunctor_pullbackModules_toZariski
    (associatedBigEtaleSite B) (representedScheme B S hS U)
    U.left.property
  have h₁ :=
    representedSmallEtaleRingedToposHom_pullbackModules_exact
      B S hS U
  have h := RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom
    (_root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom (associatedBigEtaleSite B)
      (representedScheme B S hS U) U.left.property)
  rw [_root_.AlgebraicGeometry.SmallEtale.toZariskiModulePullback, ← h] at h₀
  rw [exactFunctor_iff] at h₀ h₁ ⊢
  obtain ⟨_, _⟩ := h₀
  obtain ⟨_, _⟩ := h₁
  let e := RingedToposHom.pullbackModulesCompIso
    (representedSmallEtaleRingedToposHom B S hS U)
    (_root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom (associatedBigEtaleSite B)
      (representedScheme B S hS U) U.left.property)
  exact ⟨preservesFiniteLimits_of_natIso e.symm, preservesFiniteColimits_of_natIso e.symm⟩

/-- The sections of $\varepsilon_*F$ over an open $W$ of $X_0$ are those of $F$ over the étale chart
$W$ of $X$, for a sheaf of sets $F$. -/
def representedZariskiSectionsComparison
    (W : (representedScheme B S hS U).Opens) :
    (representedZariskiRingedToposHom
          B S hS U).toToposHom.pushforward ⋙
        Sheaf.sectionsFunctor
          (Opens.grothendieckTopology ↥(representedScheme B S hS U))
          (Opposite.op W) ⟶
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS (yoneda.obj U))
        (Opposite.op ((representedSchemeOpensToSmallEtale
          B S hS U).obj W)) where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

/-- The sections of $\varepsilon_*F$ over an open $W$ preserve finite products in $F$. -/
instance preservesFiniteProducts_representedZariski_pushforward_comp_sections
    (W : (representedScheme B S hS U).Opens) :
    PreservesFiniteProducts
      ((representedZariskiRingedToposHom
          B S hS U).toToposHom.pushforward ⋙
        Sheaf.sectionsFunctor
          (Opens.grothendieckTopology ↥(representedScheme B S hS U))
          (Opposite.op W)) :=
  haveI := (representedZariskiRingedToposHom
    B S hS U).toToposHom.adj.rightAdjoint_preservesLimits
  haveI h : PreservesFiniteProducts (Sheaf.sectionsFunctor.{u}
      (Opens.grothendieckTopology ↥(representedScheme B S hS U))
      (Opposite.op W)) := by
    delta Sheaf.sectionsFunctor
    infer_instance
  @comp_preservesFiniteProducts _ _ _ _ _ _ _ _ inferInstance h

/-- The sections of $\varepsilon_*M$ over an open $W$ of $X_0$ are those of $M$ over the étale chart
$W$ of $X$, as abelian groups, naturally in the module $M$. -/
def representedZariskiPushforwardEvaluationIso
    (W : (representedScheme B S hS U).Opens) :
    representedZariskiModulePushforward B S hS U ⋙
        SheafOfModules.evaluation _ (Opposite.op W) ⋙ forget₂ _ AddCommGrpCat.{u} ≅
      SheafOfModules.evaluation _
          (Opposite.op ((representedSchemeOpensToSmallEtale
            B S hS U).obj W)) ⋙
        forget₂ _ AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun M ↦ AddEquiv.toAddCommGrpIso
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun x y ↦ Sheaf.app_moduleAddObj _ M
        (representedZariskiSectionsComparison B S hS U W) x y })
    (fun _ ↦ rfl)

end AlgebraicGeometry.Space
