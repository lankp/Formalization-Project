/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleExactAssociatedModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackToposGeneral
public import SchemeTheory.Descent.AssociatedModule.SmallEtalePullbackExact

/-!
# Exactness of the associated module on the small étale site

Let `ε : (S_étale, 𝒪) ⟶ (S_Zar, 𝒪_S)` be the morphism of ringed sites of a scheme `S`. The pullback
of sheaves of modules along `ε` is the associated-module functor `𝓕 ↦ 𝓕^a`. It is exact, and
`𝓕^a = 0` implies `𝓕 = 0`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.assocIso`: the pullback along `ε` is the associated-module functor.

## Main results

* `AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule`: the associated-module
  functor is left exact.
* `AlgebraicGeometry.SmallEtale.isZero_of_isZero_associatedModule`: a sheaf of modules with
  associated module zero is zero.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Sheaves.RingedToposModules

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The pullback of sheaves of modules along the morphism of ringed topoi `ε : S_étale ⟶ S_Zar`
is the associated-module functor. -/
def assocIso : toZariskiModulePullback B S hS ≅ associatedModule B S hS :=
  RingedSite.HomGeneral.pullbackModulesToposIsoGeneral (toZariskiRingedSiteHom B S hS)

/-- The associated-module functor `ε^* : Mod(𝒪_S) ⥤ Mod(S_étale, 𝒪)` is left exact. As a left
adjoint it is right exact, hence it is exact. -/
@[stacks 08H8 "exactness"]
theorem preservesFiniteLimits_associatedModule :
    PreservesFiniteLimits (associatedModule B S hS) :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (assocIso B S hS)
    ((exactFunctor_iff _).mp (exactFunctor_pullbackModules_toZariski B S hS)).1

/-- The associated-module functor is left exact as a functor on sheaves of modules over the sheaf
of rings of `S`. -/
instance preservesFiniteLimits_associatedModuleOfSheaf :
    PreservesFiniteLimits (associatedModuleOfSheaf B S hS) :=
  preservesFiniteLimits_associatedModule B S hS

/-- A sheaf of `𝒪_S`-modules `𝓕` with `𝓕^a = 0` is zero. -/
@[stacks 08H8 "zero detection"]
theorem isZero_of_isZero_associatedModule
    (F : _root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O))
    (h : IsZero ((associatedModule B S hS).obj F)) : IsZero F :=
  isZero_of_isZero_toZariskiModulePullback B S hS F (h.of_iso ((assocIso B S hS).app F))

end AlgebraicGeometry.SmallEtale

end
