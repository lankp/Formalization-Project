/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/ModuleStalkSheafExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of sheaves of modules are exact

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG

universe w v u

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) (R : Sheaf J RingCat.{w})

section Exactness

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The stalk of sheaves of `R`-modules at a point of a site is an exact functor. -/
@[stacks 04EQ "part (1)"]
theorem exactFunctor_sheafModuleFiber :
    exactFunctor (SheafOfModules.{w} R)
      (ModuleCat.{w} ((Φ.presheafFiber (A := RingCat.{w})).obj R.obj))
      (sheafModuleFiber Φ R) := by
  have := preservesFiniteLimits_of_natIso (sheafModuleFiberCompForget₂ Φ R).symm
  have := preservesFiniteColimits_of_natIso (sheafModuleFiberCompForget₂ Φ R).symm
  exact (exactFunctor_iff _).mpr
    ⟨preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{w}),
     preservesFiniteColimits_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{w})⟩

/-- The stalk of sheaves of modules over a sheaf of commutative rings, as modules over the stalk of
the rings, is an exact functor. -/
theorem exactFunctor_sheafModuleFiberOfCommRing (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    exactFunctor (SheafOfModules.{w} (commRingSheafToRingSheaf O))
      (ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj))
      (sheafModuleFiberOfCommRing Φ O) := by
  obtain ⟨_, _⟩ := (exactFunctor_iff _).mp
    (exactFunctor_sheafModuleFiber Φ (commRingSheafToRingSheaf O))
  have : PreservesFiniteLimits
      (ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ O).inv.hom) :=
    preservesFiniteLimits_restrictScalars _
  have : PreservesFiniteColimits
      (ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ O).inv.hom) :=
    preservesFiniteColimits_restrictScalars _
  exact (exactFunctor_iff _).mpr
    ⟨comp_preservesFiniteLimits _ _, comp_preservesFiniteColimits _ _⟩

end Exactness

section Sheafification

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The homomorphism from the stalk of a presheaf of modules to that of its sheafification. -/
noncomputable def moduleFiberSheafificationComparison :
    presheafModuleFiber Φ R.obj ⟶
      PresheafOfModules.sheafification (𝟙 R.obj) ⋙ sheafModuleFiber Φ R :=
  Functor.whiskerRight
    (PresheafOfModules.sheafificationAdjunction (R := R) (𝟙 R.obj)).unit
    (presheafModuleFiber Φ R.obj)

/-- A presheaf of modules and its sheafification have the same stalks. -/
@[stacks 04EQ "part (3)"]
theorem isIso_moduleFiberSheafificationComparison :
    IsIso (moduleFiberSheafificationComparison Φ R) := by
  have : ∀ M, IsIso ((moduleFiberSheafificationComparison Φ R).app M) := fun M ↦
    isIso_presheafModuleFiber_map_sheafificationAdjunction_unit Φ R M
  exact NatIso.isIso_of_isIso_app _

end Sheafification

end DCAG
