/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExteriorAlgebraSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.GradedSitePushforwardEquivalence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod

/-!
# Sheaves of graded algebras on an open subspace
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- The identity of the structure sheaf of an open subspace. -/
abbrev openSubspaceStructureMap :
    structureSheafRing (openSubspace U) ⟶
      ((openSubspaceSiteFunctor U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥U)
        ((Opens.grothendieckTopology X.carrier).over U)).obj ((structureSheafRing X).over U) :=
  𝟙 _

/-- A sheaf of graded algebras on the localized site over `U`, as one on the open subspace `U`. -/
def openSubspaceGradedAlgebra
    (A : _root_.SheafOfModules.GradedAlgebra.{u, u} ((structureSheafRing X).over U)) :
    _root_.SheafOfModules.GradedAlgebra.{u, u} (structureSheafRing (openSubspace U)) :=
  _root_.SheafOfModules.GradedAlgebra.pushforward (openSubspaceStructureMap U) A

/-- The pieces of `openSubspaceGradedAlgebra U A` are those of `A`. -/
@[simp]
theorem openSubspaceGradedAlgebra_piece
    (A : _root_.SheafOfModules.GradedAlgebra.{u, u} ((structureSheafRing X).over U)) (n : ℤ) :
    (openSubspaceGradedAlgebra U A).piece n = (openSubspaceEquiv U).functor.obj (A.piece n) :=
  rfl

/-- The functor from modules on the localized site to those on `U` reflects isomorphisms. -/
instance reflectsIsomorphisms_pushforward_openSubspaceStructureMap :
    (_root_.SheafOfModules.pushforward.{u} (openSubspaceStructureMap U)).ReflectsIsomorphisms :=
  inferInstanceAs ((openSubspaceEquiv U).functor).ReflectsIsomorphisms

/-- The functor from modules on the localized site to those on `U` is full. -/
instance full_pushforward_openSubspaceStructureMap :
    (_root_.SheafOfModules.pushforward.{u} (openSubspaceStructureMap U)).Full :=
  inferInstanceAs ((openSubspaceEquiv U).functor).Full

/-- The functor from modules on the localized site to those on `U` is faithful. -/
instance faithful_pushforward_openSubspaceStructureMap :
    (_root_.SheafOfModules.pushforward.{u} (openSubspaceStructureMap U)).Faithful :=
  inferInstanceAs ((openSubspaceEquiv U).functor).Faithful

end DCAG.SheafOfModules
