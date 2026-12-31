/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/NativeCohomologyAndColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic

/-!
# Mathlib's cohomology of an abelian sheaf over an open

## Main definitions

* `DCAG.Cohomology.AbelianColimit.abSections`: the functor `Γ(U, -)` on abelian sheaves.
* `DCAG.Cohomology.AbelianColimit.H'functor`: Mathlib's cohomology `Sheaf.H'` over `U`, as a functor
  of the sheaf.

## Main results

* `DCAG.Cohomology.AbelianColimit.nonempty_H'functor_iso_rightDerived`: it is the right derived
  functor of `Γ(U, -)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.AbelianColimit

variable {X : Type u} [TopologicalSpace X]

/-- The functor `Γ(U, -)` on abelian sheaves.  It is reducible so that the instances for
`sheafSections` apply. -/
abbrev abSections (U : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-- Mathlib's cohomology `Sheaf.H' · q U` as a functor of the sheaf.  It is reducible so that its
values unfold to `Sheaf.H'`. -/
abbrev H'functor (U : Opens X) (q : ℕ) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) q ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)

/-- Mathlib's cohomology over `U` is the right derived functor of `Γ(U, -)`. -/
theorem nonempty_H'functor_iso_rightDerived (U : Opens X) (q : ℕ) :
    Nonempty (H'functor U q ≅ (abSections U).rightDerived q) :=
  ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived (abSections U) _
    (ModuleSheafCohomology.evaluationRepresentation (Opens.grothendieckTopology X) U) q

end DCAG.Cohomology.AbelianColimit

end
