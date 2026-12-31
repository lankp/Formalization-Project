/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFiniteTypeQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteEpi

/-!
# Quotients of modules of finite type on an algebraic space

## Main results

* `AlgebraicGeometry.Space.isFiniteTypeOnSite_of_epi`: a quotient of a module of finite type is of
  finite type.

## References

* [Stacks Project, Tag 05VR](https://stacks.math.columbia.edu/tag/05VR)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- A quotient of a module of finite type on an algebraic space is of finite type ([Stacks, Tag
05VR]). -/
@[stacks 05VR "finite type, quotients"]
theorem isFiniteTypeOnSite_of_epi {M N : Modules.{u, u} B S hS X hX} (p : M ⟶ N) [Epi p]
    (hM : SheafOfModules.IsFiniteTypeOnSite M) :
    SheafOfModules.IsFiniteTypeOnSite N :=
  DCAG.SheafOfModules.isFiniteTypeOnSite_of_epi p hM

/-- The cokernel of a morphism of modules with target of finite type is of finite type. -/
theorem isFiniteTypeOnSite_cokernel_of_isFiniteTypeOnSite
    {M N : Modules.{u, u} B S hS X hX} (f : M ⟶ N)
    (hN : SheafOfModules.IsFiniteTypeOnSite N) :
    SheafOfModules.IsFiniteTypeOnSite (cokernel f) :=
  isFiniteTypeOnSite_of_epi B S hS X hX (cokernel.π f) hN

end AlgebraicGeometry.Space
