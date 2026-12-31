/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Quot/QuotFunctorPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts

/-!
# Modules with proper support

## Main results

* `hasProperSupport_of_iso`: a module isomorphic to one with proper support has proper support.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- If `M` and `N` are isomorphic modules on `X` and the support of `M` is proper over `Y`, then the
support of `N` is proper over `Y`. -/
theorem hasProperSupport_of_iso {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : AlgebraicSpaces B S hS} {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (g : X.1 ⟶ Y) (hg : IsLocallyOfFiniteType B S hS g)
    {M N : Modules.{u, u} B S hS X.1 X.2} (e : M ≅ N)
    (h : HasProperSupport B S hS X.property hY g hg ((SheafOfModules.toSheaf _).obj M)) :
    HasProperSupport B S hS X.property hY g hg ((SheafOfModules.toSheaf _).obj N) :=
  Eq.rec (motive := fun s _ ↦ ∃ hcl : IsClosed s,
    IsProperOver B S hS X.property hY g hg s hcl) h (supportOfSheaf_eq_of_iso B S hS X e)

end AlgebraicGeometry.Space
