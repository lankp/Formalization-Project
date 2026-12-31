/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/LimitPerfectObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.InverseSystemSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects

/-!
# Perfect objects on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.perfectProperty`: perfectness, as a property of the objects of
  `D(𝒪_X)` for an algebraic space `X`.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

/-! ### The category of perfect objects on an algebraic space -/

section PerfectObjects

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)
  [∀ U : (smallEtaleRingedSite B S hS X.obj X.property).C,
    HasSheafify ((smallEtaleRingedSite B S hS X.obj X.property).J.over U) AddCommGrpCat.{u}]
  [∀ U : (smallEtaleRingedSite B S hS X.obj X.property).C,
    ((smallEtaleRingedSite B S hS X.obj X.property).J.over U).WEqualsLocallyBijective
      AddCommGrpCat.{u}]
  [∀ U : (smallEtaleRingedSite B S hS X.obj X.property).C,
    ((smallEtaleRingedSite B S hS X.obj X.property).J.over U).HasSheafCompose
      (forget₂ RingCat.{u} AddCommGrpCat.{u})]

/-- Perfectness of an object of `D(𝒪_X)`, for an algebraic space `X`, as a property of objects. -/
def perfectProperty :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS X.obj X.property)) :=
  fun E ↦ (smallEtaleRingedSite B S hS X.obj X.property).IsPerfect E

end PerfectObjects

end AlgebraicGeometry.Space
