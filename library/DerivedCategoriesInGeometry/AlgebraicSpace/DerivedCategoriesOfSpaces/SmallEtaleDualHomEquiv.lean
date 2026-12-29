/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtaleDualHomEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Morphisms out of a perfect object as morphisms out of `𝒪_X` into the tensor with its dual

Let `X` be an algebraic space and `E` a perfect object of `D(𝒪_X)` with dual
`E^∨ = RSheafHom(E, 𝒪_X)`.  For every `M` in `D(𝒪_X)`,

`Hom_{D(𝒪_X)}(E, M) ≅ Hom_{D(𝒪_X)}(𝒪_X, E^∨ ⊗^L M)`,

as abelian groups and naturally in `M`.  This is the identification
`Ext^i_{𝒪_X}(E, M) = H^i(X, E^∨ ⊗^L M)` "by construction of `E^∨`" in the proof of Stacks 08JN,
before `Hom(𝒪_X, -[i])` is read as hypercohomology.

## References

* [Stacks Project, Tag 08JN](https://stacks.math.columbia.edu/tag/08JN)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- Tensoring with a fixed object on the right is additive. -/
instance smallEtaleDerivedTensor_flip_obj_additive
    (P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedTensor B S hS X).flip.obj P).Additive := by
  let := (smallEtaleDerivedTensorProduct B S hS X).commShift₂.commShiftFlipObj P
  have := (smallEtaleDerivedTensorProduct B S hS X).exact_left P
  exact inferInstanceAs ((smallEtaleDerivedTensorProduct B S hS X).tensor.flip.obj P).Additive

/-- Tensoring with a fixed object on the left commutes with the shifts. -/
instance smallEtaleDerivedTensor_obj_commShift
    (P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedTensor B S hS X).obj P).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift₂.commShiftObj P

end AlgebraicGeometry.Space

end
