/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension

/-!
# The derived tensor product on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedTensorProduct`,
  `AlgebraicGeometry.Space.smallEtaleDerivedTensor`: the derived tensor product on `D(𝒪_X)`, as a
  structure and as a bifunctor.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso`: the isomorphism
  `Lf^*(K ⊗ L) ≅ Lf^* K ⊗ Lf^* L` for a morphism `f` of algebraic spaces.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The total tensor product of two complexes of modules on the small étale site exists. -/
local instance hasMapBifunctor_sheafTensor_smallEtale (X : AlgebraicSpaces B S hS)
    (K₁ K₂ : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) ℤ) :
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (smallEtaleRingedSite B S hS X.1 X.2).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u + 1, u, u, u, u} _ K₁ K₂

/-- The total tensor product of two complexes of modules on the small étale ringed topos exists. -/
theorem hasMapBifunctor_sheafTensor_smallEtaleRingedTopos (X : AlgebraicSpaces B S hS)
    (K₁ K₂ : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O)) ℤ) :
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (smallEtaleRingedTopos B S hS X).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u + 1, u, u, u, u} _ K₁ K₂

/-- The derived tensor product on `D(𝒪_X)`. -/
abbrev smallEtaleDerivedTensorProduct (X : AlgebraicSpaces B S hS) :
    DCAG.SheafOfModules.DerivedTensorProduct (smallEtaleRingedSite B S hS X.1 X.2) :=
  DCAG.SheafOfModules.canonicalDerivedTensorProduct.{u + 1, u} _

/-- The bifunctor `K ⊗ L` of the derived tensor product on `D(𝒪_X)`. -/
abbrev smallEtaleDerivedTensor (X : AlgebraicSpaces B S hS) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
        DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  (smallEtaleDerivedTensorProduct B S hS X).tensor

variable {B S hS} {X Y : AlgebraicSpaces B S hS}

/-- For a morphism `f : X ⟶ Y` of algebraic spaces, the isomorphism `Lf^*(K ⊗ L) ≅ Lf^* K ⊗ Lf^* L`,
natural in `K` and `L`. -/
def smallEtaleDerivedPullbackTensorIso (f : X ⟶ Y) :
    Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y) ⋙
        smallEtaleDerivedModulePullback B S hS f ≅
      (smallEtaleDerivedModulePullback B S hS f).prod
          (smallEtaleDerivedModulePullback B S hS f) ⋙
        Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X) :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso
    (smallEtaleRingedToposHom B S hS f) (smallEtaleDerivedTensorProduct B S hS X)
    (smallEtaleDerivedTensorProduct B S hS Y)

end AlgebraicGeometry.Space
