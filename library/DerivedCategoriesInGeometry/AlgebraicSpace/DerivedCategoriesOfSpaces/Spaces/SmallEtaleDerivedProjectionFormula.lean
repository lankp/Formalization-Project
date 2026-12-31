/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension

/-!
# The projection formula map of a morphism of algebraic spaces

A morphism `f : X ⟶ Y` of algebraic spaces has, for `E ∈ D(𝒪_X)` and `K ∈ D(𝒪_Y)`, a canonical map
`Rf_*(E) ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleProjectionFormulaMap`

## References

* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The projection formula map `Rf_*(E) ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of a morphism of algebraic
spaces, the adjoint of `Lf^*(Rf_*E ⊗^L K) ≅ Lf^*Rf_*E ⊗^L Lf^*K ⟶ E ⊗^L Lf^*K`. -/
def smallEtaleProjectionFormulaMap (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    ((smallEtaleDerivedTensor B S hS Y).obj
        ((DCAG.Cohomology.DerivedPushforward.derivedPushforward
          (X := smallEtaleRingedTopos B S hS _) (Y := smallEtaleRingedTopos B S hS _)
          (smallEtaleRingedToposHom B S hS f)).obj E)).obj K ⟶
      (DCAG.Cohomology.DerivedPushforward.derivedPushforward
          (X := smallEtaleRingedTopos B S hS _) (Y := smallEtaleRingedTopos B S hS _)
          (smallEtaleRingedToposHom B S hS f)).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj
          ((smallEtaleDerivedModulePullback B S hS f).obj K)) :=
  adjunctionTensorMap (smallEtaleDerivedModuleAdjunction B S hS f)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (smallEtaleDerivedPullbackTensorIso f).hom E K

end AlgebraicGeometry.Space
