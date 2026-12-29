/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedPushforwardPullbackTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardTensorMap
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapEquivalence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackSingleUnit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLawNaturality

/-!
# The map `E ⊗^L Rf_*𝒪_X ⟶ Rf_*Lf^*E` of Stacks 08IJ

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf site
`B`, and `E ∈ D(𝒪_Y)`.  The proof of Stacks 08IJ uses the canonical map

`E ⊗^L_{𝒪_Y} Rf_*𝒪_X ⟶ Rf_*Lf^*E`

adjoint to `Lf^*(E ⊗^L Rf_*𝒪_X) ≅ Lf^*E ⊗^L Lf^*Rf_*𝒪_X ⟶ Lf^*E ⊗^L 𝒪_X = Lf^*E`, built from
the identification of Stacks 07A4, the counit of `Lf^* ⊣ Rf_*` in the second factor and the unit
law of `⊗^L`.  For affine `f` the source is `E ⊗^L f_*𝒪_X`, by Stacks 073H.

## References

* [Stacks Project, Tag 08IJ](https://stacks.math.columbia.edu/tag/08IJ)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)
open scoped CategoryTheory.Prod

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The structure sheaf of an algebraic space, placed in degree `0` of its derived category. -/
abbrev structureDerived (X : AlgebraicSpaces B S hS) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X))

end AlgebraicGeometry.Space

end
