/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernClassDerived/TwistByInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.Pullback
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The twist of an object of the derived category by a module

Let `X` be a scheme and `ℒ` an `𝒪_X`-module. The twist of `E` in `D(𝒪_X)` is the derived tensor
product `E ⊗^L ℒ[0]`, and the twist of a complex is taken in each degree.

## Main definitions

* `DCAG.Chow.singleZero`: the complex `ℒ[0]`: the `𝒪_X`-module `ℒ` placed in degree zero.
* `DCAG.Chow.derivedTwist`: the twist of an object of `D(𝒪_X)` by an `𝒪_X`-module: the derived
  tensor product `E ⊗^L_{𝒪_X} ℒ[0]`.
* `DCAG.Chow.twistFunctor`: tensoring on the right with a fixed `𝒪_X`-module, `M ↦ M ⊗_{𝒪_X} ℒ`.
* `DCAG.Chow.twistComplex`: the termwise twist of a complex: the complex `n ↦ P^n ⊗_{𝒪_X} ℒ`, with
  the differentials `d ⊗ 1`.

## Main results

* `DCAG.Chow.isFlat_of_isInvertible`: an invertible module on a scheme is flat: its stalks are
  invertible modules over the local rings.

## References

* [Stacks Project, Tag 0FAF](https://stacks.math.columbia.edu/tag/0FAF)
* [Stacks Project, Tag 0F9E](https://stacks.math.columbia.edu/tag/0F9E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor canonicalDerivedTensorProduct)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace DCAG.Chow

-- The standard model of the derived category is the one `DCAG.Chow.EnvelopePresentation` and
-- the derived pullback are stated at; the priority beats the locally small model, which is a
-- global instance.
attribute [local instance 10000] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing DCAG.KFlat.modulePullback

section Twist

variable {X : Scheme.{u}}

/-- The complex `ℒ[0]`: the `𝒪_X`-module `ℒ` placed in degree zero. -/
abbrev singleZero (L : X.Modules) : CochainComplex X.Modules ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L

/-- The twist of an object of `D(𝒪_X)` by an `𝒪_X`-module: the derived tensor product
`E ⊗^L_{𝒪_X} ℒ[0]`. -/
def derivedTwist (E : DerivedCategory X.Modules) (L : X.Modules) : DerivedCategory X.Modules :=
  ((derivedTensorProductFunctor X.sheaf).obj E).obj (DerivedCategory.Q.obj (singleZero L))

/-- Tensoring on the right with a fixed `𝒪_X`-module, `M ↦ M ⊗_{𝒪_X} ℒ`. -/
def twistFunctor (L : X.Modules) : X.Modules ⥤ X.Modules :=
  (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj L

/-- Tensoring on the right with a fixed module is additive. -/
instance (L : X.Modules) : (twistFunctor L).Additive :=
  RingedSpace.KFlatDerivedPullback.sheafTensor_flip_additive X.toRingedSpace L

/-- The termwise twist of a complex: the complex `n ↦ P^n ⊗_{𝒪_X} ℒ`, with the differentials
`d ⊗ 1`. -/
def twistComplex (P : CochainComplex X.Modules ℤ) (L : X.Modules) : CochainComplex X.Modules ℤ :=
  ((twistFunctor L).mapHomologicalComplex (ComplexShape.up ℤ)).obj P

end Twist

section Invertible

variable {X : Scheme.{u}}

/-- An invertible module on a scheme is flat: its stalks are invertible modules over the local
rings. -/
theorem isFlat_of_isInvertible (L : X.Modules)
    [h : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) L :=
  DCAG.SheafOfModules.isFlat_of_isInvertible (X := X.toRingedSpace) L h

end Invertible

end DCAG.Chow
