/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/RelativeHomothety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.MoreOnAlgebra.Category.Monoidal.InternalHom
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizedExt
public import Preliminaries.MoreOnAlgebra.Dualizing.OverField
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedComposition
public import Preliminaries.MoreOnAlgebra.HomComplex.TensorHomComparison
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Tensor
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeMorEqLax.LaxIdentification
public import Preliminaries.MoreOnAlgebra.TensorComparisonChainIdentityVanishing
public import Preliminaries.MoreOnAlgebra.TensorComparisonFactors
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction

/-!
# The homothety of an object of the derived category

Let `A` be a commutative ring and `K` an object of `D(A)`. The homothety is the morphism
`A ⟶ RHom_A(K, K)` that corresponds to `A ⊗ᴸ K = K`.

## Main definitions

* `Dualizing.relativeHomothety`: the homothety for the derived Hom of
  `derivedHomAdjunctionOverRing`.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E2G](https://stacks.math.columbia.edu/tag/0E2G)
-/

@[expose] public section

open CategoryTheory

namespace Dualizing

open DCAG.DerivedHom

noncomputable section

attribute [local instance] HasDerivedCategory.standard

universe u

/-- The homothety `A ⟶ RHom_A(K, K)`. It is an abbreviation, since it is a case of
`derivedHomothety`. -/
abbrev relativeHomothety (A : Type u) [CommRing A] (K : DerivedCategory (ModuleCat.{u} A)) :
    derivedTensorUnit.{u, 0} A ⟶
      (derivedHomAdjunctionOverRing.{u, 0} A).hom.obj (Opposite.op K, K) :=
  derivedHomothety (derivedHomAdjunctionOverRing.{u, 0} A) (derivedTensorUnit.{u, 0} A)
    (derivedTensorUnitLeft.{u, 0} A) K

end

end Dualizing

end
