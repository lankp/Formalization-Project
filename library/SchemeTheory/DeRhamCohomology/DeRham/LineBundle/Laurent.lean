/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/Laurent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.ModulesOnSites.Sheaf.LaurentAlgebra
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerQuasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Pullback
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.Schemes.AffinePreimageGluing
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Laurent algebra of a line bundle

Let `f : X ⟶ S` be a morphism of schemes and `L` an invertible `𝒪_X`-module. The total space of
`L` is the relative spectrum of `Sym(L) = ⨁_{n ≥ 0} L^{⊗ n}`, and its punctured version is
expected to be the relative spectrum of the **Laurent algebra** `⨁_{n ∈ ℤ} L^{⊗ n}`, which
inverts the degree-one generator. This file constructs that algebra for a line bundle, as a
sheaf of graded algebras and as a sheaf of commutative `𝒪_X`-algebras, and identifies the module
underlying the latter with the direct sum of the integer tensor powers.

The symmetric algebra vanishes in negative degrees, and the degree-zero augmentation and the
identification of the underlying module with the coproduct over the *nonnegative* degrees both
rest on that vanishing. Neither applies to the Laurent algebra, so the identification of the
underlying module is redone here over all of `ℤ`, where it is in fact shorter: the passage
through `DCAG.directSumNatToInt` disappears.

## Main definitions

* `DCAG.LineBundle.Situation.laurentAlgebra`: **the Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of the
  line bundle**, as a sheaf of graded algebras over the structure sheaf.

## Main results

* `DCAG.LineBundle.Situation.laurentAlgebra_mul_comm`: homogeneous multiplication in the
  Laurent algebra of the line bundle commutes, which is what makes its ungraded realization a
  sheaf of commutative rings.
* `DCAG.LineBundle.Situation.isQuasicoherent_laurentAlgebra_piece`: **every integer tensor
  power of the line bundle is quasi-coherent**, being invertible.

## Implementation notes

Two invertibility predicates for a sheaf of modules are in use, and a `Situation` carries the
`AlgebraicGeometry` one while the tensor powers of Tag 01CU are indexed by the `DCAG` one. The
transfer `DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry` is registered here as an
instance *for the line bundle of a situation only*: a general instance in that direction would
pair with the converse one and make instance search cycle between the two classes, which is why
`Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare` registers neither.

`DCAG.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence` is an instance that
instance search does not find: the functor it concludes about is the native tensor bifunctor
`DCAG.SheafOfModules.Tensor.sheafTensor`, flipped and evaluated at the module, and the sheaf
condition packed into its structure-sheaf argument is not recoverable from the goal by
unification. It is applied by hand to produce the instance the tensor powers are indexed by.

The comparison with the symmetric algebra is obtained from the universal property
`SheafOfModules.GradedAlgebra.IsSymmetricAlgebra`, so no degreewise formula is needed: the
degree-one generator is the inverse of the comparison of the first tensor power with `L`, and
the side condition is the commutativity of the coherent multiplication in degrees `(1, 1)`,
where the two sides already lie in the same homogeneous piece.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
* [Stacks Project, Tag 0FUH](https://stacks.math.columbia.edu/tag/0FUH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.LineBundle

open DCAG.SheafOfModules DCAG.SheafOfModules.TensorPower

variable (D : Situation.{u})

/-- The line bundle of a situation is invertible in the spelling the tensor powers of Tag 01CU
are indexed by. -/
instance Situation.isInvertible_stacks :
    DCAG.SheafOfModules.IsInvertible D.X.sheaf.obj D.X.ringCatSheaf.property D.L :=
  DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ D.invertible

/-- Tensoring by the line bundle of a situation is an autoequivalence of its sheaves of modules,
which is the datum the integer tensor powers are indexed by. -/
instance Situation.isEquivalence_tensorRightFunctor :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨D.X.sheaf.obj, Presheaf.isSheaf_of_isSheaf_comp _ D.X.sheaf.obj
        (forget₂ CommRingCat RingCat) D.X.ringCatSheaf.property⟩).flip.obj D.L).IsEquivalence :=
  DCAG.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence _ _ _

/-- **The `n`th integer tensor power `L^{⊗ n}` of the line bundle of a situation**, for
`n : ℤ`. -/
def Situation.tensorPower (n : ℤ) : D.X.Modules :=
  DCAG.SheafOfModules.TensorPower.tensorPower D.X.sheaf.obj D.X.ringCatSheaf.property D.L n

/-- **Every integer tensor power of the line bundle of a situation is invertible.** -/
instance Situation.isInvertible_tensorPower (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible D.X.sheaf.obj D.X.ringCatSheaf.property
      (D.tensorPower n) :=
  DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower D.X.sheaf.obj
      D.X.ringCatSheaf.property D.L n)

/-- **Every integer tensor power of the line bundle of a situation is quasi-coherent**, being
invertible. -/
instance Situation.isQuasicoherent_tensorPower (n : ℤ) : (D.tensorPower n).IsQuasicoherent :=
  DCAG.Divisors.isQuasicoherent_of_isInvertible (X := D.X) (D.tensorPower n)

/-- **The Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of the line bundle**, as a sheaf of graded algebras
over the structure sheaf. Its homogeneous piece in degree `n` is the `n`th integer tensor power
of `L`, and its multiplication is the coherent multiplication of Tag 01CU. -/
def Situation.laurentAlgebra : SheafOfModules.GradedAlgebra.{u, u} D.X.ringCatSheaf :=
  DCAG.SheafOfModules.TensorPower.laurentAlgebra D.X.sheaf.obj D.X.ringCatSheaf.property D.L

@[simp]
theorem Situation.laurentAlgebra_piece (n : ℤ) :
    D.laurentAlgebra.piece n = D.tensorPower n :=
  rfl

/-- **Homogeneous multiplication in the Laurent algebra of the line bundle commutes**, in every
pair of degrees. This is what makes its ungraded realization a sheaf of commutative rings. -/
theorem Situation.laurentAlgebra_mul_comm (i j : ℤ) (U : (Opens D.X)ᵒᵖ)
    (x : (D.laurentAlgebra.piece i).val.obj U) (y : (D.laurentAlgebra.piece j).val.obj U) :
    HEq ((D.laurentAlgebra.mul i j).app U x y) ((D.laurentAlgebra.mul j i).app U y x) :=
  DCAG.SheafOfModules.TensorPower.laurentAlgebra_mul_comm D.X.sheaf.obj
    D.X.ringCatSheaf.property D.L i j U x y

/-- **The line bundle of a situation is locally trivial**: its stalks are local rings, so the
opens on which a nonvanishing section generates it cover the scheme. -/
@[ega "IV 21.13.16" "partial"]
instance Situation.isLocallyTrivial : DCAG.SheafOfModules.Invertible.IsLocallyTrivial D.L := by
  have : DCAG.SheafOfModules.IsInvertible D.X.toRingedSpace.presheaf
      (structureSheafRing
        D.X.toRingedSpace).property D.L :=
    D.isInvertible_stacks
  exact DCAG.SheafOfModules.Invertible.isLocallyTrivial_of_isInvertible
    (X := D.X.toRingedSpace) D.L

/-- **The direct sum `⨁_{n ∈ ℤ} L^{⊗ n}` of the integer tensor powers of the line bundle is
quasi-coherent**: an open trivializing `L` trivializes every tensor power of `L` at once, which
is the uniformity of the covering family that Tag 01CL requires. -/
instance Situation.isQuasicoherent_coprod_tensorPower :
    (∐ fun n : ℤ => D.tensorPower n).IsQuasicoherent := by
  have : DCAG.SheafOfModules.Invertible.IsLocallyTrivial
      (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf D.X.sheaf.obj
        D.X.ringCatSheaf.property) D.L :=
    D.isLocallyTrivial
  exact DCAG.SheafOfModules.TensorPower.isQuasicoherent_coprod_tensorPower D.X.sheaf.obj
    D.X.ringCatSheaf.property D.L

end DCAG.LineBundle

end
