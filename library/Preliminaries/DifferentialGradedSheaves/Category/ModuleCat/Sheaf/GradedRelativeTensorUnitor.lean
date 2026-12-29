/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedRelativeTensorUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.CategoryTheory.GradedObject

/-!
# The unit isomorphism of the relative tensor product of graded modules

Let `O` be a sheaf of commutative rings on a site and let `A` be a sheaf of graded `O`-algebras.
Regarding `A` as a right graded module over itself, the relative tensor product `A ⊗_A N` with a
left graded `A`-module `N` is `N`: this file constructs that isomorphism, degree by degree, and
draws the consequence that `A` is flat as a right graded module over itself.

## Main definitions

* `SheafOfModules.GradedModule.regularModule` regards a sheaf of graded algebras as a right
  graded module over itself.
* `SheafOfModules.RelativeTensor.unitorIso` is **the unit isomorphism** `A ⊗_A N ≅ N` in
  degree `n`.

## Implementation notes

The unitor is stated degreewise, as an isomorphism `A ⊗_A N ≅ N` of sheaves of modules in each
degree `n` rather than as a single isomorphism in a category of graded modules. This is forced by
the construction: `SheafOfModules.RelativeTensor.gradedTensor` produces one sheaf of modules per
degree and there is no category of graded modules over `A` in which `A ⊗_A N` is an object — the
functor `SheafOfModules.RelativeTensor.gradedTensorFunctor` lands in `GradedObject ℤ` of sheaves
of modules, not in left graded modules, because the left action on `P ⊗_A N` is not part of this
development.

The cast burden of a degreewise statement is confined to one place. A balanced bilinear family of
total degree `n` must take values in a single sheaf of modules, while `ay` lives in degree
`p + q` for `a` of degree `p` and `y` of degree `q`; the two agree only propositionally. So
`SheafOfModules.RelativeTensor.unitorBilinear` transports the action along the defining equality
of a `SheafOfModules.TensorIndex`, and
`SheafOfModules.RelativeTensor.unitorBilinear_app` removes the transport by substituting that
equality. Every later proof destructures the index and substitutes, after which no cast remains;
the three lemmas of the `GradedCast` section below are what make the substituted form meet the
`HEq`s in which `SheafOfModules.LeftGradedModule` records associativity and unitality.

## References

* [Stacks Project, Tag 0FR2](https://stacks.math.columbia.edu/tag/0FR2)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

open scoped TensorProduct

universe t m v u

namespace SheafOfModules

section GradedCast

variable {ι : Type*} {Y : ι → Type*}

/-- A transport commutes with a family of maps indexed by the same index type. -/
theorem gradedCast_dependent {Z : ι → Type*} (g : ∀ k, Y k → Z k) {i j : ι} (h : i = j)
    (y : Y i) : g j (gradedCast Y h y) = gradedCast Z h (g i y) := by
  subst h
  rfl

end GradedCast

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace GradedModule

/-- A sheaf of graded algebras, acting on itself on the right. This is the graded counterpart of
`SheafOfModules.DifferentialGradedModule.regularModule`. -/
@[stacks 0FQZ "a sheaf of graded algebras as a right graded module over itself"]
def regularModule (A : GradedAlgebra.{t, m} R) : GradedModule.{t, m, m} A where
  piece := A.piece
  smul n i U := (A.mul n i).app U
  smul_smul_left n i U r x y := (A.mul n i).map_smul_left U r x y
  smul_smul_right n i U r x y := (A.mul n i).map_smul_right U r x y
  smul_naturality n i _U _V f x y := (A.mul n i).naturality f x y
  smul_mul n i j U x y z := A.mul_assoc n i j U x y z
  smul_one n U x := A.mul_one n U x

/-- The piece of degree `n` of the regular module of `A` is the piece of degree `n` of `A`. -/
@[simp]
theorem regularModule_piece (A : GradedAlgebra.{t, m} R) (n : ℤ) :
    (regularModule A).piece n = A.piece n := rfl

/-- The action of the regular module of `A` is the multiplication of `A`. -/
@[simp]
theorem regularModule_smul (A : GradedAlgebra.{t, m} R) (n i : ℤ) (U : Cᵒᵖ) :
    (regularModule A).smul n i U = (A.mul n i).app U := rfl

end GradedModule

end SheafOfModules
