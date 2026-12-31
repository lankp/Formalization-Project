/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Preliminaries.DifferentialGradedAlgebra.Abelian.Basic

/-!
# Left actions on a complex and endomorphism algebras

Let `A` be a differential graded `R`-algebra and `M` a cochain complex of `R`-modules. A left action
of `A` on `M` consists of `R`-linear maps from `A^n` to the cochains `M → M` of degree `n`,
compatible with the units, products and differentials. An endomorphism differential graded algebra
of `M` is a differential graded algebra whose part of degree `n` is the module of cochains `M → M`
of degree `n`, with composition as multiplication.

## Main definitions

* `DifferentialGradedAlgebra.LeftAction`: a left action on a complex
* `CochainComplex.EndomorphismDGA`: an endomorphism differential graded algebra

## References

* [Stacks Project, Tag 0FQ3](https://stacks.math.columbia.edu/tag/0FQ3)
-/

@[expose] public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

universe u v

variable {R : Type u} [CommRing R]

namespace DifferentialGradedAlgebra

/-- A left action of `A` on a cochain complex `M`: `R`-linear maps `A^n → Cochain M M n` that send
the unit to the identity, products to composites and the differential of `A` to that of cochains. -/
structure LeftAction (A : DifferentialGradedAlgebra.{u, v} R)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) where
  /-- The action of the degree-`n` part of `A` by degree-`n` cochains. -/
  action (n : ℤ) : A.grading n →ₗ[R] Cochain M M n
  /-- The unit of `A` acts as the identity. -/
  map_one : action 0 ⟨1, SetLike.one_mem_graded A.grading⟩ = Cochain.ofHom (𝟙 M)
  /-- A product of homogeneous elements acts as the composite of their actions. -/
  map_mul (n m : ℤ) (a : A.grading n) (b : A.grading m) :
    action (n + m) ⟨(a : A.A) * (b : A.A), SetLike.mul_mem_graded a.property b.property⟩ =
      (action m b).comp (action n a) (by lia)
  /-- The differential of `A` acts by the graded commutator differential on cochains. -/
  map_d (n : ℤ) (a : A.grading n) :
    action (n + 1) ⟨A.d a, A.d_mem n a a.property⟩ = δ n (n + 1) (action n a)

end DifferentialGradedAlgebra

namespace CochainComplex

/-- An endomorphism differential graded algebra of `M`: a differential graded algebra with
isomorphisms from its part of degree `n` to `Cochain M M n`, compatible with units, products and
differentials. -/
structure EndomorphismDGA (M : CochainComplex (ModuleCat.{u} R) ℤ) where
  /-- The underlying differential graded algebra. -/
  algebra : DifferentialGradedAlgebra.{u, u} R
  /-- The identification of the degree-`n` part with the degree-`n` cochains `M → M`. -/
  cochainEquiv (n : ℤ) : algebra.grading n ≃ₗ[R] Cochain M M n
  /-- The unit corresponds to the identity cochain. -/
  map_one : cochainEquiv 0 ⟨1, SetLike.one_mem_graded algebra.grading⟩ = Cochain.ofHom (𝟙 M)
  /-- Multiplication corresponds to composition of cochains. -/
  map_mul (n m : ℤ) (a : algebra.grading n) (b : algebra.grading m) :
    cochainEquiv (n + m)
        ⟨(a : algebra.A) * (b : algebra.A), SetLike.mul_mem_graded a.property b.property⟩ =
      (cochainEquiv m b).comp (cochainEquiv n a) (by lia)
  /-- The differential corresponds to the graded commutator differential on cochains. -/
  map_d (n : ℤ) (a : algebra.grading n) :
    cochainEquiv (n + 1) ⟨algebra.d a, algebra.d_mem n a a.property⟩ =
      δ n (n + 1) (cochainEquiv n a)

end CochainComplex
