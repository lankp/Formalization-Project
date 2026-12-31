/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Perfect objects of the derived category of a ring

## Main definitions

* `DCAG.Perfect.IsPerfect`: an object of `D(R)` is represented by a bounded complex of finite
  projective modules.
* `DCAG.Perfect.IsPerfectModule`: a module is perfect if it is, placed in degree `0`.

## References

* [Stacks Project, Tag 0657](https://stacks.math.columbia.edu/tag/0657)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace DCAG.Perfect

/-- An object of `D(R)` is *perfect* if it is isomorphic to a bounded complex of finite projective
modules. -/
@[stacks 0657 "(1)", sga "6 I 4.8" "affine (ring) case", sga "6 II 2.2.1" "affine case, perfect"]
def IsPerfect {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  ∃ (P : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ),
    P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i : ℤ, Module.Finite R (P.X i)) ∧
      (∀ i : ℤ, Module.Projective R (P.X i)) ∧
      Nonempty (K ≅ DerivedCategory.Q.obj P)

/-- A module is *perfect* if it is a perfect object of `D(R)`, placed in degree `0`. -/
@[stacks 0657 "(2)",
  sga "6 I 4.8" "affine case, module",
  sga "6 II 2.2.1" "affine, degree-0 module"]
def IsPerfectModule {R : Type u} [Ring R]
    (M : Type v) [AddCommGroup M] [Module R M]
    [HasDerivedCategory.{w} (ModuleCat.{v} R)] : Prop :=
  IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R M))

end DCAG.Perfect
