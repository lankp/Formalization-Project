/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/PrincipalOpens/GeometricBranches.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Geometric branches and irreducible components

The number of (geometric) branches of a scheme at a point is the sum of the numbers of
(geometric) branches of its irreducible components through that point, each taken with its
reduced induced scheme structure. Both readings of the parenthetical are proved: the
geometric count, whose branches are the minimal primes of a strict henselization, and the
ordinary count, whose branches are the minimal primes of a henselization.

## References

* [Stacks Project, Tag 0E20](https://stacks.math.columbia.edu/tag/0E20)
-/

@[expose] public noncomputable section

open IsLocalRing

universe u v

namespace AlgebraicGeometry

/-- A separable closure stays one along compatible isomorphisms of the base field and of the
closure. -/
theorem isSepClosure_of_equiv_equiv
    {K L M N : Type*} [Field K] [Field L] [Field M] [Field N]
    [Algebra K L] [Algebra M N] [IsSepClosure K L]
    (e : K ≃+* M) (f : L ≃+* N)
    (h : (algebraMap M N).comp e.toRingHom =
      f.toRingHom.comp (algebraMap K L)) : IsSepClosure M N := by
  have : IsSepClosed L := IsSepClosure.sep_closed K
  have : IsSepClosed N := by
    let : Algebra L N := f.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic L N := ⟨fun x ↦
      (show x = algebraMap L N (f.symm x) by simp [RingHom.algebraMap_toAlgebra]) ▸
        isAlgebraic_algebraMap (f.symm x)⟩
    exact Algebra.IsAlgebraic.isSepClosed (F := L) (E := N)
  exact ⟨this, Algebra.IsSeparable.of_equiv_equiv e f h⟩

end AlgebraicGeometry
