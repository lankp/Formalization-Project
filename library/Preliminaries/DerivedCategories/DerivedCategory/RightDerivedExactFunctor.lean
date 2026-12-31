/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedExactFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# The higher right derived functors of an exact functor vanish

## Main results

* `CategoryTheory.Functor.isZero_rightDerived_of_exact`: `Rⁿ F (X) = 0` for `n > 0` and `F` exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasInjectiveResolutions A]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For an exact functor `F` of abelian categories, `Rⁿ F (X) = 0` for all `n > 0`. -/
theorem isZero_rightDerived_of_exact (X : A) (n : ℕ) (hn : 0 < n) :
    IsZero ((F.rightDerived n).obj X) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let I := injectiveResolution X
  have hExact : I.cocomplex.ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff' I.cocomplex n (n + 1) (n + 2) (by simp) (by simp)).2
      (I.exact_succ n)
  exact ((F.map_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp hExact)).of_iso
    ((I.cocomplex.sc (n + 1)).mapHomologyIso F)).of_iso (I.isoRightDerivedObj F (n + 1))

end CategoryTheory.Functor

end
