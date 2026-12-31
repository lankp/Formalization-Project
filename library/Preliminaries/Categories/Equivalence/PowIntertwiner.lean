/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Equivalence/PowIntertwiner.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# A functor that intertwines two autoequivalences intertwines their integer powers

Let `e` and `e'` be autoequivalences of `A` and `B`, and `R : A ⥤ B` a functor with
`R (e M) ≅ e' (R M)` for every object `M`. Then `R ((e ^ n) M) ≅ (e' ^ n) (R M)` for every integer
`n`. -/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace DCAG.Equivalence

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- If `R` carries `e` to `e'` on objects, it carries the inverse of `e` to the inverse of `e'`. -/
noncomputable def inverseIntertwineObj (e : A ≌ A) (e' : B ≌ B) (R : A ⥤ B)
    (α : ∀ M : A, R.obj (e.functor.obj M) ≅ e'.functor.obj (R.obj M)) (N : A) :
    R.obj (e.inverse.obj N) ≅ e'.inverse.obj (R.obj N) :=
  e'.unitIso.app (R.obj (e.inverse.obj N)) ≪≫
    e'.inverse.mapIso ((α (e.inverse.obj N)).symm ≪≫ R.mapIso (e.counitIso.app N))

/-- If `R` carries `e` to `e'` on objects, it carries their powers with natural exponents to each
other. -/
noncomputable def powNatIntertwineObj (e : A ≌ A) (e' : B ≌ B) (R : A ⥤ B)
    (α : ∀ M : A, R.obj (e.functor.obj M) ≅ e'.functor.obj (R.obj M)) :
    (n : ℕ) → (M : A) →
      R.obj ((e.powNat n).functor.obj M) ≅ (e'.powNat n).functor.obj (R.obj M)
  | 0, M => Iso.refl (R.obj M)
  | 1, M => α M
  | n + 2, M =>
      powNatIntertwineObj e e' R α (n + 1) (e.functor.obj M) ≪≫
        (e'.powNat (n + 1)).functor.mapIso (α M)

/-- If `R` carries `e` to `e'` on objects, it carries their integer powers to each other. -/
noncomputable def powIntertwineObj (e : A ≌ A) (e' : B ≌ B) (R : A ⥤ B)
    (α : ∀ M : A, R.obj (e.functor.obj M) ≅ e'.functor.obj (R.obj M)) :
    (n : ℤ) → (M : A) →
      R.obj ((e ^ n).functor.obj M) ≅ (e' ^ n).functor.obj (R.obj M)
  | Int.ofNat n, M => powNatIntertwineObj e e' R α n M
  | Int.negSucc n, M =>
      powNatIntertwineObj e.symm e'.symm R
        (fun N ↦ inverseIntertwineObj e e' R α N) (n + 1) M

end DCAG.Equivalence
