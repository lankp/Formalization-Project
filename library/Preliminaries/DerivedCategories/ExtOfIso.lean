/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Extensions and morphisms between isomorphic objects of the derived category

## Main definitions

* `CategoryTheory.Abelian.Ext.linearEquivOfIso`: a description of
  $\operatorname{Hom}_{D(C)}(P, Q[n])$, for $P$ and $Q$ isomorphic to objects $X$ and $Y$ of $C$ in
  degree zero, is one of $\operatorname{Ext}^n_C(X, Y)$.
-/

@[expose] public section

open CategoryTheory

universe w w' v u

namespace CategoryTheory.Abelian.Ext

variable {R A : Type*} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasExt.{w} C] [HasDerivedCategory.{w'} C] [AddCommGroup A] [Module R A] {X Y : C}
  {P Q : DerivedCategory C} {n : ℕ}

/-- Let $P$ and $Q$ in $D(C)$ be isomorphic to objects $X$ and $Y$ of $C$ in degree zero.  A linear
isomorphism of $A$ with $\operatorname{Hom}_{D(C)}(P, Q[n])$ gives one with
$\operatorname{Ext}^n_C(X, Y)$. -/
noncomputable def linearEquivOfIso (ι : P ≅ (DerivedCategory.singleFunctor C 0).obj X)
    (κ : Q ≅ (DerivedCategory.singleFunctor C 0).obj Y) (e : A ≃ₗ[R] (P ⟶ Q⟦(n : ℤ)⟧)) :
    A ≃ₗ[R] Ext X Y n :=
  e.trans ((Linear.homCongr R ι ((shiftFunctor _ (n : ℤ)).mapIso κ)).trans
    (homLinearEquiv (R := R) (X := X) (Y := Y) (n := n)).symm)

/-- The morphism $X \to Y[n]$ of the class which `linearEquivOfIso` attaches to an element. -/
theorem linearEquivOfIso_hom (ι : P ≅ (DerivedCategory.singleFunctor C 0).obj X)
    (κ : Q ≅ (DerivedCategory.singleFunctor C 0).obj Y) (e : A ≃ₗ[R] (P ⟶ Q⟦(n : ℤ)⟧)) (a : A) :
    (linearEquivOfIso ι κ e a).hom = ι.inv ≫ e a ≫ κ.hom⟦(n : ℤ)⟧' :=
  ((homLinearEquiv (R := R) (X := X) (Y := Y) (n := n)).apply_symm_apply
    (Linear.homCongr R ι ((shiftFunctor _ (n : ℤ)).mapIso κ) (e a))).trans
      ((Linear.homCongr_apply R ι _ _).trans (Category.assoc _ _ _))

end CategoryTheory.Abelian.Ext
