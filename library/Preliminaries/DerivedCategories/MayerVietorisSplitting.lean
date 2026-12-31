/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MayerVietorisSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Mayer–Vietoris short complexes that split

A Mayer–Vietoris short complex is a short complex `M ⟶ N ⊞ V ⟶ A` with the morphisms `(a, -b)` and
`(g, d)`, in a preadditive category with binary biproducts.

## Main definitions

* `CategoryTheory.ShortComplex.mayerVietoris`: the Mayer–Vietoris short complex.
* `CategoryTheory.ShortComplex.mayerVietorisSplittingOfIsIso`: its splitting if `b` and `g` are
  isomorphisms.
* `CategoryTheory.ShortComplex.mayerVietorisSplittingOfIsZero`: its splitting if `M` and `N` are
  zero and `d` is an isomorphism.

## Main results

* `CategoryTheory.ShortComplex.mayerVietoris_shortExact_of_isIso`,
  `CategoryTheory.ShortComplex.mayerVietoris_shortExact_of_isZero`: in these two cases the complex
  is short exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {M N V A : C} (a : M ⟶ N) (b : M ⟶ V) (g : N ⟶ A) (d : V ⟶ A)
  (h : biprod.lift a (-b) ≫ biprod.desc g d = 0)

/-- The Mayer–Vietoris short complex `M ⟶ N ⊞ V ⟶ A` with the morphisms `(a, -b)` and `(g, d)`,
whose composite is zero. -/
def mayerVietoris : ShortComplex C :=
  ShortComplex.mk (biprod.lift a (-b)) (biprod.desc g d) h

/-- The square of the four morphisms of a Mayer–Vietoris short complex commutes: `a ≫ g = b ≫ d`. -/
theorem comp_eq_comp_of_mayerVietoris
    (h₀ : biprod.lift a (-b) ≫ biprod.desc g d = 0) : a ≫ g = b ≫ d := by
  rwa [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero] at h₀

/-- A Mayer–Vietoris short complex splits if `b : M ⟶ V` and `g : N ⟶ A` are isomorphisms. -/
def mayerVietorisSplittingOfIsIso [IsIso b] [IsIso g] :
    (mayerVietoris a b g d h).Splitting where
  r := (-(biprod.snd ≫ inv b) : N ⊞ V ⟶ M)
  s := (inv g ≫ biprod.inl : A ⟶ N ⊞ V)
  f_r := by simp [mayerVietoris]
  s_g := by simp [mayerVietoris]
  id := by
    have hab : a ≫ g = b ≫ d := comp_eq_comp_of_mayerVietoris a b g d h
    have key : inv b ≫ a = d ≫ inv g := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, ← hab, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    have hid : (-(biprod.snd ≫ inv b) : N ⊞ V ⟶ M) ≫ biprod.lift a (-b) +
        biprod.desc g d ≫ (inv g ≫ biprod.inl : A ⟶ N ⊞ V) = 𝟙 (N ⊞ V) := by
      ext <;> simp [key]
    exact hid

/-- A Mayer–Vietoris short complex splits if `M` and `N` are zero and `d : V ⟶ A` is an
isomorphism. -/
def mayerVietorisSplittingOfIsZero (hM : IsZero M) (hN : IsZero N) [IsIso d] :
    (mayerVietoris a b g d h).Splitting where
  r := (0 : N ⊞ V ⟶ M)
  s := (inv d ≫ biprod.inr : A ⟶ N ⊞ V)
  f_r := hM.eq_of_src _ _
  s_g := by simp [mayerVietoris]
  id := by
    have hid : (0 : N ⊞ V ⟶ M) ≫ biprod.lift a (-b) +
        biprod.desc g d ≫ (inv d ≫ biprod.inr : A ⟶ N ⊞ V) = 𝟙 (N ⊞ V) :=
      biprod.hom_ext' _ _ (hN.eq_of_src _ _) (by simp)
    exact hid

variable [HasZeroObject C]

/-- A Mayer–Vietoris short complex is short exact if `b : M ⟶ V` and `g : N ⟶ A` are
isomorphisms. -/
theorem mayerVietoris_shortExact_of_isIso [IsIso b] [IsIso g] :
    (mayerVietoris a b g d h).ShortExact :=
  (mayerVietorisSplittingOfIsIso a b g d h).shortExact

/-- A Mayer–Vietoris short complex is short exact if `M` and `N` are zero and `d : V ⟶ A` is an
isomorphism. -/
theorem mayerVietoris_shortExact_of_isZero (hM : IsZero M) (hN : IsZero N) [IsIso d] :
    (mayerVietoris a b g d h).ShortExact :=
  (mayerVietorisSplittingOfIsZero a b g d h hM hN).shortExact

end CategoryTheory.ShortComplex

end
