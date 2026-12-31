/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Preliminaries.Categories.ObjectProperty.FiniteSums
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure

/-!
# Complexes that are direct sums of shifts of their cohomology objects

Let `B` be a weak Serre class of an abelian category `A`. If every object `K` of `D^b_B(A)` is the
direct sum of its truncations `τ^{≤ a} K` and `τ^{≥ a + 1} K` for every `a`, it is a finite direct
sum of shifts of objects of `B`.

## Main results

* `DerivedCategoryB.finiteSums_shiftClosure_single`: the decomposition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DerivedCategory DerivedCategory.TStructure

universe w v u

namespace DerivedCategoryB

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : ObjectProperty A} [B.IsWeakSerreClass]

/-- The objects of the derived category isomorphic to an object of `B` placed in degree `0`. -/
def singleOf (B : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  B.map (singleFunctor A 0)

instance (B : ObjectProperty A) : (singleOf B).IsClosedUnderIsomorphisms :=
  inferInstanceAs (B.map (singleFunctor A 0)).IsClosedUnderIsomorphisms

/-- An object of the derived category lies in `singleOf B` if and only if it is isomorphic to an
object of `B` placed in degree `0`. -/
lemma singleOf_iff {B : ObjectProperty A} {K : DerivedCategory A} :
    singleOf B K ↔ ∃ F, B F ∧ Nonempty ((singleFunctor A 0).obj F ≅ K) :=
  B.prop_map_iff _ K

/-- An object of `B` placed in degree `0` lies in `singleOf B`. -/
lemma singleOf_singleFunctor_obj {B : ObjectProperty A} {F : A} (hF : B F) :
    singleOf B ((singleFunctor A 0).obj F) :=
  B.prop_map_obj _ hF

/-- An object of `D_B(A)` with cohomology in a single degree is a shift of an object of `B`. -/
theorem shiftClosure_single_of_isGE_of_isLE {K : DerivedCategory A} (hK : derivedCategoryB B K)
    (a : ℤ) [K.IsGE a] [K.IsLE a] : (singleOf B).shiftClosure ℤ K := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K a
  have hY : B Y := B.prop_of_iso ((homologyFunctor A a).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso A a).app Y) (hK a)
  exact ⟨(singleFunctor A 0).obj Y, -a,
    e ≪≫ (((singleFunctors A).shiftIso (-a) a 0 (neg_add_cancel a)).app Y).symm,
    singleOf_singleFunctor_obj hY⟩

/-- **Every object of `D^b_B(A)` is a finite direct sum of shifts of objects of `B`**, if every
object is the direct sum of its truncations in degrees `≤ a` and `≥ a + 1` for every `a`. -/
theorem finiteSums_shiftClosure_single
    (h : ∀ (K : DerivedCategory A) (a : ℤ), derivedCategoryBBounded B K →
      Nonempty (K ≅ (t.truncLE a).obj K ⊞ (t.truncGE (a + 1)).obj K))
    {K : DerivedCategory A} (hK : derivedCategoryBBounded B K) :
    ((singleOf B).shiftClosure ℤ).finiteSums K := by
  have hB := WeakSerre.isWeakSerre_of_isWeakSerreClass B
  suffices H : ∀ (n : ℕ) (a : ℤ) (K : DerivedCategory A), derivedCategoryBBounded B K →
      K.IsGE a → K.IsLE (a + n) → ((singleOf B).shiftClosure ℤ).finiteSums K by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK.1
    have hKa : K.IsGE a := (K.isGE_iff a).2 ha
    have : K.IsLE b := (K.isLE_iff b).2 hb
    exact H (b - a).toNat a K hK hKa (t.isLE_of_le K b _ (by lia))
  intro n
  induction n with
  | zero =>
    intro a K hK _ h₂
    rw [Nat.cast_zero, add_zero] at h₂
    exact .of K (shiftClosure_single_of_isGE_of_isLE hK.2 a)
  | succ n ih =>
    intro a K hK h₁ h₂
    have h₂' : t.IsLE K (a + (n + 1 : ℕ)) := h₂
    have h₁' : t.IsGE K a := h₁
    obtain ⟨e⟩ := h K a hK
    have hle : derivedCategoryBBounded B ((t.truncLE a).obj K) :=
      derivedCategoryBBounded_truncLT_obj B hB (a + 1) K hK
    have hle₁ : t.IsGE ((t.truncLE a).obj K) a :=
      inferInstanceAs (t.IsGE ((t.truncLT (a + 1)).obj K) a)
    have hle₂ : t.IsLE ((t.truncLE a).obj K) a := inferInstance
    have hge₁ : t.IsGE ((t.truncGE (a + 1)).obj K) (a + 1) := inferInstance
    have hge₂ : t.IsLE ((t.truncGE (a + 1)).obj K) (a + 1 + n) :=
      t.isLE_of_le _ (a + (n + 1 : ℕ)) _ (by push_cast; lia)
    exact .iso _ _ e.symm (.biprod _ _ (.of _ (shiftClosure_single_of_isGE_of_isLE hle.2 a))
      (ih (a + 1) _ (derivedCategoryBBounded_truncGE_obj B hB (a + 1) K hK) hge₁ hge₂))

end DerivedCategoryB
