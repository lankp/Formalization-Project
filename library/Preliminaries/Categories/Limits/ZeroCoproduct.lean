/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Preliminaries.Categories.Limits.CoproductSingleSupport

/-!
# Additive functors on a sum with one surviving summand

Let `F` be an additive functor that preserves the coproduct of a family `f`.  Its value on
`X ⊞ ∐ f` is `F(X)` if `F` kills every member of the family, and `F(X) ⊞ F(f i₀)` if it kills
every member but `f i₀`.

## Main results

* `CategoryTheory.Functor.nonempty_obj_biprod_sigma_iso_of_isZero`: `F(X ⊞ ∐ f) ≅ F(X)` if `F`
  kills every `f i`.
* `CategoryTheory.Functor.nonempty_obj_biprod_sigma_iso_biprod`: `F(X ⊞ ∐ f) ≅ F(X) ⊞ F(f i₀)`
  if `F` kills every `f i` with `i ≠ i₀`.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] (F : C ⥤ D) [F.Additive] {ι : Type*}
  (X : C) (f : ι → C) [HasCoproduct f] [HasCoproduct fun i ↦ F.obj (f i)]
  [PreservesColimit (Discrete.functor f) F]

/-- A coproduct of zero objects is zero. -/
private lemma isZero_sigmaObj {E : Type*} [Category* E] [HasZeroMorphisms E] (g : ι → E)
    [HasCoproduct g] (hg : ∀ i, IsZero (g i)) : IsZero (∐ g) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i ↦ (hg i).eq_of_src _ _)

/-- An additive functor `F` that preserves the coproduct of `f` and kills every `f i` sends
`X ⊞ ∐ f` to `F(X)`. -/
theorem nonempty_obj_biprod_sigma_iso_of_isZero (h : ∀ i, IsZero (F.obj (f i))) :
    Nonempty (F.obj (X ⊞ ∐ f) ≅ F.obj X) :=
  have := preservesBinaryBiproduct_of_preservesBiproduct F X (∐ f)
  have h₀ : IsZero (F.obj (∐ f)) :=
    (isZero_sigmaObj _ h).of_iso (PreservesCoproduct.iso F f)
  have : IsIso (biprod.inl : F.obj X ⟶ F.obj X ⊞ F.obj (∐ f)) :=
    ⟨biprod.fst, by simp, biprod.hom_ext _ _ (by simp) (h₀.eq_of_tgt _ _)⟩
  ⟨F.mapBiprod _ _ ≪≫ (asIso biprod.inl).symm⟩

/-- An additive functor `F` that preserves the coproduct of `f` and kills every `f i` with
`i ≠ i₀` sends `X ⊞ ∐ f` to `F(X) ⊞ F(f i₀)`. -/
theorem nonempty_obj_biprod_sigma_iso_biprod [HasBinaryBiproducts D] (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → IsZero (F.obj (f i))) :
    Nonempty (F.obj (X ⊞ ∐ f) ≅ F.obj X ⊞ F.obj (f i₀)) :=
  have := preservesBinaryBiproduct_of_preservesBiproduct F X (∐ f)
  ⟨F.mapBiprod _ _ ≪≫ biprod.mapIso (Iso.refl _)
    (PreservesCoproduct.iso F f ≪≫ coprodIsoOfSingleSupport (fun i ↦ F.obj (f i)) i₀ h)⟩

end CategoryTheory.Functor
