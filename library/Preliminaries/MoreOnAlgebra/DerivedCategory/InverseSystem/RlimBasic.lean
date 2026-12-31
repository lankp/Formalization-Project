/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/RlimBasic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The limit and its derived functor for inverse systems of abelian groups

Let `A` be an inverse system of abelian groups indexed by `ℕ`, with the maps `f_n : A_{n+1} ⟶ A_n`.
Its limit and `R¹lim A` are the kernel and the cokernel of the endomorphism `(x_n) ↦ (x_n -
f_n(x_{n+1}))` of the product.

## Main definitions

* `Rlim.InvSystemAb`: inverse systems of abelian groups.
* `Rlim.product`, `Rlim.shift`, `Rlim.delta`: the product, its shift, and `1 - shift`.
* `Rlim.limitToProduct`: the map from the limit to the product.
* `Rlim.firstDerivedLimit`: the cokernel of `1 - shift`.

## Main results

* `Rlim.limit_kernel_iso`: the limit is the kernel of `1 - shift`.

## References

* [Stacks Project, Tag 07KW](https://stacks.math.columbia.edu/tag/07KW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace Rlim

universe u

/-- The inverse systems of abelian groups indexed by `ℕ`. -/
abbrev InvSystemAb := ℕᵒᵖ ⥤ Ab.{u}

/-- The product of the terms of an inverse system. It is an abbreviation, since it is composed with
the projections of Mathlib's product. -/
abbrev product (A : InvSystemAb.{u}) : Ab.{u} :=
  ∏ᶜ fun n : ℕ ↦ A.obj (Opposite.op n)

/-- The endomorphism `(x_n) ↦ (f_n(x_{n+1}))` of the product. -/
def shift (A : InvSystemAb.{u}) : product A ⟶ product A :=
  Pi.lift fun n ↦
    Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) (n + 1) ≫
      A.map (homOfLE (Nat.le_succ n)).op

/-- The endomorphism `1 - shift` of the product. -/
def delta (A : InvSystemAb.{u}) : product A ⟶ product A :=
  𝟙 (product A) - shift A

/-- The map from the limit to the product. -/
def limitToProduct (A : InvSystemAb.{u}) : limit A ⟶ product A :=
  Pi.lift fun n ↦ limit.π A (Opposite.op n)

/-- The first derived limit, as the cokernel of `1 - shift`. -/
def firstDerivedLimit (A : InvSystemAb.{u}) : Ab.{u} :=
  cokernel (delta A)

/-- The components of `1 - shift` are `π_n - π_{n+1} ≫ f_n`. -/
theorem delta_comp_π (A : InvSystemAb.{u}) (n : ℕ) :
    delta A ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n =
      Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n -
        Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) (n + 1) ≫
          A.map (homOfLE (Nat.le_succ n)).op := by
  dsimp only [delta, shift, product]
  change (𝟙 (∏ᶜ fun n : ℕ ↦ A.obj (Opposite.op n)) -
      Pi.lift fun n ↦ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) (n + 1) ≫
        A.map (homOfLE (Nat.le_succ n)).op) ≫
      Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n = _
  rw [Preadditive.sub_comp, Category.id_comp, Pi.lift_comp_π]

/-- The endomorphism `1 - shift` as the morphism with the components `π_n - π_{n+1} ≫ f_n`. -/
theorem delta_eq_lift (A : InvSystemAb.{u}) :
    delta A = Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n -
        Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) (n + 1) ≫
          A.map (homOfLE (Nat.le_succ n)).op :=
  Pi.hom_ext _ _ fun n ↦ by rw [delta_comp_π, Pi.lift_comp_π]

/-- The components of the map from the limit to the product are the projections of the limit. -/
@[simp]
theorem limitToProduct_comp_π (A : InvSystemAb.{u}) (n : ℕ) :
    limitToProduct A ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n = limit.π A (Opposite.op n) :=
  Pi.lift_comp_π _ n

/-- The map from the limit to the product is a monomorphism. -/
theorem limitToProduct_mono (A : InvSystemAb.{u}) : Mono (limitToProduct A) where
  right_cancellation {X} f g h := limit.hom_ext fun j ↦ by
    simpa only [Category.assoc, limitToProduct_comp_π, op_unop] using
      congrArg (· ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) j.unop) h

attribute [local instance] limitToProduct_mono

/-- The composite of the map from the limit to the product with `1 - shift` is zero. -/
theorem limitToProduct_comp_delta (A : InvSystemAb.{u}) :
    limitToProduct A ≫ delta A = 0 := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  rw [Category.assoc, delta_comp_π, Preadditive.comp_sub, limitToProduct_comp_π,
    ← Category.assoc, limitToProduct_comp_π, limit.w, sub_self, zero_comp]

/-- The limit is isomorphic to the kernel of `1 - shift`, compatibly with the maps to the product.
-/
theorem exists_limit_iso_kernel_delta (A : InvSystemAb.{u}) :
    ∃ e : limit A ≅ kernel (delta A), e.hom ≫ kernel.ι (delta A) = limitToProduct A := by
  have hπ (n : ℕ) : kernel.ι (delta A) ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n =
      kernel.ι (delta A) ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) (n + 1) ≫
        A.map (homOfLE (Nat.le_succ n)).op := by
    have h := congrArg (fun f ↦ f ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n)
      (kernel.condition (delta A))
    simpa only [Category.assoc, delta_eq_lift, Pi.lift_comp_π, Preadditive.comp_sub,
      zero_comp, sub_eq_zero] using h
  let c : Cone A :=
    ⟨kernel (delta A), NatTrans.ofOpSequence
      (fun n ↦ kernel.ι (delta A) ≫ Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n)
      (by
        intro n
        simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Category.assoc] using hπ n)⟩
  let j := limit.lift A c
  have hj : j ≫ limitToProduct A = kernel.ι (delta A) := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    simp [j, c]
  refine ⟨⟨kernel.lift (delta A) (limitToProduct A) (limitToProduct_comp_delta A), j, ?_, ?_⟩,
    kernel.lift_ι _ _ _⟩
  · rw [← cancel_mono (limitToProduct A), Category.assoc, hj, Category.id_comp, kernel.lift_ι]
  · rw [← cancel_mono (kernel.ι (delta A)), Category.assoc, Category.id_comp, kernel.lift_ι, hj]

/-- The limit is isomorphic to the kernel of `1 - shift`, compatibly with the projections. -/
theorem limit_kernel_iso (A : InvSystemAb.{u}) :
    ∃ e : limit A ≅ kernel (delta A),
      ∀ n : ℕ, e.hom ≫ kernel.ι (delta A) ≫
        Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n =
          limit.π A (Opposite.op n) := by
  obtain ⟨e, he⟩ := exists_limit_iso_kernel_delta A
  exact ⟨e, fun n ↦ by rw [← Category.assoc, he, limitToProduct_comp_π]⟩

end Rlim
