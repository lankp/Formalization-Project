/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DimensionOne/GlueTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.DimensionOne.Intersection

/-!
# Gluing two semilocal one-dimensional domains

Let `A` and `B` be Noetherian one-dimensional semilocal subrings of a common fraction field `K` such
that the multiplication map `A ⊗[ℤ] B → K` is surjective. The spectrum of `A ⊓ B` is covered by the
open subschemes `Spec A` and `Spec B`.

## Main results

* `Subring.isOpenImmersion_specMap_inf_left`, `Subring.isOpenImmersion_specMap_inf_right`: the two
  open immersions.
* `Subring.range_specMap_inf_left_union_right`: their images cover the spectrum of `A ⊓ B`.

## References

* [Stacks Project, Tag 09N3](https://stacks.math.columbia.edu/tag/09N3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace Subring

universe u

variable {K : Type u} [Field K] (A B : Subring K)
  [IsFractionRing A K] [IsFractionRing B K]
  [IsNoetherianRing A] [IsNoetherianRing B]
  [Finite (MaximalSpectrum A)] [Finite (MaximalSpectrum B)]

/-- The surjectivity of the multiplication map `A ⊗[ℤ] B → K` is symmetric in `A` and `B`. -/
private lemma surjective_tensorProduct_lift_comm
    {K : Type*} [CommRing K] (A B : Subring K)
    (h : Function.Surjective
      (Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) :
    Function.Surjective
      (Algebra.TensorProduct.lift (B := A) B.subtype.toIntAlgHom
        A.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)) := by
  let e := Algebra.TensorProduct.comm ℤ A B
  have he :
      (Algebra.TensorProduct.lift (B := A) B.subtype.toIntAlgHom
        A.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)).comp e.toAlgHom =
      Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _) := by
    apply Algebra.TensorProduct.ext <;> ext <;> simp [e]
  intro x
  obtain ⟨t, rfl⟩ := h x
  exact ⟨e t, DFunLike.congr_fun he t⟩

omit [IsFractionRing A K] [IsFractionRing B K] [IsNoetherianRing A] [IsNoetherianRing B]
  [Finite (MaximalSpectrum A)] [Finite (MaximalSpectrum B)] in
/-- An element lies in `A ⊓ B` if and only if it lies in both members of the family `A`, `B`. -/
private lemma mem_inf_iff_forall_bool (x : K) : x ∈ A ⊓ B ↔ ∀ b : Bool, x ∈ cond b A B :=
  Subring.mem_inf.trans
    (and_comm.trans (Bool.forall_bool (p := fun b ↦ x ∈ cond b A B)).symm)

/-- The spectra of `A` and `B` are open subschemes of the spectrum of `A ⊓ B` and cover it. -/
private lemma isOpenImmersion_and_iUnion_range_inf
    (hA : ringKrullDim A = 1) (hB : ringKrullDim B = 1)
    (h_surj : Function.Surjective
      (Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) :
    (∀ b : Bool, IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subring.inclusion
      fun x hx ↦ (mem_inf_iff_forall_bool A B x).mp hx b :
        (A ⊓ B : Subring K) →+* (cond b A B : Subring K))))) ∧
    ⋃ b : Bool, Set.range (PrimeSpectrum.comap (Subring.inclusion
      fun x hx ↦ (mem_inf_iff_forall_bool A B x).mp hx b :
        (A ⊓ B : Subring K) →+* (cond b A B : Subring K))) =
        Set.univ := by
  have : ∀ b : Bool, IsFractionRing (cond b A B : Subring K) K := by
    rintro (_ | _) <;> assumption
  have : ∀ b : Bool, IsNoetherianRing (cond b A B : Subring K) := by
    rintro (_ | _) <;> assumption
  have : ∀ b : Bool, Finite (MaximalSpectrum (cond b A B : Subring K)) := by
    rintro (_ | _) <;> assumption
  have h_dim : ∀ b : Bool, ringKrullDim (cond b A B : Subring K) = 1 := by
    rintro (_ | _) <;> assumption
  have h_surj' : ∀ b c : Bool, b ≠ c → Function.Surjective
      (Algebra.TensorProduct.lift (B := (cond c A B : Subring K))
        (cond b A B : Subring K).subtype.toIntAlgHom
        (cond c A B : Subring K).subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)) := by
    rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, surjective_tensorProduct_lift_comm A B h_surj, h_surj, (h rfl).elim]
  exact ⟨isOpenImmersion_specMap_of_forall_mem_iff _ h_dim h_surj' (mem_inf_iff_forall_bool A B),
    iUnion_range_comap_of_forall_mem_iff _ h_dim h_surj' (mem_inf_iff_forall_bool A B)⟩

/-- The morphism `Spec A ⟶ Spec (A ⊓ B)` is an open immersion. -/
@[stacks 09N3 "the open immersion from A"]
theorem isOpenImmersion_specMap_inf_left
    (hA : ringKrullDim A = 1) (hB : ringKrullDim B = 1)
    (h_surj : Function.Surjective
      (Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) :
    IsOpenImmersion
      (Scheme.Spec.map
        (CommRingCat.ofHom ((A ⊓ B : Subring K).inclusion inf_le_left)).op) := by
  exact (isOpenImmersion_and_iUnion_range_inf A B hA hB h_surj).1 true

/-- The morphism `Spec B ⟶ Spec (A ⊓ B)` is an open immersion. -/
@[stacks 09N3 "the open immersion from B"]
theorem isOpenImmersion_specMap_inf_right
    (hA : ringKrullDim A = 1) (hB : ringKrullDim B = 1)
    (h_surj : Function.Surjective
      (Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) :
    IsOpenImmersion
      (Scheme.Spec.map
        (CommRingCat.ofHom ((A ⊓ B : Subring K).inclusion inf_le_right)).op) := by
  exact (isOpenImmersion_and_iUnion_range_inf A B hA hB h_surj).1 false

/-- The images of `Spec A` and `Spec B` cover the spectrum of `A ⊓ B`. -/
@[stacks 09N3 "the covering assertion"]
theorem range_specMap_inf_left_union_right
    (hA : ringKrullDim A = 1) (hB : ringKrullDim B = 1)
    (h_surj : Function.Surjective
      (Algebra.TensorProduct.lift (B := B) A.subtype.toIntAlgHom
        B.subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) :
    Set.range
        (Scheme.Spec.map
          (CommRingCat.ofHom ((A ⊓ B : Subring K).inclusion inf_le_left)).op).base ∪
      Set.range
        (Scheme.Spec.map
          (CommRingCat.ofHom ((A ⊓ B : Subring K).inclusion inf_le_right)).op).base =
      Set.univ := by
  have h := (isOpenImmersion_and_iUnion_range_inf A B hA hB h_surj).2
  refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
  obtain ⟨_ | _, hp⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp h p)
  exacts [Or.inr hp, Or.inl hp]

end Subring
