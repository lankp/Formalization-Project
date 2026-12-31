/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.TorShortExact
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalHomologySequence

/-!
# The Tor sequence of an extension

Let `A → R` be a surjection of commutative rings with kernel `I`, given as an extension
`P : Algebra.Extension k R` with `A = P.Ring`.  Tensoring `0 → I → A → R → 0` with `R` over `A`
yields the exact sequence $0 \to \operatorname{Tor}^A_1(R, R) \to I \otimes_A R \to R \to R
\otimes_A R \to 0$, in which $I \otimes_A R \to R$ is zero ([Lan26l, Remark 4.3]).

## Main definitions

* `DCAG.CompleteIntersection.kerTensorToRing`: the map `I ⊗[A] R → R`.
* `DCAG.CompleteIntersection.ringToTensorSelf`: the map `R → R ⊗[A] R`.

## Main results

* `DCAG.CompleteIntersection.exact_torOne_kerTensorToRing`: the exact sequence.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The `A`-linear map `I ⊗[A] R → R`, `i ⊗ r ↦ i • r`. -/
def kerTensorToRing : (kerShortComplex P).X₁ ⊗ ModuleCat.of P.Ring R ⟶ ModuleCat.of P.Ring R :=
  (kerShortComplex P).f ▷ ModuleCat.of P.Ring R ≫ (λ_ (ModuleCat.of P.Ring R)).hom

/-- The map `I ⊗[A] R → R` is the inclusion `I → A` tensored with `R`, followed by the unit
isomorphism. -/
lemma kerTensorToRing_eq :
    kerTensorToRing P =
      (kerShortComplex P).f ▷ ModuleCat.of P.Ring R ≫ (λ_ (ModuleCat.of P.Ring R)).hom :=
  rfl

/-- The `A`-linear map `R → R ⊗[A] R`, `r ↦ 1 ⊗ r`. -/
def ringToTensorSelf :
    ModuleCat.of P.Ring R ⟶ (kerShortComplex P).X₃ ⊗ ModuleCat.of P.Ring R :=
  (λ_ (ModuleCat.of P.Ring R)).inv ≫ (kerShortComplex P).g ▷ ModuleCat.of P.Ring R

/-- The map `I ⊗[A] R → R` sends `i ⊗ r` to `i • r`. -/
lemma kerTensorToRing_tmul (i : P.ker) (r : R) :
    kerTensorToRing P (i ⊗ₜ[P.Ring] r) = (i : P.Ring) • r :=
  rfl

/-- The map `R → R ⊗[A] R` sends `r` to `1 ⊗ r`. -/
lemma ringToTensorSelf_apply (r : R) : ringToTensorSelf P r = (1 : R) ⊗ₜ[P.Ring] r :=
  congrArg (· ⊗ₜ[P.Ring] r) (map_one (algebraMap P.Ring R))

/-- The map `I ⊗[A] R → R` is zero: its image is the image of `I` in `R`. -/
lemma kerTensorToRing_eq_zero : kerTensorToRing P = 0 :=
  ModuleCat.MonoidalCategory.tensor_ext fun (i : P.ker) (r : R) ↦
    (kerTensorToRing_tmul P i r).trans (((Algebra.smul_def _ _).trans
      (congrArg (· * r) (RingHom.mem_ker.1 i.2))).trans (zero_mul r))

/-- **Remark 4.3** (`rmk:bar_notation`), the exact sequence in degree minus one: tensoring
`0 → I → A → R → 0` with `R` over `A` gives the exact sequence
$0 \to \operatorname{Tor}^A_1(R, R) \to I \otimes_A R \to R \to R \otimes_A R \to 0$, whose second
map is zero.

Source statement: "In degree minus one, tensoring the exact sequence $0\to I\to A\to R\to 0$
with $R$ over $A$ yields
$0\to\operatorname{Tor}^A_1(R,R)\to I\otimes_A R\to R\to R\otimes_A R\to0$.
The morphism $I\otimes_A R\to R$ is zero." -/
@[paper Lan26l "rmk:bar_notation" "(Tor sequence)"]
theorem exact_torOne_kerTensorToRing :
    Mono (torOneToTensor (kerShortComplex_shortExact P) (ModuleCat.of P.Ring R)) ∧
      (∃ h, (ShortComplex.mk (torOneToTensor (kerShortComplex_shortExact P) (ModuleCat.of P.Ring R))
        (kerTensorToRing P) h).Exact) ∧
      kerTensorToRing P = 0 ∧
      (∃ h, (ShortComplex.mk (kerTensorToRing P) (ringToTensorSelf P) h).Exact) ∧
      Epi (ringToTensorSelf P) := by
  let S := kerShortComplex P
  let N := ModuleCat.of P.Ring R
  have hS := kerShortComplex_shortExact P
  have : Module.Flat P.Ring S.X₂ := inferInstanceAs (Module.Flat P.Ring P.Ring)
  have h₀ := kerTensorToRing_eq_zero P
  obtain ⟨h₂, h₃⟩ := exact_and_epi_whiskerRight hS N
  have h₄ : torOneToTensor hS N ≫ kerTensorToRing P = 0 := by rw [h₀, Limits.comp_zero]
  have h₅ : kerTensorToRing P ≫ ringToTensorSelf P = 0 := by rw [h₀, Limits.zero_comp]
  refine ⟨instMonoTorOneToTensor hS N, ⟨h₄, ?_⟩, h₀, ⟨h₅, ?_⟩, ?_⟩
  · let T := ShortComplex.mk _ _ (torOneToTensor_comp_whiskerRight hS N)
    exact ShortComplex.exact_of_iso (S₁ := T) (ShortComplex.isoMk (Iso.refl T.X₁) (Iso.refl T.X₂)
      (λ_ N) ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _))
        (exact_torOneToTensor hS N)
  · let T := S.map (tensorRight N)
    exact ShortComplex.exact_of_iso (S₁ := T) (ShortComplex.isoMk (Iso.refl T.X₁) (λ_ N)
      (Iso.refl T.X₃) (Category.id_comp _)
        ((Iso.hom_inv_id_assoc (λ_ N) _).trans (Category.comp_id _).symm)) h₂
  · exact @epi_comp _ _ _ _ _ (λ_ N).inv _ (S.g ▷ N) h₃

end DCAG.CompleteIntersection
