/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Length

/-!
# Length along a ring homomorphism that is surjective modulo an annihilating ideal

Let $f \colon R \to S$ be a ring homomorphism and $I$ an ideal of $S$ such that $R \to S/I$ is
surjective.  For an $S$-module $E'$ annihilated by $I$, the $S$-submodules of $E'$ are its
subgroups stable under $R$; hence an additive isomorphism from $E'$ to an $R$-module that is
semilinear along $f$ preserves the length.

## Main results

* `Module.length_eq_of_addEquiv_of_surjective`: the equality of lengths.

## Tags

length, semilinear
-/

@[expose] public section

namespace Module

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal S)
  {E' E : Type*} [AddCommGroup E'] [Module S E'] [AddCommGroup E] [Module R E]

variable {f} in
/-- The image of an `S`-submodule of `E'` under an additive isomorphism `e : E' ≃+ E` to an
`R`-module with `e (f r • x) = r • e x`, an `R`-submodule of `E`. -/
def submoduleMapOfAddEquiv (e : E' ≃+ E) (he : ∀ (r : R) (x : E'), e (f r • x) = r • e x)
    (p : Submodule S E') : Submodule R E :=
  { p.toAddSubgroup.map e.toAddMonoidHom with
    smul_mem' := by
      rintro r _ ⟨x, hx, rfl⟩
      exact ⟨f r • x, p.smul_mem _ hx, he r x⟩ }

variable {f} in
/-- An element `y` of `E` lies in the image of the submodule `p` of `E'` under the additive
isomorphism `e` if and only if `y = e x` for some `x` in `p`. -/
@[simp]
theorem mem_submoduleMapOfAddEquiv {e : E' ≃+ E} {he : ∀ (r : R) (x : E'), e (f r • x) = r • e x}
    {p : Submodule S E'} {y : E} : y ∈ submoduleMapOfAddEquiv e he p ↔ ∃ x ∈ p, e x = y :=
  Iff.rfl

variable {f I} in
/-- Let `R → S ⧸ I` be surjective and `E'` an `S`-module annihilated by `I`.  The preimage of an
`R`-submodule of `E` under an additive isomorphism `e : E' ≃+ E` with `e (f r • x) = r • e x`,
an `S`-submodule of `E'`. -/
def submoduleComapOfAddEquiv (hf : Function.Surjective (Ideal.Quotient.mk I ∘ f))
    (hI : ∀ s ∈ I, ∀ x : E', s • x = 0) (e : E' ≃+ E)
    (he : ∀ (r : R) (x : E'), e (f r • x) = r • e x) (q : Submodule R E) : Submodule S E' :=
  { q.toAddSubgroup.comap e.toAddMonoidHom with
    smul_mem' := by
      intro s x hx
      obtain ⟨r, hr⟩ := hf (Ideal.Quotient.mk I s)
      have hs : s • x = f r • x := by
        have h0 := hI (s - f r) (Ideal.Quotient.eq.mp hr.symm) x
        rwa [sub_smul, sub_eq_zero] at h0
      change e (s • x) ∈ q
      rw [hs, he]
      exact q.smul_mem r hx }

variable {f I} in
/-- An element `x` of `E'` lies in the preimage of the submodule `q` of `E` under the additive
isomorphism `e` if and only if `e x` lies in `q`. -/
@[simp]
theorem mem_submoduleComapOfAddEquiv {hf : Function.Surjective (Ideal.Quotient.mk I ∘ f)}
    {hI : ∀ s ∈ I, ∀ x : E', s • x = 0} {e : E' ≃+ E}
    {he : ∀ (r : R) (x : E'), e (f r • x) = r • e x} {q : Submodule R E} {x : E'} :
    x ∈ submoduleComapOfAddEquiv hf hI e he q ↔ e x ∈ q :=
  Iff.rfl

/-- Let `f : R →+* S` be a ring homomorphism and `I` an ideal of `S` with `R → S ⧸ I`
surjective.  If `E'` is an `S`-module annihilated by `I` and `e : E' ≃+ E` is an additive
isomorphism to an `R`-module with `e (f r • x) = r • e x`, then the `S`-submodules of `E'`
correspond to the `R`-submodules of `E`. -/
def submoduleOrderIsoOfAddEquiv (hf : Function.Surjective (Ideal.Quotient.mk I ∘ f))
    (hI : ∀ s ∈ I, ∀ x : E', s • x = 0) (e : E' ≃+ E)
    (he : ∀ (r : R) (x : E'), e (f r • x) = r • e x) :
    Submodule S E' ≃o Submodule R E where
  toFun := submoduleMapOfAddEquiv e he
  invFun := submoduleComapOfAddEquiv hf hI e he
  left_inv p := by
    ext x
    rw [mem_submoduleComapOfAddEquiv, mem_submoduleMapOfAddEquiv]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ e.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv q := by
    ext y
    rw [mem_submoduleMapOfAddEquiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_submoduleComapOfAddEquiv.mp hx
    · exact fun hy ↦ ⟨e.symm y, mem_submoduleComapOfAddEquiv.mpr
        ((e.apply_symm_apply y).symm ▸ hy), e.apply_symm_apply y⟩
  map_rel_iff' := by
    intro p p'
    constructor
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := h ⟨x, hx, rfl⟩
      rwa [← e.injective hxy]
    · rintro h _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

/-- Let `f : R →+* S` be a ring homomorphism and `I` an ideal of `S` with `R → S ⧸ I`
surjective.  If `E'` is an `S`-module annihilated by `I` and `e : E' ≃+ E` is an additive
isomorphism to an `R`-module with `e (f r • x) = r • e x`, then `E'` and `E` have the same
length. -/
theorem length_eq_of_addEquiv_of_surjective (hf : Function.Surjective (Ideal.Quotient.mk I ∘ f))
    (hI : ∀ s ∈ I, ∀ x : E', s • x = 0) (e : E' ≃+ E)
    (he : ∀ (r : R) (x : E'), e (f r • x) = r • e x) :
    Module.length S E' = Module.length R E := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso (submoduleOrderIsoOfAddEquiv f I hf hI e he)]

end Module
