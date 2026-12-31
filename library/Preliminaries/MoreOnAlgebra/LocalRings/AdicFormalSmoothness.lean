/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/LocalRings/CoefficientFieldsAndRegularity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.LocalRings.LiftingCriterion

/-!
# Formal smoothness for an adic topology and the quotients by powers

Let `A → B` induce isomorphisms `A ⧸ I ^ n → B ⧸ M ^ n` for all `n`, for example a ring and its
completion. Formal smoothness of `k → A` for the `I`-adic topology and of `k → B` for the `M`-adic
topology are equivalent, since they depend only on these quotients.

## Main definitions

* `InfinitesimalLifting.BijectiveModPow`: the condition on `A → B`.

## Main results

* `InfinitesimalLifting.BijectiveModPow.formallySmoothNAdic`: formal smoothness passes from `A` to
  `B`.
* `InfinitesimalLifting.BijectiveModPow.of_formallySmoothNAdic_comp`: it passes from `B` to `A`.
* `InfinitesimalLifting.BijectiveModPow.formallySmoothNAdic_of_comp`: the ring `k` can be replaced
  by a completion.
* `InfinitesimalLifting.bijectiveModPow_adicCompletion`: the condition holds for completions.

## References

* [Stacks Project, Tag 07EB](https://stacks.math.columbia.edu/tag/07EB)
* [Stacks Project, Tag 07NI](https://stacks.math.columbia.edu/tag/07NI)
-/

@[expose] public section

universe u

namespace InfinitesimalLifting

variable {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C]

/-- The homomorphism `h` induces isomorphisms `A ⧸ I ^ n → B ⧸ M ^ n`. -/
structure BijectiveModPow (h : A →+* B) (I : Ideal A) (M : Ideal B) : Prop where
  /-- Every element of `B` is congruent to one of `A` modulo `M ^ n`. -/
  exists_sub_mem (n : ℕ) (b : B) : ∃ a, b - h a ∈ M ^ n
  /-- The powers of `I` are the preimages of those of `M`. -/
  mem_iff (n : ℕ) (a : A) : h a ∈ M ^ n ↔ a ∈ I ^ n

/-- The isomorphism `A ⧸ I ^ n → B ⧸ M ^ n`. -/
private noncomputable def BijectiveModPow.equiv {h : A →+* B} {I : Ideal A} {M : Ideal B}
    (H : BijectiveModPow h I M) (n : ℕ) : A ⧸ I ^ n ≃+* B ⧸ M ^ n :=
  RingEquiv.ofBijective (Ideal.quotientMap (M ^ n) h fun a ha ↦ (H.mem_iff n a).2 ha) <| by
    have hI : (M ^ n).comap h ≤ I ^ n := fun a ha ↦ (H.mem_iff n a).1 ha
    refine ⟨Ideal.quotientMap_injective' hI, fun y ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := H.exists_sub_mem n b
    exact ⟨Ideal.Quotient.mk (I ^ n) a, (Ideal.quotientMap_mk (I := M ^ n) (f := h)).trans
      (Ideal.Quotient.eq (I := M ^ n).2 ha).symm⟩

private theorem BijectiveModPow.equiv_mk {h : A →+* B} {I : Ideal A} {M : Ideal B}
    (H : BijectiveModPow h I M) (n : ℕ) (a : A) :
    H.equiv n (Ideal.Quotient.mk (I ^ n) a) = Ideal.Quotient.mk (M ^ n) (h a) := rfl

/-- Formal smoothness for the `I`-adic topology passes from `A` to `B`. -/
theorem BijectiveModPow.formallySmoothNAdic {φ : k →+* A} {h : A →+* B} {I : Ideal A}
    {M : Ideal B} (H : BijectiveModPow h I M) (hφ : RingHom.FormallySmoothNAdic.{u} φ I) :
    RingHom.FormallySmoothNAdic.{u} (h.comp φ) M := by
  intro D _ J hJ f g hg ⟨n, h0, hn⟩
  have hn' : I ^ n ≤ RingHom.ker (g.comp h) := fun a ha ↦ hn ((H.mem_iff n a).2 ha)
  obtain ⟨g', h₂, h₁⟩ := hφ D J hJ f (g.comp h) hg ⟨n, h0, hn'⟩
  have hm : I ^ (n * 2) ≤ RingHom.ker g' :=
    RingHom.pow_le_ker_of_comp_eq (by rwa [Ideal.mk_ker]) hn' h₂
  let G : B →+* D := ((Ideal.Quotient.lift _ g' hm).comp (H.equiv (n * 2)).symm.toRingHom).comp
    (Ideal.Quotient.mk _)
  have hG (a : A) (b : B) (hab : b - h a ∈ M ^ (n * 2)) : G b = g' a := by
    have h₀ : (H.equiv (n * 2)).symm (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq, H.equiv_mk]
      exact Ideal.Quotient.eq.2 hab
    exact congrArg (Ideal.Quotient.lift _ g' hm) h₀
  refine ⟨G, RingHom.ext fun b ↦ ?_, (RingHom.ext fun x ↦ hG (φ x) _ (by simp)).trans h₁⟩
  obtain ⟨a, ha⟩ := H.exists_sub_mem (n * 2) b
  have h₃ : g (b - h a) = 0 := hn (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right n two_pos) ha)
  rw [map_sub, sub_eq_zero] at h₃
  exact (congrArg _ (hG a b ha)).trans ((RingHom.congr_fun h₂ a).trans h₃.symm)

/-- Formal smoothness for the adic topology passes from `B` to `A`. -/
theorem BijectiveModPow.of_formallySmoothNAdic_comp {φ : k →+* A} {h : A →+* B}
    {I : Ideal A} {M : Ideal B} (H : BijectiveModPow h I M)
    (hφ : RingHom.FormallySmoothNAdic.{u} (h.comp φ) M) : RingHom.FormallySmoothNAdic.{u} φ I := by
  intro D _ J hJ f g hg ⟨n, h0, hn⟩
  let G : B →+* D ⧸ J := ((Ideal.Quotient.lift _ g hn).comp (H.equiv n).symm.toRingHom).comp
    (Ideal.Quotient.mk _)
  have hG (a : A) : G (h a) = g a := by
    have h₀ : (H.equiv n).symm (Ideal.Quotient.mk _ (h a)) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq, H.equiv_mk]
    exact congrArg (Ideal.Quotient.lift _ g hn) h₀
  have hGn : M ^ n ≤ RingHom.ker G := fun b hb ↦ by
    change Ideal.Quotient.lift _ g hn ((H.equiv n).symm (Ideal.Quotient.mk _ b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero, map_zero]
  obtain ⟨g', h₂, h₁⟩ := hφ D J hJ f G ((RingHom.ext fun x ↦ hG (φ x)).trans hg) ⟨n, h0, hGn⟩
  exact ⟨g'.comp h, RingHom.ext fun a ↦ (RingHom.congr_fun h₂ (h a)).trans (hG a), h₁⟩

/-- Homomorphisms on `B` that kill a power of `M` are equal if they agree on `A`. -/
theorem BijectiveModPow.ringHom_ext {h : A →+* B} {I : Ideal A} {M : Ideal B}
    (H : BijectiveModPow h I M) {f g : B →+* C} {n : ℕ} (hf : M ^ n ≤ RingHom.ker f)
    (hg : M ^ n ≤ RingHom.ker g) (hfg : f.comp h = g.comp h) : f = g := by
  ext b
  obtain ⟨a, ha⟩ := H.exists_sub_mem n b
  have h₁ : f (b - h a) = 0 := hf ha
  have h₂ : g (b - h a) = 0 := hg ha
  rw [map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((RingHom.congr_fun hfg a).trans h₂.symm)

/-- Formal smoothness of `B → C` for an adic topology follows from that of `A → C`. -/
theorem BijectiveModPow.formallySmoothNAdic_of_comp {h : A →+* B} {I : Ideal A} {M : Ideal B}
    (H : BijectiveModPow h I M) {φ : B →+* C} {N : Ideal C} (hN : M.map φ ≤ N)
    (hφ : RingHom.FormallySmoothNAdic.{u} (φ.comp h) N) : RingHom.FormallySmoothNAdic.{u} φ N := by
  intro D _ J hJ f g hg ⟨n, h0, hn⟩
  obtain ⟨g', h₂, h₁⟩ := hφ D J hJ (f.comp h) g (congrArg (·.comp h) hg) ⟨n, h0, hn⟩
  have hk : RingHom.ker (Ideal.Quotient.mk J) ^ 2 = ⊥ := by rwa [Ideal.mk_ker]
  have hle (m : ℕ) : M ^ m ≤ (N ^ m).comap φ :=
    Ideal.map_le_iff_le_comap.1 ((Ideal.map_pow φ M m).le.trans (Ideal.pow_right_mono hN m))
  refine ⟨g', h₂, H.ringHom_ext (n := n * 2) (fun b hb ↦ ?_) ?_ h₁⟩
  · exact RingHom.pow_le_ker_of_comp_eq hk hn h₂ (hle _ hb)
  · exact RingHom.pow_le_ker_of_comp_eq (g := g.comp φ) hk (fun b hb ↦ hn (hle n hb)) hg.symm

/-- A formally smooth algebra is formally smooth for every adic topology. -/
theorem formallySmoothNAdic_algebraMap [Algebra k A] [Algebra.FormallySmooth k A]
    (I : Ideal A) : RingHom.FormallySmoothNAdic.{u} (algebraMap k A) I := by
  intro D _ J hJ f g hg _
  let : Algebra k D := f.toAlgebra
  let g₀ : A →ₐ[k] D ⧸ J := { g with commutes' := RingHom.congr_fun hg }
  let g' := Algebra.FormallySmooth.lift J ⟨2, hJ⟩ g₀
  exact ⟨g'.toRingHom, RingHom.ext (Algebra.FormallySmooth.mk_lift J ⟨2, hJ⟩ g₀),
    RingHom.ext g'.commutes⟩

/-- For a finitely generated ideal `I`, a ring and its `I`-adic completion have the same quotients
by powers. -/
theorem bijectiveModPow_adicCompletion (I : Ideal A) (hI : I.FG) :
    BijectiveModPow (algebraMap A (AdicCompletion I A)) I
      (I.map (algebraMap A (AdicCompletion I A))) := by
  have hk (n : ℕ) (x) : x ∈ I.map (algebraMap A (AdicCompletion I A)) ^ n ↔
      AdicCompletion.evalₐ I n x = 0 := by
    rw [← AdicCompletion.ker_evalₐ I hI]
    exact Iff.rfl
  refine ⟨fun n b ↦ ?_, fun n a ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n b)
    exact ⟨a, (hk n _).2 (by rw [map_sub, ← ha, AlgHom.commutes]; exact sub_self _)⟩
  · rw [hk, AlgHom.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem

/-- The completion of a formally smooth algebra for a finitely generated ideal is formally smooth
for the topology of this ideal. -/
theorem _root_.RingHom.formallySmoothNAdic_adicCompletion [Algebra k A] [Algebra.FormallySmooth k A]
    (I : Ideal A) (hI : I.FG) :
    RingHom.FormallySmoothNAdic.{u} (algebraMap k (AdicCompletion I A))
      (I.map (algebraMap A (AdicCompletion I A))) := by
  rw [IsScalarTower.algebraMap_eq k A]
  exact (bijectiveModPow_adicCompletion I hI).formallySmoothNAdic (formallySmoothNAdic_algebraMap I)

/-- An isomorphism of the target changes the ideal `M` only. -/
theorem BijectiveModPow.comp_equiv {h : A →+* B} {I : Ideal A} {M : Ideal B}
    (H : BijectiveModPow h I M) (e : B ≃+* C) :
    BijectiveModPow ((e : B →+* C).comp h) I (M.map (e : B →+* C)) := by
  have he (n : ℕ) (b : B) : e b ∈ M.map (e : B →+* C) ^ n ↔ b ∈ M ^ n := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_equiv e _ |>.trans
      ⟨fun ⟨x, hx, h⟩ ↦ e.injective h ▸ hx, fun h ↦ ⟨b, h, rfl⟩⟩
  refine ⟨fun n c ↦ ?_, fun n a ↦ (he n (h a)).trans (H.mem_iff n a)⟩
  obtain ⟨a, ha⟩ := H.exists_sub_mem n (e.symm c)
  exact ⟨a, by simpa using (he n _).2 ha⟩

end InfinitesimalLifting
