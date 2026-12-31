/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/SpecialFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.Quotient
public import Mathlib.Topology.Algebra.LinearTopology
public import Preliminaries.MoreOnAlgebra.Topological
public import Preliminaries.Tags.StacksAttribute

/-!
# Formal smoothness for the zero ideal and lifting to a section

## Main results

* `RingHom.formallySmoothNAdic_bot_iff`: for the zero ideal, formal smoothness for the adic topology
  is formal smoothness.
* `RingHom.section_of_disjoint`: a surjection has a section that lifts a given one modulo an ideal
  that meets the kernel trivially.

## References

* [Stacks Project, Tag 07NQ](https://stacks.math.columbia.edu/tag/07NQ)
-/

@[expose] public section

open IsLocalRing

open scoped TensorProduct

namespace RingHom

universe u v w

/-- A homomorphism is formally smooth for the topology of the zero ideal if and only if it is
formally smooth. -/
theorem formallySmoothNAdic_bot_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    FormallySmoothNAdic.{max u v, u, v} (algebraMap R S) ⊥ ↔ Algebra.FormallySmooth R S := by
  refine ⟨fun h ↦ ?_, fun h T _ J hJ a ψ hcomm _ ↦ ?_⟩
  · refine Algebra.FormallySmooth.iff_comp_surjective.mpr ?_
    intro T _ _ I hI ψ
    obtain ⟨g, hgmk, hgalg⟩ := h T I hI (algebraMap R T) ψ.toRingHom
      (by ext r; simp) ⟨1, le_rfl, by simp⟩
    refine ⟨{ g with commutes' := fun r ↦ DFunLike.congr_fun hgalg r },
      AlgHom.ext fun x ↦ ?_⟩
    exact DFunLike.congr_fun hgmk x
  · let _ : Algebra R T := a.toAlgebra
    have hmk : algebraMap R (T ⧸ J) = (Ideal.Quotient.mk J).comp a := rfl
    let ψ' : S →ₐ[R] T ⧸ J :=
      { ψ with commutes' := fun r ↦ by rw [hmk]; exact DFunLike.congr_fun hcomm r }
    obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R S J hJ ψ'
    exact ⟨g.toRingHom, by ext x; exact DFunLike.congr_fun hg x, by ext r; exact g.commutes r⟩

/-- Let `π : E → B` be surjective and let `M` be an ideal of `E` with `ker π ∩ M = 0`. A
homomorphism `B → E/M` that is a section of `π` modulo `ker π + M` lifts to a section of `π`. -/
theorem section_of_disjoint {E B : Type*} [CommRing E] [CommRing B]
    (π : E →+* B) (hπ : Function.Surjective π) (M : Ideal E)
    (hdisj : RingHom.ker π ⊓ M = ⊥) (σ : B →+* E ⧸ M)
    (hσ : ∀ e : E, Ideal.Quotient.mk ((RingHom.ker π).map (Ideal.Quotient.mk M)) (σ (π e)) =
      Ideal.Quotient.mk ((RingHom.ker π).map (Ideal.Quotient.mk M)) (Ideal.Quotient.mk M e)) :
    ∃ s : B →+* E, (∀ b, π (s b) = b) ∧ (∀ b, Ideal.Quotient.mk M (s b) = σ b) := by
  set q := Ideal.Quotient.mk M
  set L := (RingHom.ker π).map q
  let F : Subring ((E ⧸ M) × B) :=
    RingHom.eqLocus ((Ideal.Quotient.mk L).comp (RingHom.fst _ _))
      (((Ideal.Quotient.mk L).comp σ).comp (RingHom.snd _ _))
  let Φ : E →+* F := RingHom.codRestrict (q.prod π) F (fun e ↦ (hσ e).symm)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have h1 : q e = 0 := congrArg (fun x : F ↦ x.1.1) he
    have h2 : π e = 0 := congrArg (fun x : F ↦ x.1.2) he
    exact (Submodule.eq_bot_iff _).mp hdisj e ⟨h2, Ideal.Quotient.eq_zero_iff_mem.mp h1⟩
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨x, b⟩, hxb⟩
    obtain ⟨e₀, rfl⟩ := hπ b
    have hx : Ideal.Quotient.mk L x = Ideal.Quotient.mk L (q e₀) := by
      rw [← hσ e₀]
      exact hxb
    rw [Ideal.Quotient.eq] at hx
    obtain ⟨l, hl, hlx⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hx
    refine ⟨e₀ + l, Subtype.ext ?_⟩
    change (q (e₀ + l), π (e₀ + l)) = (x, π e₀)
    rw [map_add, map_add, hlx, RingHom.mem_ker.mp hl]
    simp
  let e := RingEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  let τ : B →+* F := RingHom.codRestrict (σ.prod (RingHom.id B)) F (fun _ ↦ rfl)
  refine ⟨e.symm.toRingHom.comp τ, fun b ↦ ?_, fun b ↦ ?_⟩
  · exact congrArg (fun x : F ↦ x.1.2) (e.apply_symm_apply (τ b))
  · exact congrArg (fun x : F ↦ x.1.1) (e.apply_symm_apply (τ b))

end RingHom
