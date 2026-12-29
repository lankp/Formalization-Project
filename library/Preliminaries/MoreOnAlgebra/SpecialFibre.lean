/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/SpecialFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Smooth.Quotient
public import Preliminaries.MoreOnAlgebra.Topological
public import Preliminaries.Tags.StacksAttribute

/-!
# Adic formal smoothness from the special fibre

For a local homomorphism `A → B` of Noetherian local rings, flatness together with adic formal
smoothness of the special fibre `k → k ⊗[A] B` (where `k` is the residue field of `A`) implies
that `A → B` itself is formally smooth for the `𝔪_B`-adic topology.

This is the implication (2) ⟹ (3) of Stacks Tag 07NQ. The reverse implication and the
equivalence with geometric regularity of the special fibre are not proved here; they need the
comparison of adic and topological formal smoothness for a *non-discrete* source, which is a
separate chain of tags. The implication proved here is self-contained, and it is the one that
supplies the substantive direction of Tag 09E7 for extensions of discrete valuation rings.

## Main results

* `RingHom.FormallySmoothNAdic.of_algEquiv`: transport along an isomorphism of the target.
* `RingHom.formallySmoothNAdic_bot_iff`: for the zero ideal, adic formal smoothness is
  `Algebra.FormallySmooth`.

## Implementation notes

The proof is the usual two-step dévissage. `liftOfAnnihilated` solves a lifting problem whose
square-zero ideal is annihilated by `𝔪_A`, by descending it along a fibre product and using
Artin–Rees plus flatness to separate the kernel from the auxiliary ideal; the general case is
reduced to it by induction on the power of `𝔪_A` annihilating the ideal.

`formallySmoothNAdic_bot_iff` is stated at the test universe `max u v` because that is the
universe `Algebra.FormallySmooth.iff_comp_surjective` quantifies over: for `R : Type u` and
`S : Type v` the two notions agree exactly there.

## References

* [The Stacks Project, Tag 07NQ](https://stacks.math.columbia.edu/tag/07NQ)
-/

@[expose] public section

open IsLocalRing

open scoped TensorProduct

namespace RingHom

universe u v w

/-! ### Transport and the degenerate ideal -/

/-- For the zero ideal, formal smoothness for the adic topology is exactly
`Algebra.FormallySmooth`: the side condition "`ψ` kills a power of the ideal" is vacuous, so
the lifting property is the usual one against square-zero extensions. -/
theorem formallySmoothNAdic_bot_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    FormallySmoothNAdic.{max u v, u, v} (algebraMap R S) ⊥ ↔ Algebra.FormallySmooth R S := by
  constructor
  · intro h
    refine Algebra.FormallySmooth.iff_comp_surjective.mpr ?_
    intro T _ _ I hI ψ
    obtain ⟨g, hgmk, hgalg⟩ := h T I hI (algebraMap R T) ψ.toRingHom
      (by ext r; simp) ⟨1, le_rfl, by simp⟩
    refine ⟨{ g with commutes' := fun r => DFunLike.congr_fun hgalg r },
      AlgHom.ext fun x => ?_⟩
    exact DFunLike.congr_fun hgmk x
  · intro h T _ J hJ a ψ hcomm _
    let _ : Algebra R T := a.toAlgebra
    have hmk : algebraMap R (T ⧸ J) = (Ideal.Quotient.mk J).comp a := rfl
    let ψ' : S →ₐ[R] T ⧸ J :=
      { ψ with commutes' := fun r => by rw [hmk]; exact DFunLike.congr_fun hcomm r }
    obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R S J hJ ψ'
    exact ⟨g.toRingHom, by ext x; exact DFunLike.congr_fun hg x, by ext r; exact g.commutes r⟩

/-! ### The dévissage -/

/-- If the kernel of a surjection `π : E → B` meets an ideal `M` of `E` trivially, then a ring
map `B → E ⧸ M` compatible with `π` modulo `ker π` lifts to a section of `π`. -/
public theorem section_of_disjoint {E B : Type*} [CommRing E] [CommRing B]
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
  let Φ : E →+* F := RingHom.codRestrict (q.prod π) F (fun e => (hσ e).symm)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have h1 : q e = 0 := congrArg (fun x : F => x.1.1) he
    have h2 : π e = 0 := congrArg (fun x : F => x.1.2) he
    exact (Submodule.eq_bot_iff _).mp hdisj e ⟨h2, Ideal.Quotient.eq_zero_iff_mem.mp h1⟩
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨x, b⟩, hxb⟩
    obtain ⟨e₀, rfl⟩ := hπ b
    have hx : Ideal.Quotient.mk L x = Ideal.Quotient.mk L (q e₀) := by
      rw [← hσ e₀]; exact hxb
    rw [Ideal.Quotient.eq] at hx
    obtain ⟨l, hl, hlx⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hx
    refine ⟨e₀ + l, Subtype.ext ?_⟩
    change (q (e₀ + l), π (e₀ + l)) = (x, π e₀)
    rw [map_add, map_add, hlx, RingHom.mem_ker.mp hl]
    simp
  let e := RingEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  let τ : B →+* F := RingHom.codRestrict (σ.prod (RingHom.id B)) F (fun _ => rfl)
  refine ⟨e.symm.toRingHom.comp τ, fun b => ?_, fun b => ?_⟩
  · exact congrArg (fun x : F => x.1.2) (e.apply_symm_apply (τ b))
  · exact congrArg (fun x : F => x.1.1) (e.apply_symm_apply (τ b))

end RingHom
