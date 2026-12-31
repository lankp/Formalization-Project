/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/TopologicalRings/AdicBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.MoreOnAlgebra.AdicLifting
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# Formally smooth maps of adic rings: lifting along closed quotients

Let `R → S` be formally smooth for the `n`-adic topology of `S`, let `A` be complete for an ideal of
definition `I`, and `J ⊆ A` a closed ideal with a power in `I`. A continuous map `S → A ⧸ J` lifts
to a continuous map `S → A` that extends a given one on `R`. For `R` discrete, formal smoothness for
the `n`-adic topology is the lifting property for the maps that kill a power of `n`.

## References

* [Stacks Project, Tag 07NJ](https://stacks.math.columbia.edu/tag/07NJ)
* [Stacks Project, Tag 07EB](https://stacks.math.columbia.edu/tag/07EB)
-/

@[expose] public section

section

/-! ### Lifting along a closed quotient of an adic ring -/

section

section

section

universe u v w

/-- A formally smooth homomorphism for the `n`-adic topology lifts continuously through a closed
quotient of an adic ring when a positive power of the quotient ideal lies in an ideal of
definition. -/
@[stacks 07NJ]
theorem exists_continuous_lift_of_isFormallySmooth_of_isAdic
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (n : Ideal S) (hn : IsAdic n)
    (hf : IsFormallySmooth.{w} f)
    (I : Ideal A) (hI : IsAdic I) [IsAdicComplete I A]
    (J : Ideal A) (hJ : IsClosed (J : Set A))
    (t : ℕ) (ht : 1 ≤ t) (hJI : J ^ t ≤ I)
    (g : R →+* A) (hg : Continuous g)
    (ψ : S →+* A ⧸ J) (hψ : Continuous ψ)
    (hcomm : ψ.comp f = (Ideal.Quotient.mk J).comp g) :
    ∃ φ : S →+* A, Continuous φ ∧ φ.comp f = g ∧
      (Ideal.Quotient.mk J).comp φ = ψ := by
  rcases hf with ⟨_, hfs⟩
  exact RingHom.FormallySmoothTop.exists_continuous_lift_of_isAdic f n hn hfs I hI J hJ t ht hJI
    g hg ψ hψ hcomm

end

end

end

/-! ### Discrete source and adic target -/

section

section

/-- A map from an adic ring to a discrete ring is continuous if and only if it kills a positive
power of the ideal. -/
private theorem continuous_iff_exists_pow_le_ker {S B : Type*} [CommRing S] [TopologicalSpace S]
    {n : Ideal S} (hn : IsAdic n) [CommRing B] [TopologicalSpace B] [DiscreteTopology B]
    (ψ : S →+* B) : Continuous ψ ↔ ∃ k : ℕ, 1 ≤ k ∧ n ^ k ≤ RingHom.ker ψ := by
  have hB : IsAdic (⊥ : Ideal B) := is_bot_adic_iff.mpr inferInstance
  rw [hn, hB]
  exact RingHom.continuous_adic_iff ψ n ⊥

/-- For a discrete source and an adic target, the lifting property of `IsFormallySmooth`, with
continuous lifts, is equivalent to the algebraic one of `RingHom.FormallySmoothNAdic`, for maps that
kill a power of the ideal ([Stacks, Tag 07EB]). -/
theorem isFormallySmooth_iff_formallySmoothNAdic.{u, v, w}
    {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R]
    [DiscreteTopology R]
    [TopologicalSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    (φ : R →+* S) (n : Ideal S) (hn : IsAdic n) :
    IsFormallySmooth.{u} φ ↔ RingHom.FormallySmoothNAdic.{u, v, w} φ n := by
  constructor
  · intro h A _ J hJ f ψ hcomm hk
    let : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    have : DiscreteTopology (A ⧸ J) :=
      QuotientAddGroup.discreteTopology (N := J.toAddSubgroup) (isOpen_discrete _)
    obtain ⟨g, _, hgf, hqg⟩ := h.2 A J hJ f continuous_of_discreteTopology ψ
      ((continuous_iff_exists_pow_le_ker hn ψ).mpr hk) hcomm
    exact ⟨g, hqg, hgf⟩
  · refine fun h ↦ ⟨continuous_of_discreteTopology, fun A _ _ _ J hJ f _ ψ hψ hcomm ↦ ?_⟩
    have : DiscreteTopology (A ⧸ J) :=
      QuotientAddGroup.discreteTopology (N := J.toAddSubgroup) (isOpen_discrete _)
    obtain ⟨k, hk, hkψ⟩ := (continuous_iff_exists_pow_le_ker hn ψ).mp hψ
    obtain ⟨g, hqg, hgf⟩ := h A J hJ f ψ hcomm ⟨k, hk, hkψ⟩
    have hJ' : (n ^ k).map g ≤ J := Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      show g x ∈ J from
        Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun hqg x).trans (hkψ hx))
    have h0 : (n ^ (k * 2)).map g ≤ ⊥ := by
      rw [pow_mul, Ideal.map_pow]
      exact (pow_le_pow_left' hJ' 2).trans_eq hJ
    exact ⟨g, (continuous_iff_exists_pow_le_ker hn g).mpr ⟨k * 2, by lia,
      fun x hx ↦ h0 (Ideal.mem_map_of_mem g hx)⟩, hgf, hqg⟩

end

end

section

section

open scoped TensorProduct

end

end

end
