/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/TopologicalRings/AdicBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.UniformSpace.AbstractCompletion
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.MoreOnAlgebra.AdicLifting
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Topological
public import Preliminaries.MoreOnAlgebra.Algebra.AdicTopology.Continuous
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion

@[expose] public section

/-!
# Formally smooth maps of topological rings: lifting, base change and descent

Stacks Project, Chapter 15 "More on Algebra". The tags treated here are

07NJ, 07EG, 07EH.

## Tag 07NJ — Lifting to adic topological rings

A formally smooth homomorphism for an adic topology admits continuous lifts from quotients by
closed ideals whose suitable power lies in an ideal of definition.

### Main definitions

No new definitions are introduced.

### Main results

* `exists_continuous_lift_of_isFormallySmooth_of_isAdic`: a continuous lifting theorem
  from a closed quotient of an adic ring.

### Implementation notes

An ideal defining an adic topology is expressed by `IsAdic`; completeness and separatedness are
expressed by `IsAdicComplete`. The quotient carries Mathlib's quotient topology.

### References

* [Stacks Project, Tag 07NJ](https://stacks.math.columbia.edu/tag/07NJ)

## Tag 07EG — Base change of adic formal smoothness

Formal smoothness for an adic topology is preserved by arbitrary base change.

### Main definitions

The existing predicate `RingHom.FormallySmoothNAdic` expresses formal smoothness for the topology
defined by the powers of an ideal.

### Main results

* `isFormallySmooth_iff_formallySmoothNAdic`: for a discrete source and an
  adic target, the topological predicate of Tag 07EB agrees with the algebraic
  power-kernel predicate.

### Implementation notes

The base change itself is `RingHom.FormallySmoothNAdic.baseChange`, proved in
`Preliminaries.MoreOnAlgebra.BaseChange`, which this file imports; the comparison above
transports it to the topological predicate.

### References

* Stacks Project, Tag 07EG.

## Tag 07EH — Descent of adic formal smoothness along a split extension

Formal smoothness for an adic topology descends after a base change along a ring
map whose underlying module map admits a retraction.

### Main definitions

No new definitions are introduced.

### Main results

* `isFormallySmooth_adic_of_split_baseChange`: descent of formal
  smoothness from `S ⊗[R] R'` to `S` when `R → R'` is split as an
  `R`-linear map.

### Implementation notes

Formal smoothness for the `n`-adic topology means formal smoothness from the
discrete topology on the base ring to the adic topology on the target. The
extended ideal is the image of `n` under the canonical map
`S → S ⊗[R] R'`.

### References

* Stacks Project, Tag 07EH.

-/

section

/-! ### Stacks Tag 07NJ -/

section

section

@[expose] public section

universe u v w

/-- A formally smooth homomorphism for the `n`-adic topology lifts continuously through a closed
quotient of an adic ring when a positive power of the quotient ideal lies in an ideal of
definition. -/
@[stacks 07NJ]
public theorem exists_continuous_lift_of_isFormallySmooth_of_isAdic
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

/-! ### Stacks Tag 07EG -/

section

section

@[expose] public section

/-- For a discrete source and an adic target, the continuous lifting property of
Tag 07EB is equivalent to the algebraic power-kernel lifting property. -/
theorem isFormallySmooth_iff_formallySmoothNAdic.{u, v, w}
    {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R]
    [DiscreteTopology R]
    [TopologicalSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    (φ : R →+* S) (n : Ideal S) (hn : IsAdic n) :
    IsFormallySmooth.{u} φ ↔ RingHom.FormallySmoothNAdic.{u, v, w} φ n := by
  constructor
  · intro h A _ J hJ f ψ hcomm ⟨k, hk1, hkle⟩
    let : TopologicalSpace A := ⊥
    let : DiscreteTopology A := ⟨rfl⟩
    have : DiscreteTopology (A ⧸ J) :=
      QuotientAddGroup.discreteTopology (N := J.toAddSubgroup) (isOpen_discrete _)
    have hbot : IsAdic (⊥ : Ideal (A ⧸ J)) := is_bot_adic_iff.mpr inferInstance
    have hψadic : @Continuous S (A ⧸ J) n.adicTopology
        (⊥ : Ideal (A ⧸ J)).adicTopology ψ :=
      (RingHom.continuous_adic_iff ψ n ⊥).mpr ⟨k, hk1, fun x hx => hkle hx⟩
    have hψ : Continuous ψ := by
      change (inferInstance : TopologicalSpace S) = n.adicTopology at hn
      change (inferInstance : TopologicalSpace (A ⧸ J)) =
        (⊥ : Ideal (A ⧸ J)).adicTopology at hbot
      rwa [← hn, ← hbot] at hψadic
    obtain ⟨g, _, hgf, hqg⟩ := h.2 A J hJ f continuous_of_discreteTopology ψ hψ hcomm
    exact ⟨g, hqg, hgf⟩
  · intro h
    constructor
    · exact continuous_of_discreteTopology
    · intro A _ _ _ J hJ f _ ψ hψ hcomm
      have : DiscreteTopology (A ⧸ J) :=
        QuotientAddGroup.discreteTopology (N := J.toAddSubgroup) (isOpen_discrete _)
      have hbot : IsAdic (⊥ : Ideal (A ⧸ J)) := is_bot_adic_iff.mpr inferInstance
      have hk : ∃ k : ℕ, 1 ≤ k ∧ n ^ k ≤ RingHom.ker ψ := by
        have hψadic : @Continuous S (A ⧸ J) n.adicTopology
            (⊥ : Ideal (A ⧸ J)).adicTopology ψ := by
          change (inferInstance : TopologicalSpace S) = n.adicTopology at hn
          change (inferInstance : TopologicalSpace (A ⧸ J)) =
            (⊥ : Ideal (A ⧸ J)).adicTopology at hbot
          rwa [← hn, ← hbot]
        obtain ⟨k, hk, hle⟩ :=
          (RingHom.continuous_adic_iff ψ n (⊥ : Ideal (A ⧸ J))).mp hψadic
        exact ⟨k, hk, fun x hx => hle x hx⟩
      obtain ⟨k, hk1, hkle⟩ := hk
      obtain ⟨g, hqg, hgf⟩ := h A J hJ f ψ hcomm ⟨k, hk1, hkle⟩
      have hJg : n ^ k ≤ J.comap g := by
        intro x hx
        have hψx : ψ x = 0 := hkle hx
        have hq' : Ideal.Quotient.mk J (g x) = ψ x :=
          congrArg (fun q : S →+* A ⧸ J => q x) hqg
        exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp (hq'.trans hψx)
      have hmapJ : (n ^ k).map g ≤ J := (Ideal.map_le_iff_le_comap).mpr hJg
      have hzero : (n ^ (k * 2)).map g ≤ (⊥ : Ideal A) := by
        rw [pow_mul, Ideal.map_pow]
        exact (pow_le_pow_left' hmapJ 2).trans_eq hJ
      have hcont' : @Continuous S A n.adicTopology (⊥ : Ideal A).adicTopology g :=
        (RingHom.continuous_adic_iff g n ⊥).mpr ⟨k * 2, by omega,
          fun x hx => hzero (Ideal.mem_map_of_mem g hx)⟩
      have hA : IsAdic (⊥ : Ideal A) := is_bot_adic_iff.mpr inferInstance
      refine ⟨g, ?_, hgf, hqg⟩
      change (inferInstance : TopologicalSpace A) = (⊥ : Ideal A).adicTopology at hA
      change (inferInstance : TopologicalSpace S) = n.adicTopology at hn
      rwa [← hn, ← hA] at hcont'

end

end

end

/-! ### Stacks Tag 07EH -/

section

section

open scoped TensorProduct

@[expose] public section

end

end

end

end
