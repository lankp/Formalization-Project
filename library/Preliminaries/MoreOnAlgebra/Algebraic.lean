/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/Algebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Smooth.Basic
public import Preliminaries.MoreOnAlgebra.Algebra.AdicTopology.Continuous
public import Preliminaries.MoreOnAlgebra.Topological
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Formally smooth homomorphisms and adic topologies

A formally smooth homomorphism to a ring with an adic topology is formally smooth for the
topologies.

## References

* [Stacks Project, Tag 07EC](https://stacks.math.columbia.edu/tag/07EC)
-/

@[expose] public section

namespace RingHom.FormallySmoothTop

/-- Let `J` be an ideal of square zero in a discrete ring `A`. A homomorphism to `A` from a ring
with an adic topology is continuous if its composite with `A ⟶ A/J` is. -/
private theorem continuous_of_comp_mk_eq {S A : Type*} [CommRing S] [TopologicalSpace S]
    {n : Ideal S} (hn : IsAdic n) [CommRing A] [tA : TopologicalSpace A]
    [DiscreteTopology A] {J : Ideal A} (hJ : J ^ 2 = ⊥) {gbar : S →+* A ⧸ J}
    (hgbar : Continuous gbar) {g : S →+* A} (hg : (Ideal.Quotient.mk J).comp g = gbar) :
    Continuous g := by
  have : DiscreteTopology (A ⧸ J) :=
    QuotientAddGroup.discreteTopology (isOpen_discrete (J : Set A))
  have hA : tA = (⊥ : Ideal A).adicTopology :=
    (is_bot_adic_iff (A := A)).2 (inferInstance : DiscreteTopology A)
  have hQ : (inferInstance : TopologicalSpace (A ⧸ J)) = (⊥ : Ideal (A ⧸ J)).adicTopology :=
    (is_bot_adic_iff (A := A ⧸ J)).2 (inferInstance : DiscreteTopology (A ⧸ J))
  rw [hn, hA]
  apply (RingHom.continuous_adic_iff g n ⊥).2
  obtain ⟨k, hk, hkmap⟩ := (RingHom.continuous_adic_iff gbar n ⊥).1 (by
    change @Continuous S (A ⧸ J) n.adicTopology (⊥ : Ideal (A ⧸ J)).adicTopology gbar
    rw [← hn, ← hQ]
    exact hgbar)
  refine ⟨k * 2, by lia, fun x hx ↦ ?_⟩
  have hmap : Ideal.map g (n ^ k) ≤ J := Ideal.map_le_iff_le_comap.mpr fun y hy ↦
    (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
      ((DFunLike.congr_fun hg y).trans (by simpa using hkmap y hy))
  have hxmap : g x ∈ Ideal.map g (n ^ (k * 2)) := Ideal.mem_map_of_mem g hx
  rw [pow_mul, Ideal.map_pow] at hxmap
  simpa [hJ] using Ideal.pow_right_mono hmap 2 hxmap

/-- A formally smooth homomorphism to a ring with an adic topology is formally smooth for the
topologies. See also [EGA, 0 19.3.8]. -/
@[stacks 07EC]
theorem of_formallySmooth_of_isAdic.{u, v, w}
    {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace S] [IsTopologicalRing S]
    (phi : R →+* S) (n : Ideal S) (hn : IsAdic n)
    (hphi : @Algebra.FormallySmooth R S _ _ phi.toAlgebra) :
    RingHom.FormallySmoothTop.{u, v, w} phi := by
  intro A _ tA _ J hJ f _ gbar hgbarCont hcomm
  let : Algebra R S := phi.toAlgebra
  let : Algebra R A := f.toAlgebra
  let gbarAlg : S →ₐ[R] A ⧸ J :=
    { gbar with
      commutes' := fun r ↦ by
        change gbar (phi r) = Ideal.Quotient.mk J (f r)
        exact DFunLike.congr_fun hcomm r }
  let : Algebra.FormallySmooth R S := hphi
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ⟩ gbarAlg
  have hgbarEq : (Ideal.Quotient.mk J).comp g.toRingHom = gbar :=
    congrArg AlgHom.toRingHom hg
  exact ⟨g.toRingHom, continuous_of_comp_mk_eq hn hJ hgbarCont hgbarEq,
    RingHom.ext g.commutes, hgbarEq⟩

end RingHom.FormallySmoothTop
