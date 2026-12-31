/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteOverSmoothFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Logic.Equiv.PartialEquiv
public import Preliminaries.Fields.PurelyTranscendental
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria

/-!
# Purely transcendental extensions and isomorphisms of fields

## Main results

* `DCAG.Flatness.purelyTranscendental_of_ringEquiv_base`,
  `DCAG.Flatness.purelyTranscendental_of_ringEquiv`: pure transcendence is invariant under
  isomorphisms of the base field and of both fields
* `DCAG.Flatness.purelyTranscendental_of_factorisation`: the same for an extension that factors
  through isomorphisms and a ring map

## References

* [Stacks Project, Tag 052E](https://stacks.math.columbia.edu/tag/052E)
-/

@[expose] public section

open CategoryTheory MvPolynomial

universe u

namespace DCAG.Flatness

/-- Pure transcendence is invariant under isomorphisms of the base field. -/
theorem purelyTranscendental_of_ringEquiv_base {k k' K : Type*} [Field k] [Field k'] [Field K]
    [Algebra k K] [Algebra k' K] (e : k' ≃+* k)
    (he : ∀ a, algebraMap k' K a = algebraMap k K (e a))
    (h : PurelyTranscendental k K) : PurelyTranscendental k' K := by
  let _ := h
  obtain ⟨s, hind, hgen⟩ := PurelyTranscendental.exists_basis k K
  refine ⟨s, ?_, ?_⟩
  · change AlgebraicIndependent k' (fun i : s ↦ (i : K))
    refine algebraicIndependent_iff.2 fun p hp => ?_
    have hmap : MvPolynomial.aeval (fun i : s ↦ (i : K))
        (MvPolynomial.map e.toRingHom p) = 0 := by
      change MvPolynomial.eval₂ (algebraMap k K) (fun i : s ↦ (i : K))
        (MvPolynomial.map e.toRingHom p) = 0
      rw [MvPolynomial.eval₂_map, show (algebraMap k K).comp e.toRingHom = algebraMap k' K from
        RingHom.ext fun a ↦ (he a).symm]
      simpa [MvPolynomial.aeval_def] using hp
    exact (MvPolynomial.map_injective (f := e.toRingHom) e.injective)
      (by simpa using hind.eq_zero_of_aeval_eq_zero _ hmap)
  · refine eq_top_iff.mpr fun y _ => ?_
    have hy : y ∈ IntermediateField.adjoin k s := by rw [hgen]; trivial
    refine IntermediateField.adjoin_induction (F := k) (E := K) (s := s)
      (motive := fun z _ ↦ z ∈ IntermediateField.adjoin k' s)
      (fun z hz ↦ IntermediateField.subset_adjoin k' s hz)
      (fun a ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      (fun _ _ h₁ ↦ inv_mem h₁) (fun _ _ _ _ h₁ h₂ ↦ mul_mem h₁ h₂) hy
    have hval : algebraMap k K a = algebraMap k' K (e.symm a) := by
      simpa using (he (e.symm a)).symm
    rw [hval]
    exact (IntermediateField.adjoin k' s).algebraMap_mem _

/-- Pure transcendence is invariant under isomorphisms of both fields. -/
theorem purelyTranscendental_of_ringEquiv {k k' K K' : Type*}
    [Field k] [Field k'] [Field K] [Field K'] [Algebra k K] [Algebra k' K']
    (e : k' ≃+* k) (E : K ≃+* K')
    (he : ∀ a : k', algebraMap k' K' a = E (algebraMap k K (e a)))
    (h : PurelyTranscendental k K) : PurelyTranscendental k' K' := by
  let _ := h
  let _ : Algebra k K' := ((E : K →+* K').comp (algebraMap k K)).toAlgebra
  exact purelyTranscendental_of_ringEquiv_base e he
    (AlgEquiv.purelyTranscendental (AlgEquiv.ofRingEquiv (f := E) (fun _ => rfl)))

/-- A field extension is purely transcendental if its algebra map is the composite of an
isomorphism, a ring map `m` and an isomorphism, where `m` corresponds to a purely transcendental
extension. -/
theorem purelyTranscendental_of_factorisation {E₁ E₂ : CommRingCat.{u}} {k L k₁ L₁ : Type u}
    [Field k] [Field L] [Field k₁] [Field L₁] [Algebra k L] [Algebra k₁ L₁]
    (b : CommRingCat.of k ⟶ E₁) (hb : Function.Bijective b.hom) (m : E₁ ⟶ E₂)
    (c : E₂ ⟶ CommRingCat.of L) (hc : Function.Bijective c.hom)
    (e₁ : E₁ ≃+* k₁) (e₂ : E₂ ≃+* L₁)
    (hm : ∀ z : E₁, e₂ (m.hom z) = algebraMap k₁ L₁ (e₁ z))
    (halg : ∀ a : k, algebraMap k L a = c.hom (m.hom (b.hom a)))
    (hPT : PurelyTranscendental k₁ L₁) : PurelyTranscendental k L := by
  refine purelyTranscendental_of_ringEquiv ((RingEquiv.ofBijective b.hom hb).trans e₁)
    (e₂.symm.trans (RingEquiv.ofBijective c.hom hc)) (fun a => ?_) hPT
  have h := hm (b.hom a)
  simp only [RingEquiv.coe_trans, Function.comp_apply, RingEquiv.coe_ofBijective]
  rw [halg a, ← h, e₂.symm_apply_apply]

end DCAG.Flatness

end
