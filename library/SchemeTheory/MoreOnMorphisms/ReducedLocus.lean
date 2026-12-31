/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/ReducedLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Constructible.MeetConstructible
public import Preliminaries.Topology.Noetherian.ConstructibleDichotomy
public import SchemeTheory.MoreOnFlatness.GeometricallyIntegral.OpenLocus

/-!
# Constructibility of the locus of fibres with a given property

Let `C` be an algebra of finite type over a Noetherian ring `A`, and `P` a property of rings that is
invariant under isomorphisms.

## Main definitions

* `Algebra.fibreLocus A C P`: the set of primes `p` of `A` such that `C ⊗[A] K` has the property `P`
  for all fields `K` over `A` with `ker (A → K) = p`.

## Main results

* `PrimeSpectrum.isConstructible_of_forall_exists_basicOpen`: a subset `E` of the spectrum of a
  Noetherian ring is constructible if for each prime `p` a nonempty basic open of `V(p)` is
  contained in `E` or disjoint from it.
* `Algebra.isConstructible_fibreLocus`: the fibre locus is constructible if, over each Noetherian
  domain, a nonempty basic open is contained in it or disjoint from it.

## References

* [Stacks Project, Tag 053Z](https://stacks.math.columbia.edu/tag/053Z)
* [Stacks Project, Tag 0579](https://stacks.math.columbia.edu/tag/0579)
* [Stacks Project, Tag 0576](https://stacks.math.columbia.edu/tag/0576)
-/

@[expose] public section

open Topology
open scoped TensorProduct

universe u

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- An irreducible closed subset of a prime spectrum is `V(p)` for one of its points `p`.  See also
[EGA 0, 16.1.1], [EGA I, 1.1.14]. -/
theorem exists_zeroLocus_eq_of_isIrreducible {Z : Set (PrimeSpectrum R)} (hirr : IsIrreducible Z)
    (hcl : IsClosed Z) : ∃ p : PrimeSpectrum R, p ∈ Z ∧ zeroLocus (p.asIdeal : Set R) = Z := by
  have hZeq : zeroLocus ((vanishingIdeal Z : Ideal R) : Set R) = Z :=
    (zeroLocus_vanishingIdeal_eq_closure Z).trans hcl.closure_eq
  exact ⟨⟨vanishingIdeal Z, isIrreducible_iff_vanishingIdeal_isPrime.mp hirr⟩,
    hZeq.le ((mem_zeroLocus _ _).mpr subset_rfl), hZeq⟩

/-- A subset `E` of the spectrum of a Noetherian ring is constructible if for each prime `p` there
is `f ∉ p` such that `V(p) ∩ D(f)` is contained in `E` or disjoint from `E`.  See also [EGA 0,
9.2.3], [SGA 1, IV 6.1]. -/
theorem isConstructible_of_forall_exists_basicOpen [IsNoetherianRing R] {E : Set (PrimeSpectrum R)}
    (h : ∀ p : PrimeSpectrum R, ∃ f : R, f ∉ p.asIdeal ∧
      (zeroLocus (p.asIdeal : Set R) ∩ (basicOpen f : Set (PrimeSpectrum R)) ⊆ E ∨
        Disjoint (zeroLocus (p.asIdeal : Set R) ∩ (basicOpen f : Set (PrimeSpectrum R))) E)) :
    IsConstructible E := by
  refine (isConstructible_iff_containsNonemptyOpenOf_or_not_isDenseIn E).mpr fun Z hZirr hZcl ↦ ?_
  obtain ⟨p, hpZ, hZeq⟩ := exists_zeroLocus_eq_of_isIrreducible hZirr hZcl
  obtain ⟨f, hf, hcase⟩ := h p
  have hpU : p ∈ (basicOpen f : Set (PrimeSpectrum R)) := hf
  rcases hcase with hsub | hdisj
  · exact Or.inl ⟨basicOpen f, (basicOpen f).isOpen, ⟨p, hpU, hpZ⟩,
      fun x ⟨hxU, hxZ⟩ ↦ ⟨hsub ⟨hZeq.ge hxZ, hxU⟩, hxZ⟩⟩
  · refine Or.inr fun hdense ↦ ?_
    have hEZ : E ∩ Z ⊆ Z \ (basicOpen f : Set (PrimeSpectrum R)) := fun x ⟨hxE, hxZ⟩ ↦
      ⟨hxZ, fun hxU ↦ Set.disjoint_left.mp hdisj ⟨hZeq.ge hxZ, hxU⟩ hxE⟩
    exact (closure_minimal hEZ (hZcl.sdiff (basicOpen f).isOpen) (hdense hpZ)).2 hpU

end PrimeSpectrum

namespace Algebra

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]

/-- The set of primes `p` of `A` such that `P (C ⊗[A] K)` for all fields `K` over `A` with `ker (A →
K) = p`. -/
def fibreLocus (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]
    (P : ∀ (R : Type u) [CommRing R], Prop) : Set (PrimeSpectrum A) :=
  {p | ∀ (K : Type u) [Field K] [Algebra A K],
    RingHom.ker (algebraMap A K) = p.asIdeal → P (C ⊗[A] K)}

/-- Let `K` be a ring over `A ⧸ I`.  The isomorphism `C ⊗[A] K ≅ ((A ⧸ I) ⊗[A] C) ⊗[A ⧸ I] K`. -/
noncomputable def quotientTensorEquiv (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]
    (I : Ideal A) (K : Type u) [CommRing K] [Algebra A K] [Algebra (A ⧸ I) K]
    [IsScalarTower A (A ⧸ I) K] :
    (C ⊗[A] K) ≃+* (((A ⧸ I) ⊗[A] C) ⊗[A ⧸ I] K) :=
  (((TensorProduct.comm A C K).toRingEquiv.trans
    (TensorProduct.cancelBaseChange A (A ⧸ I) (A ⧸ I) K C).symm.toRingEquiv).trans
    (TensorProduct.comm (A ⧸ I) K ((A ⧸ I) ⊗[A] C)).toRingEquiv)

/-- The fibre locus of `(A ⧸ I) ⊗[A] C` over `A ⧸ I` is the inverse image of the fibre locus of `C`
over `A`. -/
theorem mem_fibreLocus_quotient_iff {P : ∀ (R : Type u) [CommRing R], Prop}
    (hP : ∀ (R S : Type u) [CommRing R] [CommRing S], (R ≃+* S) → (P R ↔ P S)) (I : Ideal A)
    (q : PrimeSpectrum (A ⧸ I)) :
    q ∈ fibreLocus (A ⧸ I) ((A ⧸ I) ⊗[A] C) P ↔
      PrimeSpectrum.comap (algebraMap A (A ⧸ I)) q ∈ fibreLocus A C P := by
  have hIle : I ≤ Ideal.comap (algebraMap A (A ⧸ I)) q.asIdeal := fun x hx ↦ by
    rw [Ideal.mem_comap, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.asIdeal.zero_mem
  constructor
  · intro h K _ _ hker
    have hIK : ∀ a ∈ I, algebraMap A K a = 0 := fun a ha ↦
      RingHom.mem_ker.mp (hker ▸ hIle ha)
    let _ : Algebra (A ⧸ I) K := (Ideal.Quotient.lift I (algebraMap A K) hIK).toAlgebra
    have : IsScalarTower A (A ⧸ I) K := IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [Ideal.Quotient.algebraMap_eq]
      exact (Ideal.Quotient.lift_mk I (algebraMap A K) hIK).symm
    have hker' : RingHom.ker (algebraMap (A ⧸ I) K) = q.asIdeal := by
      refine Ideal.ext fun x ↦ ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker, ← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply A (A ⧸ I) K, ← RingHom.mem_ker, hker]
      simp [Ideal.mem_comap, Ideal.Quotient.algebraMap_eq]
    exact (hP _ _ (quotientTensorEquiv A C I K)).mpr (h K hker')
  · intro h K _ _ hker
    let _ : Algebra A K := ((algebraMap (A ⧸ I) K).comp (algebraMap A (A ⧸ I))).toAlgebra
    have : IsScalarTower A (A ⧸ I) K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hker' : RingHom.ker (algebraMap A K) =
        (PrimeSpectrum.comap (algebraMap A (A ⧸ I)) q).asIdeal := by
      rw [IsScalarTower.algebraMap_eq A (A ⧸ I) K, ← RingHom.comap_ker, hker,
        PrimeSpectrum.comap_asIdeal]
    exact (hP _ _ (quotientTensorEquiv A C I K)).mp (h K hker')

/-- Let `P` be a property of rings that is invariant under isomorphisms.  Suppose that for each
Noetherian domain `D` and `D`-algebra `T` of finite type, a nonempty basic open of `Spec D` is
contained in the fibre locus of `T` or disjoint from it.  Then the fibre locus of an algebra of
finite type over a Noetherian ring is constructible. -/
theorem isConstructible_fibreLocus {P : ∀ (R : Type u) [CommRing R], Prop}
    (hP : ∀ (R S : Type u) [CommRing R] [CommRing S], (R ≃+* S) → (P R ↔ P S))
    (hspread : ∀ (D T : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D] [CommRing T]
      [Algebra D T] [Algebra.FiniteType D T], ∃ f : D, f ≠ 0 ∧
        ((PrimeSpectrum.basicOpen f : Set (PrimeSpectrum D)) ⊆ fibreLocus D T P ∨
          Disjoint (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum D)) (fibreLocus D T P)))
    (A C : Type u) [CommRing A] [IsNoetherianRing A] [CommRing C] [Algebra A C]
    [Algebra.FiniteType A C] :
    IsConstructible (fibreLocus A C P) := by
  refine PrimeSpectrum.isConstructible_of_forall_exists_basicOpen fun p ↦ ?_
  have := p.isPrime
  obtain ⟨g, hg0, hgcase⟩ := hspread (A ⧸ p.asIdeal) ((A ⧸ p.asIdeal) ⊗[A] C)
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective g
  have hrange : Set.range (PrimeSpectrum.comap (algebraMap A (A ⧸ p.asIdeal))) =
      PrimeSpectrum.zeroLocus (p.asIdeal : Set A) := by
    rw [Ideal.Quotient.algebraMap_eq, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
    simp [Ideal.mk_ker]
  have key : ∀ x ∈ PrimeSpectrum.zeroLocus (p.asIdeal : Set A) ∩
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)),
      ∃ q ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (A ⧸ p.asIdeal))),
        PrimeSpectrum.comap (algebraMap A (A ⧸ p.asIdeal)) q = x := fun x ⟨hxZ, hxU⟩ ↦ by
    obtain ⟨q, rfl⟩ := hrange ▸ hxZ
    refine ⟨q, ?_, rfl⟩
    simpa only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, ← hf, PrimeSpectrum.comap_asIdeal,
      Ideal.mem_comap, Ideal.Quotient.algebraMap_eq] using hxU
  refine ⟨f, fun hfp ↦ hg0 (hf ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hfp), ?_⟩
  rcases hgcase with hsub | hdisj
  · refine Or.inl fun x hx ↦ ?_
    obtain ⟨q, hq, rfl⟩ := key x hx
    exact (mem_fibreLocus_quotient_iff hP _ q).mp (hsub hq)
  · refine Or.inr (Set.disjoint_left.mpr fun x hx hxE ↦ ?_)
    obtain ⟨q, hq, rfl⟩ := key x hx
    exact Set.disjoint_left.mp hdisj hq ((mem_fibreLocus_quotient_iff hP _ q).mpr hxE)

/-- The geometrically reduced fibre locus is the fibre locus of the property of being reduced. -/
theorem geometricallyReducedFibreLocus_eq_fibreLocus (A C : Type u) [CommRing A] [CommRing C]
    [Algebra A C] :
    geometricallyReducedFibreLocus A C = fibreLocus A C (fun R _ ↦ IsReduced R) := rfl

end Algebra
