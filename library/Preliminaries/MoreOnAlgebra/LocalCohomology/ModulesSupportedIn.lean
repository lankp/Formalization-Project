/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/ModulesSupportedIn.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.LocalCohomology.SectionsWithSupport

/-!
# Modules supported in a subset of the spectrum

Let `T` be a subset of the spectrum of a commutative ring `A`.  An element of an `A`-module is a
section with support in `T` if and only if the zero locus of its annihilator lies in `T`.  All
elements are sections with support in `T` if and only if the support of the module lies in `T`.

## Main results

* `DCAG.LocalCohomology.mem_sectionsWithSupportIn_iff`: the first statement.
* `DCAG.LocalCohomology.sectionsWithSupportIn_eq_top_iff`: the second statement.
* `DCAG.LocalCohomology.exists_smul_eq_zero_of_mem_sectionsWithSupportIn`: a section with support in
  `T` is killed by an element outside a given prime that is not in `T`.

## References

* [Stacks Project, Tag 0EEZ](https://stacks.math.columbia.edu/tag/0EEZ)
* [Stacks Project, Tag 0EF9](https://stacks.math.columbia.edu/tag/0EF9)
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace DCAG.LocalCohomology

/-- If `I ≤ J`, then every element killed by a power of `J` is killed by a power of `I`. -/
private lemma primaryComponent_mono (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    {I J : Ideal A} (hIJ : I ≤ J) :
    J.primaryComponent M ≤ I.primaryComponent M := by
  intro x hx
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M J x).mp hx
  exact (Ideal.primaryComponent_mem M I x).mpr
    ⟨n, Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_right_mono hIJ n) hn⟩

/-- A section with support in `T` is killed by a power of an ideal whose zero locus lies in `T`. -/
private lemma exists_mem_primaryComponent {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {T : Set (PrimeSpectrum A)} {m : M} (hm : m ∈ sectionsWithSupportIn A T M) :
    ∃ I : Ideal A, PrimeSpectrum.zeroLocus (I : Set A) ⊆ T ∧ m ∈ I.primaryComponent M := by
  have hdir : Directed (· ≤ ·)
      fun I : {I : Ideal A // PrimeSpectrum.zeroLocus (I : Set A) ⊆ T} ↦ I.val.primaryComponent M :=
    fun I J ↦ ⟨⟨I.val * J.val, (PrimeSpectrum.zeroLocus_mul _ _).subset.trans
      (Set.union_subset I.property J.property)⟩, primaryComponent_mono A M Ideal.mul_le_left,
      primaryComponent_mono A M Ideal.mul_le_right⟩
  have : Nonempty {I : Ideal A // PrimeSpectrum.zeroLocus (I : Set A) ⊆ T} := ⟨⟨⊤, by simp⟩⟩
  rw [sectionsWithSupportIn, iSup_subtype', Submodule.mem_iSup_of_directed _ hdir] at hm
  obtain ⟨I, hI⟩ := hm
  exact ⟨I.val, I.property, hI⟩

/-- An element is a section with support in `T` if and only if the zero locus of its annihilator
lies in `T`. -/
@[simp]
theorem mem_sectionsWithSupportIn_iff (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) (M : Type v) [AddCommGroup M] [Module A M] (m : M) :
    m ∈ sectionsWithSupportIn A T M ↔
      PrimeSpectrum.zeroLocus (Ideal.torsionOf A M m : Set A) ⊆ T := by
  constructor
  · intro hm p hp
    obtain ⟨I, hIT, hmI⟩ := exists_mem_primaryComponent hm
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I m).mp hmI
    refine hIT fun a ha ↦ Ideal.IsPrime.mem_of_pow_mem inferInstance n ?_
    exact (PrimeSpectrum.mem_zeroLocus p _ |>.mp hp) (Ideal.mem_torsionOf_iff m (a ^ n) |>.mpr
      ((Submodule.mem_torsionBySet_iff _ _).mp hn ⟨a ^ n, Ideal.pow_mem_pow ha n⟩))
  · intro h
    rw [sectionsWithSupportIn]
    apply Submodule.mem_iSup_of_mem (Ideal.torsionOf A M m)
    apply Submodule.mem_iSup_of_mem h
    exact (Ideal.primaryComponent_mem M _ m).mpr ⟨1, by
      rw [Submodule.mem_torsionBySet_iff]
      intro a
      exact Ideal.mem_torsionOf_iff m (a : A) |>.mp (by simpa using a.property)⟩

/-- All elements of `M` are sections with support in `T` if and only if the support of `M` lies in
`T`. See also [EGA, IV 5.9.12]. -/
@[stacks 0EEZ "equivalence"]
theorem sectionsWithSupportIn_eq_top_iff (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) (M : Type v) [AddCommGroup M] [Module A M] :
    sectionsWithSupportIn A T M = ⊤ ↔ Module.support A M ⊆ T := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ top_unique fun m _ ↦
    (mem_sectionsWithSupportIn_iff A T M m).mpr fun p hp ↦
      h (Module.mem_support_iff_exists_annihilator.mpr
        ⟨m, by rwa [Ideal.annihilator_span_singleton_eq_torsionOf]⟩)⟩
  obtain ⟨m, hm⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  exact (mem_sectionsWithSupportIn_iff A T M m).mp (h ▸ Submodule.mem_top) fun a ha ↦
    hm (by simpa [Ideal.annihilator_span_singleton_eq_torsionOf] using ha)

/-- A section with support in `T` is killed by an element outside `q`, if the prime `q` is not in
`T`. -/
theorem exists_smul_eq_zero_of_mem_sectionsWithSupportIn {A : Type u} [CommRing A]
    {T : Set (PrimeSpectrum A)} {M : Type v} [AddCommGroup M] [Module A M] {x : M}
    (hx : x ∈ sectionsWithSupportIn A T M) {q : PrimeSpectrum A} (hq : q ∉ T) :
    ∃ t ∉ q.asIdeal, t • x = 0 := by
  rw [mem_sectionsWithSupportIn_iff] at hx
  by_contra h
  push Not at h
  exact hq (hx fun a ha ↦ by_contra fun hn ↦ h a hn ha)

end DCAG.LocalCohomology
