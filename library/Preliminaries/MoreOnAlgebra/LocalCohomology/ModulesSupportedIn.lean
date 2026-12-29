/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/ModulesSupportedIn.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.RingTheory.Support
public import Preliminaries.MoreOnAlgebra.LocalCohomology.SectionsWithSupport
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.Tags.StacksAttribute

/-!
# Modules supported in a subset of the spectrum

For a subset `T` of the prime spectrum of a commutative ring `A`, the degree-zero sections with
support in `T` of an `A`-module `M` form the submodule `sectionsWithSupportIn A T M`, the union of
the `I`-power-torsion submodules over the closed subsets `V(I) ⊆ T`. This file identifies that
submodule elementwise — an element belongs to it exactly when the zero locus of its annihilator is
contained in `T` — and deduces that it is all of `M` exactly when `M` is supported in `T`. The
modules supported in `T` are then shown to form a Serre subcategory of `A`-modules which is closed
under arbitrary direct sums.

## Main results

* `DCAG.LocalCohomology.mem_sectionsWithSupportIn_iff` — an element is a section with support in
  `T` exactly when the zero locus of its annihilator is contained in `T`.
* `DCAG.LocalCohomology.sectionsWithSupportIn_eq_top_iff` — sections with support in `T` fill a
  module exactly when its support is contained in `T`.

## References

* [Stacks Project, Tag 0EEZ](https://stacks.math.columbia.edu/tag/0EEZ)
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace DCAG.LocalCohomology

/-- Power torsion is antitone in the ideal: an element killed by a power of `J` is killed by the
same power of any `I ≤ J`. -/
private lemma primaryComponent_mono (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    {I J : Ideal A} (hIJ : I ≤ J) :
    J.primaryComponent M ≤ I.primaryComponent M := by
  intro x hx
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M J x).mp hx
  exact (Ideal.primaryComponent_mem M I x).mpr
    ⟨n, Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_right_mono hIJ n) hn⟩

/-- An element is a section with support in `T` exactly when the zero locus of its annihilator
is contained in `T`. -/
@[simp]
theorem mem_sectionsWithSupportIn_iff (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) (M : Type v) [AddCommGroup M] [Module A M] (m : M) :
    m ∈ sectionsWithSupportIn A T M ↔
      PrimeSpectrum.zeroLocus (Ideal.torsionOf A M m : Set A) ⊆ T := by
  constructor
  · intro hm p hp
    have hdir : Directed (fun X Y : Submodule A M => X ≤ Y)
        (fun I : {I : Ideal A // PrimeSpectrum.zeroLocus (I : Set A) ⊆ T} =>
          I.val.primaryComponent M) := by
      intro I J
      exact ⟨⟨I.val * J.val, (PrimeSpectrum.zeroLocus_mul _ _).subset.trans
        (Set.union_subset I.property J.property)⟩, primaryComponent_mono A M Ideal.mul_le_left,
        primaryComponent_mono A M Ideal.mul_le_right⟩
    have : Nonempty {I : Ideal A // PrimeSpectrum.zeroLocus (I : Set A) ⊆ T} :=
      ⟨⟨⊤, by simp⟩⟩
    rw [sectionsWithSupportIn, iSup_subtype', Submodule.mem_iSup_of_directed _ hdir] at hm
    obtain ⟨I, hmI⟩ := hm
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I.val m).mp hmI
    refine I.property fun a ha => Ideal.IsPrime.mem_of_pow_mem inferInstance n ?_
    have hn' := (Submodule.mem_torsionBySet_iff _ _).mp hn
      ⟨a ^ n, Ideal.pow_mem_pow ha n⟩
    exact (PrimeSpectrum.mem_zeroLocus p _ |>.mp hp)
      (Ideal.mem_torsionOf_iff m (a ^ n) |>.mpr hn')
  · intro h
    rw [sectionsWithSupportIn]
    apply Submodule.mem_iSup_of_mem (Ideal.torsionOf A M m)
    apply Submodule.mem_iSup_of_mem h
    exact (Ideal.primaryComponent_mem M _ m).mpr ⟨1, by
      rw [Submodule.mem_torsionBySet_iff]
      intro a
      exact Ideal.mem_torsionOf_iff m (a : A) |>.mp (by simpa using a.property)⟩

/-- Degree-zero sections with support in `T` fill `M` if and only if the support of `M` is
contained in `T`. -/
@[stacks 0EEZ "equivalence", ega "IV 5.9.12" "affine module case"]
theorem sectionsWithSupportIn_eq_top_iff (A : Type u) [CommRing A]
    (T : Set (PrimeSpectrum A)) (M : Type v) [AddCommGroup M] [Module A M] :
    sectionsWithSupportIn A T M = ⊤ ↔ Module.support A M ⊆ T := by
  refine ⟨fun h p hp => ?_, fun h => top_unique fun m _ =>
    (mem_sectionsWithSupportIn_iff A T M m).mpr fun p hp =>
      h (Module.mem_support_iff_exists_annihilator.mpr
        ⟨m, by rwa [Ideal.annihilator_span_singleton_eq_torsionOf]⟩)⟩
  obtain ⟨m, hm⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  exact (mem_sectionsWithSupportIn_iff A T M m).mp (h ▸ Submodule.mem_top) fun a ha =>
    hm (by simpa [Ideal.annihilator_span_singleton_eq_torsionOf] using ha)

end DCAG.LocalCohomology
