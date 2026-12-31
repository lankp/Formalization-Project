/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteIntersection/Smooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.LocalRing
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing

/-!
# Smooth algebras over a field are local complete intersections

## Main results

* `isCompleteIntersection_of_isRegularLocalRing`: a regular local ring essentially of finite type
  over a field `k` is a complete intersection over `k`.
* `isLocalCompleteIntersection_of_smooth`: a smooth algebra over a field is a local complete
  intersection.

## References

* [Stacks Project, Tag 00T5](https://stacks.math.columbia.edu/tag/00T5)
-/

@[expose] public section

universe u v

open RingTheory.Sequence IsLocalRing

/-- An initial segment of a regular sequence is a regular sequence. -/
theorem RingTheory.Sequence.IsRegular.take {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {rs : List R} (h : IsRegular M rs) (c : ℕ) : IsRegular M (rs.take c) := by
  have hle : Ideal.ofList (rs.take c) ≤ Ideal.ofList rs :=
    Ideal.span_mono fun _ hx ↦ List.mem_of_mem_take hx
  refine ⟨?_, fun htop ↦ h.top_ne_smul (le_antisymm ?_ le_top)⟩
  · have h' := h.toIsWeaklyRegular
    rw [← List.take_append_drop c rs] at h'
    exact ((isWeaklyRegular_append_iff M _ _).mp h').1
  · exact htop.le.trans (Submodule.smul_mono_left hle)

/-- A regular local ring essentially of finite type over a field `k` is a complete intersection over
`k`. -/
theorem isCompleteIntersection_of_isRegularLocalRing (k : Type u) [Field k] (S : Type v)
    [CommRing S] [Algebra k S] [IsRegularLocalRing S] [Algebra.EssFiniteType k S] :
    IsCompleteIntersection k S := by
  obtain ⟨m, p, hp, f, hf⟩ := CompleteIntersection.exists_atPrime_surjective k S
  have hAreg : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_of_isLocalization p (Localization.AtPrime p)
  have hquot : IsRegularLocalRing (Localization.AtPrime p ⧸ RingHom.ker f) :=
    IsRegularLocalRing.of_ringEquiv
      (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toRingEquiv
  obtain ⟨xs, hxs, hlen, c, -, hcI, -⟩ :=
    IsRegularLocalRing.exists_ofList_eq_maximalIdeal_length_eq_spanFinrank_and_ofList_take_eq
      (RingHom.ker f) hquot
  have hreg : IsRegular (Localization.AtPrime p) xs :=
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (Localization.AtPrime p)).1 xs hxs hlen).1
  exact isCompleteIntersection_of_ker_eq_ofList hf (hreg.take c) hcI

/-- A smooth algebra over a field is a local complete intersection. -/
@[stacks 00T5]
theorem isLocalCompleteIntersection_of_smooth (k : Type u) [Field k] (S : Type v)
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] :
    IsLocalCompleteIntersection k S := by
  have : IsRegularRing S := Algebra.isRegularRing_of_smooth k S
  refine ((IsLocalCompleteIntersection.tfae k S).out 2 1).mp ?_
  intro q _ Sq _ _ _ _ _
  have : IsRegularLocalRing Sq := IsRegularRing.isRegularLocalRing_of_isLocalization q Sq
  have : Algebra.EssFiniteType S Sq := .of_isLocalization Sq q.primeCompl
  have : Algebra.EssFiniteType k Sq := Algebra.EssFiniteType.comp k S Sq
  exact isCompleteIntersection_of_isRegularLocalRing k Sq
