/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/Locus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# The quasi-finite locus of a finite type ring map is open

## Main definitions

* `quasiFiniteLocus`: the set of primes of `S` at which the `R`-algebra `S` is quasi-finite.

## Main results

* `exists_basicOpen_subset_quasiFiniteLocus`: every point of the quasi-finite locus of a finite
  type ring map has a basic open neighbourhood contained in the locus.
* `isOpen_quasiFiniteLocus`: the quasi-finite locus of a finite type ring map is open.
-/

@[expose] public section

open Algebra

/-- The set of points of `Spec S` at which the `R`-algebra `S` is quasi-finite. -/
def quasiFiniteLocus (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Set (PrimeSpectrum S) :=
  { p | Algebra.QuasiFiniteAt R p.asIdeal }

/-- If an `R`-algebra `S` of finite type is quasi-finite at `q`, then it is quasi-finite at all
points of some basic open neighbourhood of `q`. See also [EGA, III 4.4.3], [SGA, 3 V 7.3]. -/
lemma exists_basicOpen_subset_quasiFiniteLocus
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (q : PrimeSpectrum S) (hq : Algebra.QuasiFiniteAt R q.asIdeal) :
    ∃ r : S, r ∉ q.asIdeal ∧
      ∀ p : PrimeSpectrum S, r ∉ p.asIdeal → Algebra.QuasiFiniteAt R p.asIdeal := by
  have hZMT : ZariskisMainProperty R q.asIdeal :=
    have : Algebra.QuasiFiniteAt R q.asIdeal := hq
    ZariskisMainProperty.of_finiteType _
  obtain ⟨S', hS'fg, r, hrq, hbij⟩ :=
    hZMT.exists_fg_and_exists_notMem_and_awayMap_bijective _
  have hS'fin : Module.Finite R S' := ⟨(Submodule.fg_top _).mpr hS'fg⟩
  have hAwayS' : Algebra.QuasiFinite R (Localization.Away r) := .trans _ S' _
  have hAway : Algebra.QuasiFinite R (Localization.Away r.val) :=
    .of_surjective_algHom (Localization.awayMapₐ S'.val r) hbij.right
  refine ⟨r.val, hrq, fun p hrp ↦ ?_⟩
  let f : Localization.Away r.val →ₐ[S] Localization.AtPrime p.asIdeal :=
    IsLocalization.liftAlgHom (M := .powers r.val) (f := Algebra.ofId _ _) <| by
      simpa [Submonoid.mem_powers_iff] using
        (IsLocalization.map_units (M := p.asIdeal.primeCompl)
          (Localization.AtPrime p.asIdeal) ⟨r.val, hrp⟩).pow
  refine .of_forall_exists_mul_mem_range (f.restrictScalars R) fun x ↦ ?_
  obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl x
  exact ⟨algebraMap _ _ s, by simpa using IsLocalization.map_units _ ⟨s, hs⟩,
    algebraMap _ _ x, by simp⟩

/-- The quasi-finite locus of an algebra of finite type is open. See also [EGA, III 4.4.10],
[EGA, IV 13.1.4], [EGA, III 4.4.3], [SGA, 3 V 7.3]. -/
@[stacks 00QA]
theorem isOpen_quasiFiniteLocus
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S] :
    IsOpen (quasiFiniteLocus R S) := by
  refine isOpen_iff_forall_mem_open.mpr fun q hq ↦ ?_
  obtain ⟨r, hrq, hr⟩ := exists_basicOpen_subset_quasiFiniteLocus R S q hq
  exact ⟨(PrimeSpectrum.basicOpen r : Set (PrimeSpectrum S)),
    fun p hp ↦ hr p ((PrimeSpectrum.mem_basicOpen r p).mp hp), (PrimeSpectrum.basicOpen r).isOpen,
    (PrimeSpectrum.mem_basicOpen r q).mpr hrq⟩
