/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.Localization
public import Preliminaries.CommutativeAlgebra.ProjectiveDimension.AuslanderBuchsbaum
public import Preliminaries.CommutativeAlgebra.Serre.Defs

/-!
# Modules of finite projective dimension at the associated primes of the ring

Let $R$ be a Noetherian ring and $M$ a finite $R$-module of finite projective dimension.  At an
associated prime $\mathfrak p$ of $R$ the local ring $R_{\mathfrak p}$ has depth zero, so
$M_{\mathfrak p}$ is free by the Auslander–Buchsbaum formula.

## Main results

* `Module.free_localizedModule_of_mem_associatedPrimes`: $M_{\mathfrak p}$ is free for every
  associated prime $\mathfrak p$ of $R$.

## Implementation notes

The Auslander–Buchsbaum formula is AxiomMath's `Module.projectiveDimension_add_depth_eq_depth_self`
(Stacks, Tag 090V); the bound on the projective dimension of a localization is AxiomMath's
`Module.projectiveDimension_localizedModule_le` (Stacks, Tag 00O8); the depth of a local ring
whose maximal ideal is associated to it is AxiomMath's
`Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.2.7.

## Tags

projective dimension, associated prime, depth, Auslander–Buchsbaum formula
-/

public section

open IsLocalRing

universe u

namespace Module

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A finite module of finite projective dimension over a Noetherian ring is free at every
associated prime of the ring ([Avr98, Proposition 1.2.7, proof]).  Rests on AxiomMath's
`Module.projectiveDimension_add_depth_eq_depth_self` (Stacks, Tag 090V). -/
theorem free_localizedModule_of_mem_associatedPrimes (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : Module.projectiveDimension R M ≠ ⊤) {p : Ideal R} [p.IsPrime]
    (hp : p ∈ associatedPrimes R R) :
    Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  rcases subsingleton_or_nontrivial (LocalizedModule p.primeCompl M) with h | h
  · exact Module.Free.of_subsingleton _ _
  have hdepth : Module.depth (Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) = 0 := by
    refine depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mpr ?_
    apply associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      p.primeCompl (Algebra.linearMap R (Localization.AtPrime p))
    simpa [Localization.AtPrime.under_maximalIdeal] using hp
  have hpd : Module.projectiveDimension (Localization.AtPrime p)
      (LocalizedModule p.primeCompl M) ≠ ⊤ := by
    obtain ⟨n, hn⟩ := (CategoryTheory.projectiveDimension_ne_top_iff _).mp hM
    exact ne_top_of_le_ne_top (fun h ↦ ENat.natCast_ne_top n (WithBot.coe_injective h))
      (Module.projectiveDimension_localizedModule_le p.primeCompl M n
        ((CategoryTheory.projectiveDimension_le_iff _ n).mpr hn))
  have hAB := Module.projectiveDimension_add_depth_eq_depth_self
    (R := Localization.AtPrime p) (LocalizedModule p.primeCompl M) hpd
  rw [hdepth] at hAB
  have hle : Module.projectiveDimension (Localization.AtPrime p)
      (LocalizedModule p.primeCompl M) ≤ 0 := by
    calc Module.projectiveDimension (Localization.AtPrime p) (LocalizedModule p.primeCompl M)
        ≤ _ := le_add_of_nonneg_right (WithBot.coe_nonneg.mpr zero_le)
      _ = 0 := hAB
  have hproj := CategoryTheory.projective_iff_hasProjectiveDimensionLT_one.mpr
    ((CategoryTheory.projectiveDimension_le_iff _ 0).mp hle)
  have : Module.Projective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    (IsProjective.iff_projective _).mpr hproj
  exact Module.free_of_flat_of_isLocalRing

end Module
