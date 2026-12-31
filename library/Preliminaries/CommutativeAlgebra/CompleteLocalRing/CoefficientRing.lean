/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/CoefficientRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Coefficient rings of a local ring

## Main definitions

* `LocalSubring.IsCoefficientRing`: a local subring `Λ` of a local ring `(R, 𝔪)` is a *coefficient
  ring* if it is complete with maximal ideal `Λ ∩ 𝔪 = pΛ`, where `p` is the characteristic of `R/𝔪`,
  and has the residue field of `R`.

## Implementation notes

The Stacks Project assumes that `R` is complete; the definition does not need it. For `p = 0` the
condition is `Λ ∩ 𝔪 = 0`, so that `Λ` is a field.

## References

* [StacksProject 0326](https://stacks.math.columbia.edu/tag/0326), Definition 10.160.4
-/

@[expose] public section

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- A local subring `Λ` of a local ring `(R, 𝔪)` is a *coefficient ring* if `Λ` is complete with
maximal ideal `Λ ∩ 𝔪`, the map of residue fields is an isomorphism, and `Λ ∩ 𝔪 = pΛ` for `p` the
characteristic of `R/𝔪`. -/
@[stacks 0326]
structure LocalSubring.IsCoefficientRing (Λ : LocalSubring R) : Prop where
  /-- The inclusion `Λ → R` is local, i.e. the maximal ideal of `Λ` is `Λ ∩ 𝔪`. -/
  isLocalHom : IsLocalHom Λ.toSubring.subtype
  /-- `Λ` is complete and separated for its maximal-ideal-adic topology, i.e. the canonical map
  `Λ → lim_n Λ/𝔪_Λ^n` is an isomorphism. -/
  isAdicComplete : IsAdicComplete (maximalIdeal Λ.toSubring) Λ.toSubring
  /-- The residue field of `Λ` maps isomorphically onto the residue field of `R`; the map is the
  one induced by the inclusion, and surjectivity is all that is asked, a ring homomorphism out of
  a field being injective. -/
  residueField_map_surjective :
    letI := isLocalHom
    Function.Surjective (ResidueField.map Λ.toSubring.subtype)
  /-- `Λ ∩ 𝔪 = pΛ`, where `p` is the characteristic of the residue field of `R`. -/
  comap_maximalIdeal_eq_span_ringChar :
    (maximalIdeal R).comap Λ.toSubring.subtype
      = Ideal.span {(ringChar (ResidueField R) : Λ.toSubring)}
