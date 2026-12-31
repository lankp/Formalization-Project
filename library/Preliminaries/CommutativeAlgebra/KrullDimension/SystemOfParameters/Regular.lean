/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/KrullDimension/SystemOfParameters/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular systems of parameters

## Main definitions

* `IsLocalRing.IsRegularSystemOfParametersList`: a sequence of `dim R` elements of a local ring `R`
  that generates the maximal ideal.
* `IsLocalRing.HasRegularSystemOfParameters`: such a sequence exists.

## Main results

* `IsLocalRing.isRegularLocalRing_iff_hasRegularSystemOfParameters`: a Noetherian local ring is
  regular if and only if it has a regular system of parameters.

## References

* [Stacks Project, Tag 00KU](https://stacks.math.columbia.edu/tag/00KU)
-/

@[expose] public section

open IsLocalRing

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- A *regular system of parameters* of a local ring `(R, m)` is a sequence of `dim R` elements that
generates `m`. -/
@[stacks 00KU "(2)"]
def IsRegularSystemOfParametersList (rs : List R) : Prop :=
  Ideal.ofList rs = maximalIdeal R ∧ ringKrullDim R = rs.length

variable (R) in
/-- The local ring `R` has a regular system of parameters. -/
@[stacks 00KU "(2)"]
def HasRegularSystemOfParameters : Prop :=
  ∃ rs : List R, IsRegularSystemOfParametersList rs

/-- The entries of a regular system of parameters lie in the maximal ideal. -/
theorem IsRegularSystemOfParametersList.mem_maximalIdeal {rs : List R}
    (h : IsRegularSystemOfParametersList rs) {x : R} (hx : x ∈ rs) : x ∈ maximalIdeal R :=
  h.1 ▸ Ideal.subset_span hx

/-- A Noetherian local ring is regular if and only if it has a regular system of parameters. -/
theorem isRegularLocalRing_iff_hasRegularSystemOfParameters [IsNoetherianRing R] :
    IsRegularLocalRing R ↔ HasRegularSystemOfParameters R := by
  constructor
  · intro hR
    obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (maximalIdeal R))
    refine ⟨s.toList, ?_, ?_⟩
    · have : {r | r ∈ s.toList} = (s : Set R) := by ext; simp
      rw [Ideal.ofList, this]
      exact hspan
    · rw [← hR.spanFinrank_maximalIdeal, Finset.length_toList, hcard]
  · classical
    rintro ⟨rs, hgen, hdim⟩
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have hset : {r | r ∈ rs} = (rs.toFinset : Set R) := by ext; simp
    have hle : (maximalIdeal R).spanFinrank ≤ rs.length := by
      rw [← hgen, Ideal.ofList, hset]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite rs.toFinset.finite_toSet).trans ?_
      rw [Set.ncard_coe_finset]
      exact List.toFinset_card_le rs
    rw [hdim]
    exact_mod_cast hle

end IsLocalRing
