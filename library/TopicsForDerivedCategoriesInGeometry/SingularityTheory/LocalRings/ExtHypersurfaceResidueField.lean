/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateColimitResolution
public import Preliminaries.DividedPowerAlgebra.TateResolutionHomotopy
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ExtHypersurface

/-!
# Ext of the residue field over a hypersurface quotient: the Tate resolution

For a local ring $(Q, \mathfrak n, k)$ and a regular element $f \in \mathfrak n^2$, the Tate
resolution of $k$ over $Q$ carries a square-zero homotopy between $f$ and $0$ with coefficients in
$\mathfrak n$; hence
$\operatorname{Ext}^n_{Q/(f)}(k, k) \cong \bigoplus_{2i \le n} \operatorname{Ext}^{n-2i}_Q(k, k)$,
stated for lengths.

## Main results

* `IsLocalRing.length_ext_residueField_quotient_span_singleton_of_mem_sq`: the lengths.

## Implementation notes

The Tate resolution is AxiomMath's `DividedPowers.TateResolution.tateResolution` (Stacks 09PN).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 3.3.5 (2).

## Tags

Ext, hypersurface, Tate resolution
-/

@[expose] public section

universe u

open CategoryTheory Abelian IsLocalRing DividedPowers.TateResolution

namespace IsLocalRing

variable {Q : Type u} [CommRing Q] [IsLocalRing Q] (f : Q) [IsLocalRing (Q ⧸ Ideal.span {f})]

/-- The presentation of the residue field of $Q/(f)$ as a quotient of `Q`, with no polynomial
variables. -/
noncomputable def residueFieldQuotientPresentation :
    MvPolynomial PEmpty.{u + 1} Q →ₐ[Q] ResidueField (Q ⧸ Ideal.span {f}) :=
  MvPolynomial.aeval fun i ↦ i.elim

omit [IsLocalRing Q] in
/-- The map from `Q` to the residue field of $Q/(f)$ is surjective. -/
theorem algebraMap_residueField_quotient_surjective :
    Function.Surjective (algebraMap Q (ResidueField (Q ⧸ Ideal.span {f}))) :=
  (residue_surjective (R := Q ⧸ Ideal.span {f})).comp Ideal.Quotient.mk_surjective

omit [IsLocalRing Q] in
/-- The presentation `IsLocalRing.residueFieldQuotientPresentation` is surjective. -/
theorem residueFieldQuotientPresentation_surjective :
    Function.Surjective (residueFieldQuotientPresentation f) := fun c ↦ by
  obtain ⟨q, rfl⟩ := algebraMap_residueField_quotient_surjective f c
  exact ⟨MvPolynomial.C q, by simp [residueFieldQuotientPresentation]⟩

/-- The kernel of the map from `Q` to the residue field of $Q/(f)$ is the maximal ideal. -/
theorem ker_algebraMap_residueField_quotient :
    RingHom.ker (algebraMap Q (ResidueField (Q ⧸ Ideal.span {f}))) = maximalIdeal Q := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (Ideal.span {f}))
    Ideal.Quotient.mk_surjective
  ext a
  rw [RingHom.mem_ker, algebraMap_residueField_quotient_apply, residue_eq_zero_iff,
    mem_maximalIdeal, mem_maximalIdeal, map_mem_nonunits_iff]

/-- **[Avr98, Proposition 3.3.5 (2)] for the residue field.**  Let $(Q, \mathfrak n)$ be a local
ring, $f \in \mathfrak n^2$ a regular element and $R = Q/(f)$, with residue field `k`.  Then the
length of $\operatorname{Ext}^n_R(k, k)$ is the sum of the lengths of
$\operatorname{Ext}^j_Q(k, k)$ over the $j \le n$ with $j \equiv n \bmod 2$. -/
theorem length_ext_residueField_quotient_span_singleton_of_mem_sq (hf : IsSMulRegular Q f)
    (hf2 : f ∈ maximalIdeal Q ^ 2) (n : ℕ) :
    Module.length (Q ⧸ Ideal.span {f}) (Ext.{u}
        (ModuleCat.of (Q ⧸ Ideal.span {f}) (ResidueField (Q ⧸ Ideal.span {f})))
        (ModuleCat.of (Q ⧸ Ideal.span {f}) (ResidueField (Q ⧸ Ideal.span {f}))) n) =
      ∑ j ∈ Finset.range (n + 1), if (n + j) % 2 = 0 then
        Module.length Q (Ext.{u} (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f})))
          (ModuleCat.of Q (ResidueField (Q ⧸ Ideal.span {f}))) j) else 0 := by
  let T := tateResolution (residueFieldQuotientPresentation f)
    (residueFieldQuotientPresentation_surjective f)
  let : Ring T.A := T.ring
  let : Algebra Q T.A := T.algebra
  have hfree : ∀ j, Module.Free Q (T.grade j) := T.free
  obtain ⟨y, hyI, hy⟩ := T.exists_mem_smul_grade_one_differential_eq (maximalIdeal Q) f (by
    rw [ker_algebraMap_residueField_quotient, ← sq]
    exact hf2)
  have hy1 : y ∈ T.grade 1 := Submodule.smul_le_right hyI
  exact length_ext_residueField_quotient_span_singleton f (fun j ↦ T.grade j) T.differentialAt
    (T.mulLeftAt y hy1) T.augmentationAtZero
    (fun j ↦ LinearMap.range_le_ker_iff.mp (T.range_differentialAt_succ j).le)
    (T.mulLeftAt_comp_mulLeftAt y hy1) (T.differentialAt_mulLeftAt_zero y hy1 f hy)
    (T.differentialAt_mulLeftAt_succ y hy1 f hy)
    hf T.range_differentialAt_succ
    T.range_differentialAt_zero
    (T.surjective_augmentation_gradeZero (residueFieldQuotientPresentation_surjective f))
    (T.mulLeftAt_mem_smul_top (maximalIdeal Q) y hy1 hyI) n

end IsLocalRing
