/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.FittingIdeals.RelativeDifferentialsStalk
import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Regular
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.StrictNormalCrossings.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.TestModuleStalk
import Preliminaries.CommutativeAlgebra.HilbertSamuel.Dimension
import Preliminaries.CommutativeAlgebra.Length.FlatLocalHom
import Preliminaries.CommutativeAlgebra.LocalCompleteIntersection.FlatAscent
import Preliminaries.CommutativeAlgebra.NormTrace
import Preliminaries.CommutativeAlgebra.RegularLocalRing.ParameterProduct
import Preliminaries.MoreOnAlgebra.Branches.Completion.PuncturedSpectrum
import Preliminaries.MoreOnAlgebra.Catenary.Formal
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.AlgebraicCurves.JacobianCriterion
import SchemeTheory.AlgebraicCurves.NodalUnramifiedSingularSubscheme
import SchemeTheory.AlgebraicCurves.NodeStalkCompleteIntersection
import SchemeTheory.AlgebraicCurves.Variety.Curve.RamificationAlgebraicClosure
import SchemeTheory.Divisors.StrictNormalCrossings.Component
import SchemeTheory.Divisors.StrictNormalCrossings.StalkIdeal
import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
import SchemeTheory.MorphismsOfSchemes.NormalCrossings.StalkIdeal
import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoCriteria
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.FieldExtension
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
import SchemeTheory.Varieties.ClosedPointFinrank
import SchemeTheory.Varieties.Geometrically.ReducedBaseChange
import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
import SchemeTheory.Varieties.ProperSectionsGeom.Basic
import SchemeTheory.Varieties.SeparatingPointsTangentVectors.Basic
import SchemeTheory.Varieties.Smooth.RegularStalk
import SchemeTheory.Varieties.Smooth.SmoothLocus

/-!
# The local equations of a strict normal crossings divisor

Let `Y` be a regular Noetherian scheme.  A reduced divisor on `Y` is given by the set `T` of the
generic points of its components.

## Main results

* `AlgebraicGeometry.hasStrictNormalCrossingsSupport_iff`: it is a strict normal crossings divisor
  if and only if, at every point, the components through this point have local equations which form
  part of a regular system of parameters.
* `AlgebraicGeometry.HasStrictNormalCrossingsSupport.mono`: a reduced divisor whose support is
  contained in a strict normal crossings divisor is a strict normal crossings divisor.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.5 (2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00NQ, 0AG0, 0AG8 and 0BI9.
-/

public section

open CategoryTheory TopologicalSpace Order IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} [IsNoetherian Y] {T : Set Y} {Z : Closeds Y}

/-- A reduced divisor on a Noetherian scheme has only finitely many components. -/
theorem finite_of_coe_eq_biUnion_closure (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) : T.Finite := by
  obtain ⟨S, hS, hcl, hirr, hZS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
  have := hS.to_subtype
  refine (Set.finite_range fun C : S ↦ (hirr C C.2).genericPoint).subset fun t ht ↦ ?_
  have htZ : t ∈ (Z : Set Y) := hZ ▸ Set.mem_biUnion ht (subset_closure rfl)
  obtain ⟨C, hC, htC⟩ := Set.mem_sUnion.1 (hZS ▸ htZ)
  have hg := (hirr C hC).isGenericPoint_genericPoint (hcl C hC)
  have hgZ : (hirr C hC).genericPoint ∈ (Z : Set Y) := hZS ▸ Set.mem_sUnion.2 ⟨C, hC, hg.mem⟩
  obtain ⟨t', ht', hs⟩ := Set.mem_iUnion₂.1 (hZ ▸ hgZ)
  have hs' := specializes_iff_mem_closure.2 hs
  have hgt := hg.specializes htC
  obtain rfl := eq_of_specializes_of_coheight_le_one (hs'.trans hgt) (hT _ ht').ge (hT _ ht).le
  exact ⟨⟨C, hC⟩, (hgt.antisymm hs').eq⟩

/-- The components of `Z` through `y` have local equations at `y` which form part of a regular
system of parameters `rs` of the local ring: the embedding `e` chooses a member of `rs` for every
component. -/
private theorem exists_embedding_of_hasStrictNormalCrossingsSupport
    (hT : ∀ t ∈ T, coheight t = 1) (hfin : T.Finite) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (h : HasStrictNormalCrossingsSupport Z) {y : Y} (hy : y ∈ Z) :
    ∃ (rs : List (Y.presheaf.stalk y)) (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length),
      IsRegularSystemOfParametersList rs ∧ ∀ t : {t : T // t.1 ⤳ y},
        IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
          Ideal.span {rs.get (e t)} := by
  have := hfin.to_subtype
  have := Fintype.ofFinite {t : T // t.1 ⤳ y}
  obtain ⟨hreg, rs, r, hrs, hgen, -, hr, hst⟩ :=
    DCAG.Divisors.exists_isSystemOfParameters_stalk_eq_of_isStrictNormalCrossingsDivisor _ h y
      (by rwa [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal])
  have hp : IsRegularSystemOfParametersList rs := ⟨hgen, hrs.2⟩
  let P (t : {t : T // t.1 ⤳ y}) : Ideal (Y.presheaf.stalk y) :=
    IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y
  have hP (t) : (P t).IsPrime := isPrime_stalk_vanishingIdeal_closure t.2
  have hinf : ⨅ t, P t = Ideal.span {(rs.take r).prod} :=
    (stalk_vanishingIdeal_eq_iInf hfin hZ y).symm.trans hst
  have key (t) : ∃ i : Fin rs.length, P t = Ideal.span {rs.get i} := by
    have h1 : (rs.take r).prod ∈ P t :=
      iInf_le P t (hinf ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨x, hx, hxt⟩ := ((hP t).multiset_prod_mem_iff_exists_mem (rs.take r)).1
      (by rwa [Multiset.prod_coe])
    obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_of_mem_take hx)
    have h2 : (Ideal.span {rs.get i}).IsPrime :=
      (Ideal.span_singleton_prime (hp.prime_get i).ne_zero).2 (hp.prime_get i)
    have h3 : ⨅ t, P t ≤ Ideal.span {rs.get i} := by
      rw [hinf, Ideal.span_singleton_le_span_singleton]
      exact List.dvd_prod hx
    rw [← Finset.inf_univ_eq_iInf] at h3
    obtain ⟨t', -, ht'⟩ := (Ideal.IsPrime.inf_le' h2).1 h3
    have h4 : Ideal.span {rs.get i} ≤ P t := (Ideal.span_singleton_le_iff_mem _).2 hxt
    have h5 := eq_of_specializes_of_coheight_le_one
      (specializes_of_stalk_vanishingIdeal_closure_le t'.2 t.2 (ht'.trans h4))
      (hT _ t'.1.2).ge (hT _ t.1.2).le
    obtain rfl : t' = t := Subtype.ext (Subtype.ext h5)
    exact ⟨i, le_antisymm ht' h4⟩
  choose e he using key
  refine ⟨rs, ⟨e, fun t t' hte ↦ ?_⟩, hp, he⟩
  have h1 : P t = P t' := by rw [he, he, hte]
  exact Subtype.ext (Subtype.ext (eq_of_specializes_of_coheight_le_one
    (specializes_of_stalk_vanishingIdeal_closure_le t.2 t'.2 h1.le) (hT _ t.1.2).ge
      (hT _ t'.1.2).le))

/-- The ideal of `Z` at a point `y` is generated by the product of the local equations of the
components through `y`. -/
private theorem stalk_eq_span_prod (hfin : T.Finite) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    {y : Y} [IsRegularLocalRing (Y.presheaf.stalk y)] {rs : List (Y.presheaf.stalk y)}
    (hp : IsRegularSystemOfParametersList rs) [Fintype {t : T // t.1 ⤳ y}]
    (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length)
    (he : ∀ t : {t : T // t.1 ⤳ y},
      IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
        Ideal.span {rs.get (e t)}) :
    IdealSheafData.stalk (vanishingIdeal Z) y = Ideal.span {∏ t, rs.get (e t)} := by
  rw [stalk_vanishingIdeal_eq_iInf hfin hZ, ← hp.iInf_span_singleton_get e]
  exact iInf_congr he

/-- **Remark 9.5 (2)** (`rem:vanishing-divisors`), the local equations of a strict normal crossings
divisor.

Source statement: "Let $Y$ be a regular Noetherian scheme.  A reduced divisor $D$ on $Y$ is a strict
normal crossings divisor if, and only if, it satisfies the following condition.  For every
$y \in Y$, the components of $D$ through $y$ have local equations at $y$ which form part of a
regular system of parameters of $\mathcal{O}_{Y,y}$."

The components of `D` are the closures of the points of a set `T` of points of codimension one, and
`Z` is the support of `D`.  The regular system of parameters is the list `rs`, and `e` chooses in it
a local equation for every component through `y`.  For a `ℚ`-divisor `D` take the support of the
coefficients for `T`, by `AlgebraicGeometry.AlgebraicCycle.coe_closedSupport`. -/
@[paper Lan26m "rem:vanishing-divisors" "(2, local equations)"]
theorem hasStrictNormalCrossingsSupport_iff (hY : IsRegular Y) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) :
    HasStrictNormalCrossingsSupport Z ↔ ∀ y : Y, ∃ (rs : List (Y.presheaf.stalk y))
      (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length), IsRegularSystemOfParametersList rs ∧
        ∀ t : {t : T // t.1 ⤳ y},
          IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
            Ideal.span {rs.get (e t)} := by
  have hfin := finite_of_coe_eq_biUnion_closure hT hZ
  have := hfin.to_subtype
  have hreg := ((isRegular_tfae Y).out 1 2 rfl rfl).1 hY |>.2
  refine ⟨fun h y ↦ ?_, fun h ↦ ⟨?_, fun z ↦ ?_⟩⟩
  · by_cases hy : y ∈ Z
    · exact exists_embedding_of_hasStrictNormalCrossingsSupport hT hfin hZ h hy
    · have := hreg y
      obtain ⟨rs, hrs⟩ := isRegularLocalRing_iff_hasRegularSystemOfParameters.1 (hreg y)
      have : IsEmpty {t : T // t.1 ⤳ y} := ⟨fun t ↦ hy (by
        rw [← SetLike.mem_coe, hZ]
        exact Set.mem_biUnion t.1.2 (specializes_iff_mem_closure.1 t.2))⟩
      exact ⟨rs, Function.Embedding.ofIsEmpty, hrs, isEmptyElim⟩
  · classical
    refine DCAG.Divisors.isEffectiveCartierDivisor_of_forall_stalk _ fun y _ ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    have := hreg y
    have := IsRegularLocalRing.isDomain (Y.presheaf.stalk y)
    have := Fintype.ofFinite {t : T // t.1 ⤳ y}
    obtain ⟨rs, e, hp, he⟩ := h y
    exact ⟨⟨U, hU⟩, hy, ∏ t, rs.get (e t), mem_nonZeroDivisors_of_ne_zero
      (Finset.prod_ne_zero_iff.2 fun t _ ↦ (hp.prime_get _).ne_zero),
      (IdealSheafData.stalk_eq_map_germ _ y ⟨U, hU⟩ hy).symm.trans
        (stalk_eq_span_prod hfin hZ hp e he)⟩
  · have hz₀ := hreg ((vanishingIdeal Z).subschemeι z)
    have := Fintype.ofFinite {t : T // t.1 ⤳ (vanishingIdeal Z).subschemeι z}
    obtain ⟨rs, e, hp, he⟩ := h ((vanishingIdeal Z).subschemeι z)
    obtain ⟨ys, hys, hle, hprod⟩ := hp.exists_perm_prod_take_eq e
    have hz : (vanishingIdeal Z).subschemeι z ∈ (Z : Set Y) := by
      rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal Z,
        ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    obtain ⟨t, ht, htz⟩ := Set.mem_iUnion₂.1 (hZ ▸ hz)
    refine ⟨hz₀, ys, _, ⟨?_, hys.2⟩, hys.1, Fintype.card_pos_iff.2
      ⟨⟨⟨t, ht⟩, specializes_iff_mem_closure.2 htz⟩⟩, hle, ?_⟩
    · rw [hys.1]
      exact (maximalIdeal.isMaximal _).isPrime.radical
    · rw [IdealSheafData.ker_stalkMap_subschemeι_eq_stalk, stalk_eq_span_prod hfin hZ hp e he,
        hprod]

/-- **Remark 9.5 (2)** (`rem:vanishing-divisors`), smaller divisors.

Source statement: "In particular, a reduced divisor whose support is contained in a strict normal
crossings divisor is a strict normal crossings divisor."

The divisors are given by the sets `T` and `T'` of the generic points of their components, as in
`AlgebraicGeometry.hasStrictNormalCrossingsSupport_iff`. -/
@[paper Lan26m "rem:vanishing-divisors" "(2, smaller divisors)"]
theorem HasStrictNormalCrossingsSupport.mono (hY : IsRegular Y) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) {T' : Set Y} (hT' : ∀ t ∈ T', coheight t = 1)
    {Z' : Closeds Y} (hZ' : (Z' : Set Y) = ⋃ t ∈ T', closure {t}) (hle : Z' ≤ Z)
    (h : HasStrictNormalCrossingsSupport Z) : HasStrictNormalCrossingsSupport Z' := by
  have hsub : T' ⊆ T := fun t ht ↦ by
    have htZ : t ∈ (Z : Set Y) := hle (by
      rw [← SetLike.mem_coe, hZ']
      exact Set.mem_biUnion ht (subset_closure rfl))
    obtain ⟨t', ht', hs⟩ := Set.mem_iUnion₂.1 (hZ ▸ htZ)
    exact eq_of_specializes_of_coheight_le_one (specializes_iff_mem_closure.2 hs) (hT _ ht').ge
      (hT' _ ht).le ▸ ht'
  refine (hasStrictNormalCrossingsSupport_iff hY hT' hZ').2 fun y ↦ ?_
  obtain ⟨rs, e, hp, he⟩ := (hasStrictNormalCrossingsSupport_iff hY hT hZ).1 h y
  exact ⟨rs, ⟨fun t ↦ e ⟨⟨t.1.1, hsub t.1.2⟩, t.2⟩, fun t t' htt ↦ Subtype.ext (Subtype.ext
    (congrArg (fun s ↦ s.1.1) (e.injective htt)))⟩, hp, fun t ↦ he ⟨⟨t.1.1, hsub t.1.2⟩, t.2⟩⟩

end AlgebraicGeometry
