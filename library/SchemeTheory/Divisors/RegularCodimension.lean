/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.CohenMacaulayDivisor
public import SchemeTheory.Divisors.TorIndependentDivisor

/-!
# Closed subschemes given by a regular sequence

A closed subscheme has regular codimension $n$ if its ideal is generated at each of its points by a
regular sequence of length $n$. The zero locus of a regular section of a module of rank $n$ has this
property.

## Main definitions

* `AlgebraicGeometry.HasRegularCodimension`

## Main results

* `AlgebraicGeometry.hasRegularCodimension_iff_ringKrullDim`: on a Cohen–Macaulay scheme a closed
  subscheme given by $n$ equations has regular codimension $n$ if and only if it has codimension $n$
  at each point.
* `AlgebraicGeometry.HasRegularCodimension.of_isPullback`: regular codimensions do not change by a
  flat base change.
* `AlgebraicGeometry.HasRegularCodimension.isEffectiveCartierDivisor`: a closed subscheme of regular
  codimension two is a Cartier divisor in each hypersurface in which it is locally principal.

## References

* [Stacks Project, Tag 063J](https://stacks.math.columbia.edu/tag/063J)
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing DCAG.Divisors

universe u

namespace AlgebraicGeometry

variable {Y D : Scheme.{u}} (i : D ⟶ Y)

/-- The ideal of a closed subscheme $D$ of $Y$ is generated at each point of $D$ by a regular
sequence of length $n$. -/
@[expose] def HasRegularCodimension (n : ℕ) : Prop :=
  ∀ x : D, ∃ l : List (Y.presheaf.stalk (i x)), l.length = n ∧
    RingTheory.Sequence.IsRegular (Y.presheaf.stalk (i x)) l ∧
      IdealSheafData.stalk i.ker (i x) = Ideal.ofList l

variable {i} [IsClosedImmersion i]

/-- Generators of the ideal of a closed subscheme of a Cohen–Macaulay scheme are a regular sequence
if and only if the dimension of the local ring falls by their number. -/
theorem isRegular_iff_ringKrullDim_stalk (hY : IsCohenMacaulay Y) (x : D)
    {l : List (Y.presheaf.stalk (i x))}
    (hl : IdealSheafData.stalk i.ker (i x) = Ideal.ofList l) :
    RingTheory.Sequence.IsRegular (Y.presheaf.stalk (i x)) l ↔
      ringKrullDim (D.presheaf.stalk x) + l.length = ringKrullDim (Y.presheaf.stalk (i x)) := by
  obtain ⟨_, hCM⟩ := ((isCohenMacaulay_tfae_stalk Y).out 1 2).mp hY
  obtain ⟨_, hx⟩ := hCM (i x)
  have hm : ∀ r ∈ l, r ∈ maximalIdeal (Y.presheaf.stalk (i x)) := fun r hr ↦
    stalk_ker_le_maximalIdeal i x (hl ▸ Ideal.subset_span hr)
  rw [← ringKrullDim_eq_of_ringEquiv (stalkClosedImmersionEquiv i x), hl]
  exact (((isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).mp
    hx).isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim l hm).1

/-- On a Cohen–Macaulay scheme a closed subscheme given by $n$ equations has regular codimension $n$
if and only if it has codimension $n$ at each point. -/
theorem hasRegularCodimension_iff_ringKrullDim (hY : IsCohenMacaulay Y) {n : ℕ}
    (h : ∀ x : D, ∃ l : List (Y.presheaf.stalk (i x)), l.length = n ∧
      IdealSheafData.stalk i.ker (i x) = Ideal.ofList l) :
    HasRegularCodimension i n ↔ ∀ x : D,
      ringKrullDim (D.presheaf.stalk x) + n = ringKrullDim (Y.presheaf.stalk (i x)) := by
  refine forall_congr' fun x ↦ ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨l, rfl, hr, hl⟩
    exact (isRegular_iff_ringKrullDim_stalk hY x hl).1 hr
  · obtain ⟨l, rfl, hl⟩ := h x
    exact ⟨l, rfl, (isRegular_iff_ringKrullDim_stalk hY x hl).2 hd, hl⟩

/-- Regular codimensions do not change by a flat base change. -/
theorem HasRegularCodimension.of_isPullback {n : ℕ} (h : HasRegularCodimension i n)
    {Y' D' : Scheme.{u}} {i' : D' ⟶ Y'} {f : D' ⟶ D} {g : Y' ⟶ Y} [IsClosedImmersion i'] [Flat g]
    (sq : IsPullback f i' i g) : HasRegularCodimension i' n := by
  intro x
  have e : i'.ker = i.ker.comap g := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i g, ← sq.flip.isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso]
  have key (y : Y) (hy : y = i (f x)) : ∃ l : List (Y.presheaf.stalk y), l.length = n ∧
      RingTheory.Sequence.IsRegular (Y.presheaf.stalk y) l ∧
        IdealSheafData.stalk i.ker y = Ideal.ofList l := by
    subst hy
    exact h (f x)
  obtain ⟨l, hn, hr, hl⟩ := key (g (i' x)) (congr($sq.w x)).symm
  have hl' : IdealSheafData.stalk i'.ker (i' x) = Ideal.ofList (l.map (g.stalkMap (i' x)).hom) := by
    rw [e, stalk_comap, hl, Ideal.map_ofList]
  refine ⟨_, by rw [List.length_map, hn], ?_, hl'⟩
  let _ : Algebra (Y.presheaf.stalk (g (i' x))) (Y'.presheaf.stalk (i' x)) :=
    (g.stalkMap (i' x)).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (g (i' x))) (Y'.presheaf.stalk (i' x)) := Flat.stalkMap g _
  have hm : ∀ r ∈ l.map (g.stalkMap (i' x)).hom, r ∈ maximalIdeal (Y'.presheaf.stalk (i' x)) :=
    fun r hr ↦ stalk_ker_le_maximalIdeal i' x (hl' ▸ Ideal.subset_span hr)
  exact .of_isWeaklyRegular_of_mem_maximalIdeal (L := Y'.presheaf.stalk (i' x)) hm
    (hr.toIsWeaklyRegular.of_flat)

variable {H P : Scheme.{u}} {j : D ⟶ H} {ι : H ⟶ P} [IsClosedImmersion j] [IsClosedImmersion ι]

/-- The ideal at a point of a locally principal closed subscheme of a hypersurface. -/
theorem exists_stalk_ker_comp_eq (hι : IsLocallyPrincipal ι.ker) (hj : IsLocallyPrincipal j.ker)
    (x : D) : ∃ a b : P.presheaf.stalk (ι (j x)),
      IdealSheafData.stalk ι.ker (ι (j x)) = Ideal.span {a} ∧
      IdealSheafData.stalk j.ker (j x) = Ideal.span {(ι.stalkMap (j x)).hom b} ∧
      IdealSheafData.stalk (j ≫ ι).ker (ι (j x)) = Ideal.ofList [a, b] := by
  obtain ⟨a, -, ha⟩ := exists_stalk_ker_eq_span ι hι (j x)
  obtain ⟨c, -, hc⟩ := exists_stalk_ker_eq_span j hj x
  have hs := ι.stalkMap_surjective (j x)
  obtain ⟨b, rfl⟩ := hs c
  refine ⟨a, b, ha, hc, ?_⟩
  have h₁ : IdealSheafData.stalk (j ≫ ι).ker (ι (j x)) =
      (IdealSheafData.stalk j.ker (j x)).comap (ι.stalkMap (j x)).hom := by
    rw [IdealSheafData.stalk_ker_of_isClosedImmersion j x, RingHom.comap_ker,
      ← CommRingCat.hom_comp,
      ← Scheme.Hom.stalkMap_comp]
    exact IdealSheafData.stalk_ker_of_isClosedImmersion (j ≫ ι) x
  rw [h₁, hc, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective _ hs,
    ← RingHom.ker_eq_comap_bot, ← IdealSheafData.stalk_ker_of_isClosedImmersion ι (j x), ha,
    Ideal.ofList_cons, Ideal.ofList_singleton, sup_comm]

/-- If $a, b$ is a regular sequence, then $b$ is regular modulo $a$. -/
private theorem isRegular_of_isWeaklyRegular_pair {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Surjective φ) {a b : R} (ha : RingHom.ker φ = Ideal.span {a})
    (h : RingTheory.Sequence.IsWeaklyRegular R [a, b]) : _root_.IsRegular (φ b) := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at h
  have hq (z : R) : (Submodule.Quotient.mk z : QuotSMulTop a R) = 0 ↔ φ z = 0 := by
    rw [Submodule.Quotient.mk_eq_zero, ← RingHom.mem_ker, ha, ← Submodule.ideal_span_singleton_smul,
      smul_eq_mul, Ideal.mul_top]
  refine isLeftRegular_iff_isRegular.1 ((isLeftRegular_iff_right_eq_zero_of_mul).2 fun y hy ↦ ?_)
  obtain ⟨z, rfl⟩ := hφ y
  rw [← map_mul, ← hq] at hy
  exact (hq z).1 (h.2.right_eq_zero_of_smul hy)

/-- The two generators of the ideal of a closed subscheme of regular codimension two are a regular
sequence, whichever they are. -/
private theorem HasRegularCodimension.isRegular (hY : IsCohenMacaulay Y)
    (h : HasRegularCodimension i 2) (x : D) {a b : Y.presheaf.stalk (i x)}
    (hab : IdealSheafData.stalk i.ker (i x) = Ideal.ofList [a, b]) :
    RingTheory.Sequence.IsRegular (Y.presheaf.stalk (i x)) [a, b] := by
  obtain ⟨l, hn, hr, hl⟩ := h x
  rw [isRegular_iff_ringKrullDim_stalk hY x hab]
  rw [isRegular_iff_ringKrullDim_stalk hY x hl, hn] at hr
  exact hr

/-- A closed subscheme of regular codimension two in a Cohen–Macaulay scheme is an effective Cartier
divisor in each hypersurface in which it is locally principal. -/
theorem HasRegularCodimension.isEffectiveCartierDivisor (hP : IsCohenMacaulay P)
    (h : HasRegularCodimension (j ≫ ι) 2) (hι : IsLocallyPrincipal ι.ker)
    (hj : IsLocallyPrincipal j.ker) : IsEffectiveCartierDivisor j.ker := by
  obtain ⟨_, -⟩ := ((isCohenMacaulay_tfae_stalk P).out 1 2).mp hP
  have : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian ι
  refine isEffectiveCartierDivisor_of_stalk_regular_principal j.ker fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ : y ∈ Set.range j := j.support_ker.subset hy |> fun h ↦
    j.isClosedEmbedding.isClosed_range.closure_eq ▸ h
  obtain ⟨a, b, ha, hb, hab⟩ := exists_stalk_ker_comp_eq hι hj x
  refine ⟨_, isRegular_of_isWeaklyRegular_pair (ι.stalkMap_surjective (j x)) ?_
    (h.isRegular hP x hab).toIsWeaklyRegular, hb⟩
  rw [← ha, IdealSheafData.stalk_ker_of_isClosedImmersion ι (j x)]

/-- A hypersurface which contains a closed subscheme of regular codimension two as a locally
principal subscheme is not the whole scheme. -/
theorem HasRegularCodimension.not_isIso [Nonempty D] (hP : IsCohenMacaulay P)
    (h : HasRegularCodimension (j ≫ ι) 2) (hj : IsLocallyPrincipal j.ker) : ¬ IsIso ι := fun _ ↦ by
  have hι : IsLocallyPrincipal ι.ker := fun x ↦ by
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := P) (U := ⊤) (x := x) trivial
    refine ⟨⟨U, hU⟩, hx, 0, ?_⟩
    rw [Scheme.Hom.ker_eq_bot_of_isIso, Submodule.span_zero_singleton,
      Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  let x : D := Classical.arbitrary D
  obtain ⟨a, b, ha, -, hab⟩ := exists_stalk_ker_comp_eq hι hj x
  have : RingTheory.Sequence.IsWeaklyRegular (P.presheaf.stalk (ι (j x))) [a, b] :=
    (h.isRegular hP x hab).toIsWeaklyRegular
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at this
  have h₀ : a = 0 := by
    have h₁ : a ∈ IdealSheafData.stalk ι.ker (ι (j x)) := ha ▸ Ideal.mem_span_singleton_self a
    rw [IdealSheafData.stalk_ker_of_isClosedImmersion ι (j x), RingHom.mem_ker] at h₁
    exact (ConcreteCategory.bijective_of_isIso (ι.stalkMap (j x))).1 (h₁.trans (map_zero _).symm)
  exact one_ne_zero (this.1.right_eq_zero_of_smul
    (by rw [h₀, zero_smul] : a • (1 : P.presheaf.stalk _) = 0))

end AlgebraicGeometry
