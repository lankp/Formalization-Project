/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ImmediateSpecialization
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.RingTheory.JacobsonPuncturedSpectrum.Basic

/-!
# Curves through a closed point which are not contained in a closed subset

Let `Y` be an integral scheme locally of finite type over a field, and let `z` be a closed point in
a closed subset `T` of `Y` which is not all of `Y`.  There is a curve in `Y` which contains `z` and
is not contained in `T`.

## Main results

* `IsLocalRing.exists_prime_notMem_forall_eq_maximalIdeal`: the closed points of the punctured
  spectrum of a Noetherian local ring in an open subset.
* `AlgebraicGeometry.Scheme.exists_isImmediateSpecialization_notMem`: immediate generalizations
  outside a closed subset.
* `AlgebraicGeometry.Scheme.topologicalKrullDim_vanishingIdeal_closure_singleton`: the closure of an
  immediate generalization of a closed point has dimension one.
* `AlgebraicGeometry.Scheme.exists_integral_curve_not_subset`: the curve.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.14.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 005U, 02IM and 0A21.
-/

public section

open CategoryTheory TopologicalSpace IsLocalRing

universe u

/-- Let `A` be a Noetherian local ring and `U` a nonempty open subset of its punctured spectrum.
Then `U` contains a closed point of the punctured spectrum, that is, a prime ideal such that the
maximal ideal is the only prime ideal strictly above it.

The punctured spectrum is a Jacobson space ([Stacks, Tag 02IM], in AxiomMath
`PrimeSpectrum.jacobsonSpace_compl_closedPoint`), and in such a space the closed points are dense
in every closed subset ([Stacks, Tag 005U]). -/
theorem IsLocalRing.exists_prime_notMem_forall_eq_maximalIdeal {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {U : Set (PrimeSpectrum A)} (hU : IsOpen U)
    (hne : U.Nonempty) (hcl : closedPoint A ∉ U) :
    ∃ p ∈ U, ∀ q : PrimeSpectrum A, p ⤳ q → q = p ∨ q = closedPoint A := by
  let S : Set (PrimeSpectrum A) := ({closedPoint A} : Set _)ᶜ
  have := PrimeSpectrum.jacobsonSpace_compl_closedPoint A
  obtain ⟨p, hp⟩ := hne
  have hpS : p ∈ S := fun h ↦ hcl (h ▸ hp)
  obtain ⟨q, hqU, hq⟩ := nonempty_inter_closedPoints (X := S) (Z := Subtype.val ⁻¹' U)
    ⟨⟨p, hpS⟩, hp⟩ (hU.preimage continuous_subtype_val).isLocallyClosed
  refine ⟨q, hqU, fun r hr ↦ or_iff_not_imp_right.2 fun hr' ↦ ?_⟩
  have h : (⟨r, hr'⟩ : S) ∈ closure {q} := by
    rw [← specializes_iff_mem_closure, ← Topology.IsInducing.subtypeVal.specializes_iff]
    exact hr
  rw [(mem_closedPoints_iff.1 hq).closure_eq] at h
  exact congrArg Subtype.val h

namespace AlgebraicGeometry.Scheme

/-- Let `z` be a point of a closed subset `T` of a locally Noetherian scheme, and suppose that a
point outside `T` specializes to `z`.  Then there is an immediate specialization to `z` from a
point outside `T`. -/
theorem exists_isImmediateSpecialization_notMem (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    {T : Set Y} (hT : IsClosed T) {y z : Y} (hyz : y ⤳ z) (hy : y ∉ T) (hz : z ∈ T) :
    ∃ x : Y, IsImmediateSpecialization x z ∧ x ∉ T := by
  let j := Y.fromSpecStalk z
  have hj : Topology.IsEmbedding j := IsPreimmersion.isEmbedding j
  have hjz : j (closedPoint _) = z := Y.fromSpecStalk_closedPoint
  obtain ⟨y', hy'⟩ : y ∈ Set.range j := (Y.range_fromSpecStalk (x := z)).symm ▸ hyz
  obtain ⟨p, hp, hq⟩ := exists_prime_notMem_forall_eq_maximalIdeal
    (A := Y.presheaf.stalk z) (U := j ⁻¹' Tᶜ) (hT.isOpen_compl.preimage j.continuous)
    ⟨y', show j y' ∉ T from hy'.symm ▸ hy⟩ fun h ↦ h (show j _ ∈ T from hjz.symm ▸ hz)
  refine ⟨j p, ⟨?_, fun h ↦ hp (show j p ∈ T from h.symm ▸ hz), fun w hpw hwz ↦ ?_⟩, hp⟩
  · exact (Y.range_fromSpecStalk (x := z)).subset ⟨p, rfl⟩
  · obtain ⟨w', rfl⟩ : w ∈ Set.range j := (Y.range_fromSpecStalk (x := z)).symm ▸ hwz
    rcases hq w' (hj.isInducing.specializes_iff.1 hpw) with h | h
    · exact .inl (congrArg j h)
    · exact .inr ((congrArg j h).trans hjz)

/-- Let `x` be an immediate generalization of a closed point `z` of a scheme locally of finite type
over a field.  Then the closure of `x` with its reduced structure has dimension one: this is the
dimension of its local ring at `z` ([Stacks, Tag 0A21]). -/
theorem topologicalKrullDim_vanishingIdeal_closure_singleton {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] {x z : Y} (hz : IsClosed ({z} : Set Y))
    (hxz : IsImmediateSpecialization x z) :
    topologicalKrullDim (IdealSheafData.vanishingIdeal (.closure {x})).subscheme = 1 := by
  let I := IdealSheafData.vanishingIdeal (.closure {x} : Closeds Y)
  have hr : Set.range I.subschemeι = closure {x} := IdealSheafData.range_subschemeι_vanishingIdeal _
  have hemb : Topology.IsClosedEmbedding I.subschemeι := I.subschemeι.isClosedEmbedding
  have : IrreducibleSpace I.subscheme :=
    IdealSheafData.irreducibleSpace_subscheme Y I (hr ▸ isIrreducible_singleton.closure)
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨y, hy⟩ : x ∈ Set.range I.subschemeι := hr ▸ subset_closure rfl
  obtain ⟨w, rfl⟩ : z ∈ Set.range I.subschemeι := hr ▸ hxz.1.mem_closure
  have hgen : genericPoint I.subscheme = y := by
    refine (IsGenericPoint.eq ?_ (genericPoint_spec _)).symm
    rw [isGenericPoint_def, hemb.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hy, ← hr, Set.preimage_range]
  have himm : IsImmediateSpecialization (genericPoint I.subscheme) w := by
    rw [← hy] at hxz
    exact hgen ▸ ⟨hemb.isInducing.specializes_iff.1 hxz.1, fun h ↦ hxz.2.1 (congrArg _ h),
      fun v h1 h2 ↦ (hxz.2.2 _ (h1.map hemb.continuous) (h2.map hemb.continuous)).imp
        (hemb.injective ·) (hemb.injective ·)⟩
  have hw : IsClosed ({w} : Set I.subscheme) := by
    simpa [Set.preimage, hemb.injective.eq_iff] using hz.preimage hemb.continuous
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k I.subscheme
      (I.subschemeι ≫ p) w,
    topologicalKrullDimAt_eq_krullDimOfRing_stalk k I.subscheme (I.subschemeι ≫ p) w hw,
    krullDimOfRing_stalk_eq_add_one_of_isImmediateSpecialization k I.subscheme
      (I.subschemeι ≫ p) _ w himm (Or.inl inferInstance)]
  change ringKrullDim I.subscheme.functionField + 1 = 1
  rw [ringKrullDim_eq_zero_of_field, zero_add]

/-- Let `Y` be an integral scheme locally of finite type over a field, `T` a closed subset, not all
of `Y`, and `z` a closed point of `Y` in `T`.  Then there is an integral closed subscheme `C` of
dimension one which contains `z` and is not contained in `T`.

The scheme `C` is the closure of an immediate generalization of `z` outside `T`, and its dimension
is that of its local ring at `z` ([Stacks, Tag 0A21]).  Without the condition on `T` this is
AxiomMath's `AlgebraicGeometry.exists_integral_closed_curve`. -/
theorem exists_integral_curve_not_subset {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] {z : Y} (hz : IsClosed ({z} : Set Y))
    {T : Set Y} (hT : IsClosed T) (hzT : z ∈ T) (hne : T ≠ Set.univ) :
    ∃ Z : Closeds Y, IsIntegral (IdealSheafData.vanishingIdeal Z).subscheme ∧
      topologicalKrullDim (IdealSheafData.vanishingIdeal Z).subscheme = 1 ∧ z ∈ Z ∧
      ¬ (Z : Set Y) ⊆ T := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hη : genericPoint Y ∉ T := fun h ↦ hne <| Set.eq_univ_of_univ_subset <|
    (genericPoint_spec Y).def ▸ closure_minimal (Set.singleton_subset_iff.2 h) hT
  obtain ⟨x, hxz, hxT⟩ := Y.exists_isImmediateSpecialization_notMem hT
    ((genericPoint_spec Y).specializes trivial) hη hzT
  have hr : Set.range (IdealSheafData.vanishingIdeal (.closure {x} : Closeds Y)).subschemeι =
      closure {x} := IdealSheafData.range_subschemeι_vanishingIdeal _
  have := IdealSheafData.irreducibleSpace_subscheme Y _ (hr ▸ isIrreducible_singleton.closure)
  exact ⟨.closure {x}, isIntegral_of_irreducibleSpace_of_isReduced _,
    topologicalKrullDim_vanishingIdeal_closure_singleton p hz hxz, hxz.1.mem_closure,
    fun h ↦ hxT (h (subset_closure rfl))⟩

end AlgebraicGeometry.Scheme
