/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/ConnectedGenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.TorsionFree
public import SchemeTheory.MoreOnMorphisms.Basic

/-!
# Connected generic fibres over a discrete valuation ring

## Main results

* `AlgebraicGeometry.connectedSpace_fiber_bot_of_isReduced_fiber_closedPoint`: a connected flat
  scheme over a discrete valuation ring with reduced closed fibre has connected generic fibre.

## References

* [Stacks Project, Tag 055J](055J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- Let `r` be a nonzerodivisor of `A` with `A / r` reduced.  Then each idempotent of `A_r` comes
from an idempotent of `A`. -/
private lemma lift_idempotent {A : Type u} [CommRing A] (r : A)
    (hr : r ∈ nonZeroDivisors A) [_root_.IsReduced (A ⧸ Ideal.span {r})]
    {B : Type v} [CommRing B] [Algebra A B] [IsLocalization.Away r B]
    (e : B) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ algebraMap A B a = e := by
  have hinj : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (Submonoid.powers_le.mpr hr)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r e
  induction n generalizing a with
  | zero =>
    rw [pow_zero, mul_one] at ha
    refine ⟨a, ?_, ha.symm⟩
    apply hinj
    simpa only [map_mul, ← ha] using he.eq
  | succ n ih =>
    have haa : a * a = r ^ (n + 1) * a := by
      apply hinj
      simp only [map_mul, map_pow, ← ha]
      calc
        (e * algebraMap A B r ^ (n + 1)) * (e * algebraMap A B r ^ (n + 1)) =
            (e * e) * algebraMap A B r ^ (n + 1) * algebraMap A B r ^ (n + 1) := by ring
        _ = algebraMap A B r ^ (n + 1) * (e * algebraMap A B r ^ (n + 1)) := by rw [he]; ring
    have hqa : Ideal.Quotient.mk (Ideal.span {r}) a = 0 := by
      refine IsNilpotent.eq_zero ⟨2, ?_⟩
      rw [pow_two, ← map_mul, haa, map_mul, map_pow]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r)]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqa)
    refine ih b ((IsLocalization.Away.algebraMap_isUnit (S := B) r).mul_right_cancel ?_)
    rw [mul_assoc, ← pow_succ, ha, hb, map_mul, mul_comm]

private lemma closure_image_of_preimage {T : Type*} {S : Type*}
    [TopologicalSpace S] (g : T → S) (hg : DenseRange g)
    {s : Set T} {t : Set S} (ht : IsClopen t) (h : g ⁻¹' t = s) :
    closure (g '' s) = t := by
  rw [← h, Set.image_preimage_eq_inter_range]
  exact subset_antisymm (closure_minimal Set.inter_subset_left ht.isClosed)
    (fun x hx ↦ ht.isOpen.inter_closure ⟨hx, hg x⟩)

/-- For a nonzerodivisor `r`, the image of `Spec A_r` in `Spec A` is dense. -/
private lemma denseRange_comap_away {A : Type u} [CommRing A] {r : A}
    (hr : r ∈ nonZeroDivisors A) :
    DenseRange (PrimeSpectrum.comap (algebraMap A (Localization.Away r))) := by
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp
      (IsLocalization.injective _ (Submonoid.powers_le.mpr hr))]
  exact bot_le

private lemma isClopen_closure_image_comap {A : Type u} [CommRing A] (r : A)
    (hr : r ∈ nonZeroDivisors A) [_root_.IsReduced (A ⧸ Ideal.span {r})]
    {s : Set (PrimeSpectrum (Localization.Away r))} (hs : IsClopen s) :
    IsClopen (closure (PrimeSpectrum.comap (algebraMap A (Localization.Away r)) '' s)) := by
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  obtain ⟨a, ha, hea⟩ := lift_idempotent r hr e he
  have hc : IsClopen (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨a, ha, rfl⟩
  rwa [closure_image_of_preimage _ (denseRange_comap_away hr) hc (by
    change (PrimeSpectrum.basicOpen (algebraMap A (Localization.Away r) a) :
      Set (PrimeSpectrum (Localization.Away r))) = _
    rw [hea])]

open scoped TensorProduct

private lemma reduced_quotient_of_reduced_fiber
    {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    [IsReduced ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiber
      (IsLocalRing.closedPoint R))] :
    _root_.IsReduced (A ⧸ Ideal.span {algebraMap R A π}) := by
  let m := IsLocalRing.maximalIdeal R
  let e : (Spec.map (CommRingCat.ofHom (algebraMap R A))).fiber
      (IsLocalRing.closedPoint R) ≅ Spec (.of (m.Fiber A)) :=
    Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R A (IsLocalRing.closedPoint R))
  have : IsReduced (Spec (.of (m.Fiber A))) :=
    isReduced_of_isOpenImmersion e.inv
  have : _root_.IsReduced (m.Fiber A) := (affine_isReduced_iff (.of (m.Fiber A))).mp inferInstance
  let k : (R ⧸ m) ≃ₐ[R] m.ResidueField := AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom R (R ⧸ m) m.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField m)
  let l : A ⊗[R] (R ⧸ m) ≃ₐ[R] m.Fiber A :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := R) (A₁ := A)) k).trans
      (Algebra.TensorProduct.comm R A m.ResidueField)
  have : _root_.IsReduced (A ⧸ m.map (algebraMap R A)) := isReduced_of_injective
    (l.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A m).toRingEquiv.toRingHom)
    (l.injective.comp (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A m).injective)
  have hm : m.map (algebraMap R A) = Ideal.span {algebraMap R A π} := by
    dsimp [m]
    rw [hπ, Ideal.map_span, Set.image_singleton]
  rwa [hm] at this

private lemma basicOpen_uniformizer {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) :
    (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum R)) =
      {⟨⊥, inferInstance⟩} := by
  ext x
  change π ∉ x.asIdeal ↔ x = ⟨⊥, inferInstance⟩
  constructor
  · intro hx
    apply PrimeSpectrum.ext
    by_contra h
    obtain ⟨m, hm, huniq⟩ :=
      (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).mp inferInstance |>.2
    have heq : x.asIdeal = IsLocalRing.maximalIdeal R :=
      (huniq _ ⟨h, x.isPrime⟩).trans
        (huniq _ ⟨IsDiscreteValuationRing.not_a_field R, inferInstance⟩).symm
    apply hx
    rw [heq, hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  · rintro rfl
    exact hπ.ne_zero

/-- For `φ : R → A` and a uniformizer `π` of `R`, the image of `Spec A_π` in `Spec A` is the inverse
image of the generic point. -/
private lemma range_comap_away_eq {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {A : CommRingCat.{u}} (φ : CommRingCat.of R ⟶ A) :
    Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (φ.hom π)))) =
      Spec.map φ ⁻¹' ({⟨⊥, inferInstance⟩} : Set ↥(Spec (CommRingCat.of R))) := by
  rw [PrimeSpectrum.localization_away_comap_range _ (φ.hom π)]
  exact congrArg (Set.preimage (PrimeSpectrum.comap φ.hom)) (basicOpen_uniformizer hπ)

/-- Let `j : Y → X` and `g : Z → Y` be continuous, and let the image of `g` be the inverse image of
`U ⊆ X`.  Then the inverse image in `Y` of a clopen subset of `U` is the image of a clopen subset of
`Z`. -/
private lemma exists_isClopen_preimage_image_eq {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {U : Set X} {j : Y → X} {g : Z → Y}
    (hj : Continuous j) (hg : Continuous g) (h : Set.range g = j ⁻¹' U) {s : Set U}
    (hs : IsClopen s) :
    ∃ t : Set Z, IsClopen t ∧ j ⁻¹' (Subtype.val '' s) = g '' t := by
  let q : Z → U := fun z ↦ ⟨j (g z), h.le ⟨z, rfl⟩⟩
  have hq : Continuous q := (hj.comp hg).subtype_mk _
  refine ⟨q ⁻¹' s, hs.preimage hq, Set.ext fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨z, rfl⟩ := h.ge (show j x ∈ U from hxy ▸ y.2)
    have hz : q z = y := Subtype.ext hxy.symm
    exact ⟨z, show q z ∈ s from hz ▸ hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨q z, hz, rfl⟩

/-- Let `X` be flat over `R` with reduced closed fibre.  In each affine chart, the generic fibre is
dense and the closure of a clopen subset of the generic fibre is clopen. -/
private lemma affine_generic_closure
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Flat f]
    [IsReduced (f.fiber (IsLocalRing.closedPoint R))]
    (j : Spec A ⟶ X) [IsOpenImmersion j] :
    let U := f ⁻¹' ({⟨⊥, inferInstance⟩} : Set ↥(Spec (CommRingCat.of R)))
    Dense (j ⁻¹' U) ∧ ∀ s : Set U, IsClopen s →
      IsClopen (j ⁻¹' closure (Subtype.val '' s)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  let : Algebra R A := φ.hom.toAlgebra
  have : Module.Flat R A := RingHom.flat_algebraMap_iff.mp
    (Flat.SpecMap_iff.mp (by rw [hφ]; infer_instance))
  have hr : algebraMap R A π ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_left.mpr fun a ha ↦
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero)
      (by simpa [Algebra.smul_def] using ha)
  have : IsReduced ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiber
      (IsLocalRing.closedPoint R)) := by
    change IsReduced ((Spec.map φ).fiber _)
    rw [hφ]
    exact isReduced_fiber_comp j f _
  have : _root_.IsReduced (A ⧸ Ideal.span {algebraMap R A π}) :=
    reduced_quotient_of_reduced_fiber π hπ.maximalIdeal_eq
  have hj : Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (algebraMap R A π)))) =
      j ⁻¹' (f ⁻¹' ({⟨⊥, inferInstance⟩} : Set ↥(Spec (CommRingCat.of R)))) :=
    (range_comap_away_eq hπ φ).trans (congrArg (fun h : Spec A ⟶ Spec (.of R) ↦
      h ⁻¹' ({⟨⊥, inferInstance⟩} : Set ↥(Spec (CommRingCat.of R)))) hφ)
  refine ⟨hj ▸ denseRange_comap_away hr, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := exists_isClopen_preimage_image_eq j.continuous
    (PrimeSpectrum.localization_away_isOpenEmbedding _ (algebraMap R A π)).continuous hj hs
  rw [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous, hst]
  exact isClopen_closure_image_comap _ hr ht

/-- Let `X` be connected and flat over a discrete valuation ring, with reduced closed fibre.  Then
the generic fibre is connected.  See also [EGA IV, 15.5.6], [EGA IV, 18.9.7]. -/
@[stacks 055J]
theorem connectedSpace_fiber_bot_of_isReduced_fiber_closedPoint
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Flat f] [ConnectedSpace X]
    [IsReduced (f.fiber (IsLocalRing.closedPoint R))] :
    ConnectedSpace (f.fiber (⟨⊥, inferInstance⟩ : PrimeSpectrum R)) := by
  let U : Set X := f ⁻¹' ({⟨⊥, inferInstance⟩} : Set ↥(Spec (CommRingCat.of R)))
  have H (i : X.affineOpenCover.I₀) := affine_generic_closure f (X.affineOpenCover.f i)
  have hd : Dense U := by
    intro x
    obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
    exact (X.affineCover.f i).continuous.closure_preimage_subset U ((H i).1 y)
  have : ConnectedSpace U := by
    refine connectedSpace_iff_clopen.mpr ⟨hd.nonempty.to_subtype, fun s hs ↦ ?_⟩
    have hc : IsClopen (closure (Subtype.val '' s) : Set X) := by
      refine ⟨isClosed_closure, ?_⟩
      rw [X.affineCover.isOpenCover_opensRange.isOpen_iff_inter]
      intro i
      rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
      exact (X.affineCover.f i).isOpenEmbedding.isOpenMap _ ((H i).2 s hs).isOpen
    have heq : Subtype.val ⁻¹' closure (Subtype.val '' s) = s := by
      rw [← IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hs.isClosed.closure_eq]
    exact (isClopen_iff.mp hc).imp (fun h ↦ by rw [← heq, h, Set.preimage_empty])
      fun h ↦ by rw [← heq, h, Set.preimage_univ]
  exact (f.fiberHomeo _).connectedSpace_iff.mpr inferInstance

end AlgebraicGeometry
