/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionDirectImage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.DeligneSystemTriangleExtensionCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import Preliminaries.SheavesOfModules.BlowupAmpleFamily.Coproduct
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.Varieties.NumericalIntersections.PositivityZeroDim
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedInvariance
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Skyscraper

/-!
# The direct image along an open and closed immersion of schemes

Let `j : X ⟶ Y` be a proper open immersion of schemes, with `Y` Noetherian.  Then
`Rj_* : Dᵇ_coh(X) ⥤ Dᵇ_coh(Y)` is exact and fully faithful, it is an equivalence if `j` is an
isomorphism, and it is not an equivalence if `j` is not surjective.  For an automorphism `σ` of `Y`
that moves a closed point, `Rσ_*` is not isomorphic to the identity functor.  Both cases occur over
a field `k` for `Y = T ⨿ T`, with `T` any nonempty proper scheme over `k`.

## Main definitions

* `DCAG.Examples.pushforwardDbCoh`: the functor `Rj_* : Dᵇ_coh(X) ⥤ Dᵇ_coh(Y)`.

## Main results

* `DCAG.Examples.derivedSupp_skyscraperObj`: the support of the structure sheaf of a closed
  point.
* `DCAG.Examples.full_and_faithful_pushforwardDbCoh`,
  `DCAG.Examples.isEquivalence_pushforwardDbCoh`,
  `DCAG.Examples.not_isEquivalence_pushforwardDbCoh`,
  `DCAG.Examples.linear_pushforwardDbCoh` and
  `DCAG.Examples.isEmpty_pushforwardDbCoh_iso_id`: the properties of `Rj_*`.
* `DCAG.Examples.exists_fullyFaithful_and_not_isEquivalence`: the inclusion of one of two
  copies of `T`.
* `DCAG.Examples.exists_isEquivalence_and_isEmpty_iso_id`: the exchange of two copies
  of `T`.
* `DCAG.Examples.isLocalCompleteIntersection_coprod`: `T ⨿ T` is a local complete
  intersection if `T` is.

### Hypotheses shown to hold together

* [Lan26l, Theorem 1.2]: an exact `k`-linear equivalence `Dᵇ_coh(Y₁) ⥤ Dᵇ_coh(Y₂)` for proper
  schemes over a field, which is not the identity functor.
* [Lan26l, Corollary 1.4]: an exact fully faithful `k`-linear functor `Dᵇ_coh(Y₁) ⥤ Dᵇ_coh(Y₂)`
  which is not an equivalence, for proper schemes over a field, with `Y₂` a local complete
  intersection.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Theorem 1.2 and
  Corollary 1.4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.CompleteIntersection DCAG.AlgebraicGeometry.AffinePushforwardTExactness

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard

section General

variable {X Y : Scheme.{u}} (j : X ⟶ Y)

/-- The direct image `Rj_*`, as a functor `Dᵇ_coh(X) ⥤ Dᵇ_coh(Y)`, for a proper morphism `j` to a
Noetherian scheme.  It is AxiomMath's `AlgebraicGeometry.properPushforwardBoundedCoherent`. -/
abbrev pushforwardDbCoh [IsNoetherian Y] [IsProper j] :
    BoundedCoherentDerived X ⥤ BoundedCoherentDerived Y :=
  properPushforwardBoundedCoherent j

variable [IsNoetherian Y] [IsProper j]

instance : (pushforwardDbCoh j).CommShift ℤ :=
  let := commShift_derivedPushforward j.toLRSHom.toShHom
  inferInstanceAs (((boundedCoherentDerived Y).lift ((boundedCoherentDerived X).ι ⋙
    derivedPushforwardModules j) _).CommShift ℤ)

instance : (pushforwardDbCoh j).IsTriangulated :=
  let := commShift_derivedPushforward j.toLRSHom.toShHom
  have := isTriangulated_derivedPushforward j.toLRSHom.toShHom
  inferInstanceAs (((boundedCoherentDerived Y).lift ((boundedCoherentDerived X).ι ⋙
    derivedPushforwardModules j) _).IsTriangulated)

/-- The direct image along a morphism of schemes over `k` is `k`-linear. -/
theorem linear_pushforwardDbCoh {k : Type u} [Field k] (f : Y ⟶ Spec (.of k)) (g : X ⟶ Spec (.of k))
    (hg : j ≫ f = g) :
    letI := modulesLinearOverField k g
    letI := modulesLinearOverField k f
    (pushforwardDbCoh j).Linear k := by
  let _ := modulesLinearOverField k g
  let _ := modulesLinearOverField k f
  have : (derivedPushforwardModules j).Linear k :=
    derivedPushforward_linear k (Over.homMk j hg : Over.mk g ⟶ Over.mk f)
  exact ⟨fun φ r ↦ (boundedCoherentDerived Y).ι.map_injective
    ((derivedPushforwardModules j).map_smul r φ.hom)⟩

/-- The direct image along an open immersion which is proper is fully faithful on `Dᵇ_coh`. -/
theorem full_and_faithful_pushforwardDbCoh [IsOpenImmersion j] :
    (pushforwardDbCoh j).Full ∧ (pushforwardDbCoh j).Faithful := by
  let h : (derivedPushforwardModules j).FullyFaithful :=
    (DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction
      j).fullyFaithfulROfIsIsoCounit
  have := h.full
  have := h.faithful
  exact ⟨inferInstance, inferInstance⟩

omit [AlgebraicGeometry.IsNoetherian Y] [IsProper j] in
/-- The support of the restriction of an object along an open immersion `j` is the preimage of the
support. -/
theorem derivedSupp_restrictFunctor [IsOpenImmersion j] (N : DerivedCategory Y.Modules) :
    Scheme.Modules.derivedSupp ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj N) =
      j ⁻¹' Scheme.Modules.derivedSupp N := by
  simp_rw [Scheme.Modules.derivedSupp_eq_iUnion, Set.preimage_iUnion]
  exact Set.iUnion_congr fun i ↦
    AlgebraicGeometry.supp_homology_restrictFunctor_mapDerivedCategory
      j N i

/-- The support of the structure sheaf of a closed point `y`, as an object of the derived category,
is `{y}`. -/
theorem derivedSupp_skyscraperObj {Y : Scheme.{u}} {y : Y} (hy : IsClosed ({y} : Set Y)) :
    Scheme.Modules.derivedSupp (skyscraperObj Y y) = {y} := by
  have hs : Scheme.Modules.derivedSupp (skyscraperObj Y y) ⊆ {y} := fun x hx ↦ by
    by_contra hxy
    let V : Y.Opens := ⟨{y}ᶜ, hy.isOpen_compl⟩
    have hV := isZero_restrictFunctor_mapDerivedCategory_skyscraperObj y hy V (by simp [V])
    rw [Scheme.Modules.isZero_iff_derivedSupp_eq_empty, derivedSupp_restrictFunctor] at hV
    exact Set.eq_empty_iff_forall_notMem.1 hV ⟨x, hxy⟩ hx
  refine (Set.subset_singleton_iff_eq.1 hs).resolve_left fun h ↦ ?_
  have := Scheme.isClosedImmersion_fromSpecResidueField hy
  have h0 := ((Scheme.Modules.isZero_iff_derivedSupp_eq_empty _).2 h).of_iso
    (skyscraperObjIsoSingle y hy).symm
  have hq := DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit
    (Spec (Y.residueField y))
  have h1 := SheafOfModules.supp_eq_empty_of_isZero
    (isZero_of_isZero_pushforward_of_isAffineHom
      (Y.fromSpecResidueField y) _ hq (IsZero.of_full_of_faithful_of_isZero
        (DerivedCategory.singleFunctor Y.Modules 0) _ h0))
  exact Set.empty_ne_univ (h1.symm.trans (supp_unit_eq_univ _))

/-- If the open immersion `j` is an isomorphism, then `Rj_*` is an equivalence. -/
theorem isEquivalence_pushforwardDbCoh [IsIso j] : (pushforwardDbCoh j).IsEquivalence := by
  have ⟨_, _⟩ := full_and_faithful_pushforwardDbCoh j
  let adj := DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction j
  have : (pushforwardDbCoh j).EssSurj := ⟨fun N ↦ by
    let M : BoundedCoherentDerived X := ⟨_, mem_boundedCoherentDerived_restrict j N.obj N.property⟩
    let L := (Scheme.Modules.restrictFunctor j).mapDerivedCategory
    have : IsIso (L.map (adj.unit.app N.obj)) :=
      isIso_of_comp_hom_eq_id _ (adj.left_triangle_components N.obj)
    have : IsIso (adj.unit.app N.obj) := by
      obtain ⟨C, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle (adj.unit.app N.obj)
      refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 ?_
      have hC := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).2 this
      rw [Scheme.Modules.isZero_iff_derivedSupp_eq_empty]
      refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
      obtain ⟨x, rfl⟩ := j.surjective y
      refine Set.eq_empty_iff_forall_notMem.1
        ((Scheme.Modules.isZero_iff_derivedSupp_eq_empty _).1 hC) x ?_
      exact (derivedSupp_restrictFunctor j C).symm ▸ hy
    exact ⟨M, ⟨(boundedCoherentDerived Y).ι.preimageIso (asIso (adj.unit.app N.obj)).symm⟩⟩⟩
  exact { }

/-- If `j` is an open immersion which is proper and not surjective, then `Rj_*` is not an
equivalence: the structure sheaf of a closed point outside the image of `j` is not in the essential
image. -/
theorem not_isEquivalence_pushforwardDbCoh [IsOpenImmersion j] (hj : Set.range j ≠ Set.univ) :
    ¬ (pushforwardDbCoh j).IsEquivalence := by
  intro h
  obtain ⟨y, hy, hyc⟩ := j.isOpenEmbedding.isOpen_range.isClosed_compl.exists_closed_singleton
    (Set.nonempty_compl.2 hj)
  let N : BoundedCoherentDerived Y :=
    ⟨skyscraperObj Y y, derivedCategoryBBounded_isCoherent_skyscraperObj y hyc⟩
  let A := (pushforwardDbCoh j).objPreimage N
  let e : (derivedPushforwardModules j).obj A.obj ≅ N.obj :=
    (boundedCoherentDerived Y).ι.mapIso ((pushforwardDbCoh j).objObjPreimageIso N)
  let adj := DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction j
  have hN : IsZero ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj N.obj) := by
    rw [Scheme.Modules.isZero_iff_derivedSupp_eq_empty, derivedSupp_restrictFunctor,
      derivedSupp_skyscraperObj hyc]
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx⟩
  have hA : IsZero A.obj := hN.of_iso ((asIso (adj.counit.app A.obj)).symm ≪≫
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory.mapIso e)
  have h0 : IsZero N.obj := ((derivedPushforwardModules j).map_isZero hA).of_iso e.symm
  rw [Scheme.Modules.isZero_iff_derivedSupp_eq_empty, derivedSupp_skyscraperObj hyc] at h0
  exact Set.singleton_ne_empty y h0

/-- Let `σ` be an automorphism of a Noetherian scheme that moves a closed point `y`.  Then `Rσ_*` is
not isomorphic to the identity functor of `Dᵇ_coh`. -/
theorem isEmpty_pushforwardDbCoh_iso_id (σ : Y ⟶ Y) [IsIso σ] {y : Y}
    (hy : IsClosed ({y} : Set Y)) (hσ : σ y ≠ y) : IsEmpty (pushforwardDbCoh σ ≅ 𝟭 _) := by
  refine ⟨fun e ↦ hσ ?_⟩
  let N : BoundedCoherentDerived Y :=
    ⟨skyscraperObj Y y, derivedCategoryBBounded_isCoherent_skyscraperObj y hy⟩
  let adj := DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction σ
  have h := Scheme.Modules.derivedSupp_eq_of_iso ((asIso (adj.counit.app N.obj)).symm ≪≫
    (Scheme.Modules.restrictFunctor σ).mapDerivedCategory.mapIso
      ((boundedCoherentDerived Y).ι.mapIso (e.app N)))
  rw [derivedSupp_restrictFunctor] at h
  have hN : Scheme.Modules.derivedSupp N.obj = {y} := derivedSupp_skyscraperObj hy
  have h' : ({y} : Set Y) = σ ⁻¹' {y} := hN ▸ h
  exact h'.subset rfl

end General

/-! ### Two copies of a proper scheme over a field -/

section TwoCopies

variable {k : Type u} [Field k] {T : Scheme.{u}} (f : T ⟶ Spec (.of k))

/-- Two copies of a local complete intersection are a local complete intersection. -/
theorem isLocalCompleteIntersection_coprod [IsLocallyNoetherian T] [IsLocallyNoetherian (T ⨿ T)]
    (hT : T.IsLocalCompleteIntersection) : (T ⨿ T).IsLocalCompleteIntersection := by
  intro x
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ : (∃ t : T, (coprod.inl : T ⟶ T ⨿ T) t = x) ∨
      ∃ t : T, (coprod.inr : T ⟶ T ⨿ T) t = x := by
    have h : Set.range _ ∪ Set.range _ = Set.univ := (isCompl_range_inl_inr T T).sup_eq_top
    exact h.symm.subset (Set.mem_univ x)
  · exact LocalCompleteIntersection.isCompleteIntersectionRing_of_ringEquiv
      (asIso ((coprod.inl : T ⟶ T ⨿ T).stalkMap t)).commRingCatIsoToRingEquiv.symm (hT t)
  · exact LocalCompleteIntersection.isCompleteIntersectionRing_of_ringEquiv
      (asIso ((coprod.inr : T ⟶ T ⨿ T).stalkMap t)).commRingCatIsoToRingEquiv.symm (hT t)

variable [IsProper f] [Nonempty T]

include f in
/-- Let `T` be a nonempty proper scheme over a field `k`, and `i : T ⟶ T ⨿ T` the inclusion of one
of two copies.  Then `Ri_* : Dᵇ_coh(T) ⥤ Dᵇ_coh(T ⨿ T)` is an exact fully faithful `k`-linear
functor between the categories of proper schemes over `k`, and not an equivalence.  If `T` is a
local complete intersection, then so is `T ⨿ T` (`isLocalCompleteIntersection_coprod`). -/
theorem exists_fullyFaithful_and_not_isEquivalence :
    IsProper (coprod.desc f f) ∧
    ∃ (Φ : BoundedCoherentDerived T ⥤ BoundedCoherentDerived (T ⨿ T)) (_ : Φ.CommShift ℤ),
      Φ.IsTriangulated ∧ Φ.Full ∧ Φ.Faithful ∧
        (letI := modulesLinearOverField k f
         letI := modulesLinearOverField k (coprod.desc f f)
         Φ.Linear k) ∧ ¬ Φ.IsEquivalence := by
  have hP := isProper_coprodDesc f f
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (coprod.desc f f)
  have := DCAG.BlowupAmpleFamily.isClosedImmersion_inl (A := T) (B := T)
  have ⟨h₁, h₂⟩ := full_and_faithful_pushforwardDbCoh (coprod.inl : T ⟶ T ⨿ T)
  refine ⟨hP, pushforwardDbCoh coprod.inl, inferInstance, inferInstance, h₁, h₂,
    linear_pushforwardDbCoh _ _ _ (coprod.inl_desc f f), not_isEquivalence_pushforwardDbCoh _ ?_⟩
  obtain ⟨t⟩ := ‹Nonempty T›
  exact fun h ↦ have ⟨s, hs⟩ := h.symm ▸ Set.mem_univ ((coprod.inr : T ⟶ T ⨿ T) t)
    inl_ne_inr T T s t hs

include f in
/-- Let `T` be a nonempty proper scheme over a field `k`, and `σ` the exchange of the two copies in
`T ⨿ T`.  Then `Rσ_*` is an exact `k`-linear equivalence of `Dᵇ_coh(T ⨿ T)` that is not isomorphic
to the identity functor. -/
theorem exists_isEquivalence_and_isEmpty_iso_id :
    IsProper (coprod.desc f f) ∧
    ∃ (Φ : BoundedCoherentDerived (T ⨿ T) ⥤ BoundedCoherentDerived (T ⨿ T)) (_ : Φ.CommShift ℤ),
      Φ.IsTriangulated ∧ Φ.IsEquivalence ∧
        (letI := modulesLinearOverField k (coprod.desc f f)
         Φ.Linear k) ∧ IsEmpty (Φ ≅ 𝟭 _) := by
  have hP := isProper_coprodDesc f f
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (coprod.desc f f)
  let σ : T ⨿ T ⟶ T ⨿ T := coprod.desc coprod.inr coprod.inl
  have : IsIso σ := ⟨σ, by ext <;> simp [σ], by ext <;> simp [σ]⟩
  have := DCAG.BlowupAmpleFamily.isClosedImmersion_inl (A := T) (B := T)
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, -, ht⟩ := isClosed_univ.exists_closed_singleton (S := (Set.univ : Set T))
    Set.univ_nonempty
  refine ⟨hP, pushforwardDbCoh σ, inferInstance, inferInstance, isEquivalence_pushforwardDbCoh σ,
    linear_pushforwardDbCoh _ _ _ (by ext <;> simp [σ]),
    isEmpty_pushforwardDbCoh_iso_id σ (y := (coprod.inl : T ⟶ T ⨿ T) t) ?_ ?_⟩
  · rw [← Set.image_singleton]
    exact (coprod.inl : T ⟶ T ⨿ T).isClosedEmbedding.isClosedMap _ ht
  · rw [← Scheme.Hom.comp_apply, coprod.inl_desc]
    exact inr_ne_inl T T t t

end TwoCopies

end DCAG.Examples
