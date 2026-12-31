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
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ConnectedComponents.Correspondence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Linear
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Kernels.OpenClosed
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Transport

/-!
# Two points and their exchange

Let `k` be a field, `X = Spec (k × k)`, and `σ` the automorphism of `X` over `k` that exchanges the
two points.  The space `X` has two connected components, and `Lσ^*` is a `k`-linear exact
equivalence of `D^b_coh(X)` that preserves perfect objects and is not isomorphic to the identity
functor.

## Main definitions

* `DCAG.Examples.twoPoints`: the algebraic space `Spec (k × k)`.
* `DCAG.Examples.exchange`: the automorphism `σ`.

## Main results

* `DCAG.Examples.isEmpty_pull_partObj_iso`: a morphism `s : X ⟶ X` that moves a point out of
  an open and closed subset has `Ls^* ≇ 𝟭`.
* `DCAG.Examples.nontrivial_connectedComponents_twoPoints`: `X` is not connected.
* `DCAG.Examples.pullDbCoh_properties_of_iso`: the properties of `Ls^*` for an automorphism
  `s` over `Spec k`.
* `DCAG.Examples.exchange_hom_comp_overFieldHom` and
  `DCAG.Examples.isEmpty_dbCohMap_pull_exchange_iso`: `σ` is an automorphism over `Spec k`,
  and `Lσ^*` is not isomorphic to the identity functor.

### Hypotheses shown to hold together

* [Lan26k, Lemmas 6.7, 6.8, 6.9 and 6.10, Corollary 6.11, Proposition 6.12]: a Noetherian space with
  more than one connected component.
* [Lan26k, Lemma 2.8, Corollary 6.11]: a `k`-linear exact equivalence of `D^b_coh` that preserves
  perfect complexes and is not the identity functor.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

namespace DCAG.Examples

open DCAG.Openness (dbCoh_pull_iso pullEquivalence pullPullInvIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {V : Set (Pts X)}

/-- Let `V ⊆ |X|` be open and closed, with open subspace `j`, and let `s : X ⟶ X` send a point of
`V` to a point outside `V`.  Then `Ls^*Rj_*𝒪` is not isomorphic to `Rj_*𝒪`. -/
theorem isEmpty_pull_partObj_iso (hV : IsClopen V) (s : X ⟶ X) (p : Pts X) (hp : p ∈ V)
    (hs : ptsMap s p ∉ V) :
    IsEmpty ((pull s).obj (partObj hV.isOpen) ≅ partObj hV.isOpen) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : Representative X, x.point = p := Quot.exists_rep p
  obtain ⟨i⟩ := nonempty_pull_partObj_iso hV x hp
  have h₀ : IsZero ((pull (x.hom ≫ s)).obj (partObj hV.isOpen)) := by
    refine isZero_smallEtaleDerivedModulePullback_of_disjoint (x.hom ≫ s) V _
      (cohomologySupportedOn_push_openPointsSubspaceHom hV _) (Set.disjoint_left.2 ?_)
    rintro _ ⟨q, rfl⟩ h
    refine hs ?_
    rw [← BaseChange.ptsMap_hom_eq x q]
    exact (congrFun (pointsMap_comp B S hS _ x.hom.hom s.hom) q).subst (motive := (· ∈ V)) h
  have h₁ : IsZero (IntegralTransform.structureObj x.space) :=
    (h₀.of_iso ((BaseChange.pullComp B S hS x.hom s).app _).symm).of_iso
      (i.symm ≪≫ (pull x.hom).mapIso e.symm)
  have hx : Nonempty (Pts x.space) := ⟨(schemePointsHomeomorph B S hS
    (x.siteObject B S hS X.1)).symm (default : Spec (.of x.carrier))⟩
  exact not_isZero_unit_of_nonempty_points B S hS x.space hx (.of_full_of_faithful_of_isZero
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS x.space.1 x.space.2) 0) _ h₁)

/-- Let `s` be an automorphism of an algebraic space `X` over `Spec k`.  The endofunctor `Ls^*` of
`D^b_coh(X)` is a `k`-linear exact equivalence that preserves perfect objects. -/
theorem pullDbCoh_properties_of_iso {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} (f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ) (s : X ≅ X)
    (hs : s.hom ≫ f = f) :
    have h : DbCoh X ≤ (DbCoh X).inverseImage (pull s.hom) := fun _ h ↦ dbCoh_pull_iso s h;
    (SingularityCategory.dbCohMap (pull s.hom) h).IsEquivalence ∧
      (SingularityCategory.dbCohMap (pull s.hom) h).IsTriangulated ∧
      (letI := modulesLinearOver k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f;
        (SingularityCategory.dbCohMap (pull s.hom) h).Linear k) ∧
      ∀ P, Perf _ P.obj → Perf _ ((SingularityCategory.dbCohMap (pull s.hom) h).obj P).obj := by
  intro h
  refine ⟨?_, inferInstance, ?_, fun P hP ↦ DCAG.Perfectness.perf_pull _ hP⟩
  · have : (pull s.hom).IsEquivalence := (pullEquivalence s).isEquivalence_functor
    have : (SingularityCategory.dbCohMap (pull s.hom) h).Faithful :=
      ⟨fun e ↦ ObjectProperty.hom_ext _ ((pull s.hom).map_injective (congrArg (·.hom) e))⟩
    have : (SingularityCategory.dbCohMap (pull s.hom) h).Full :=
      ⟨fun g ↦ ⟨ObjectProperty.homMk ((pull s.hom).preimage g.hom),
        ObjectProperty.hom_ext _ ((pull s.hom).map_preimage g.hom)⟩⟩
    exact { essSurj := ⟨fun A ↦ ⟨⟨(pull s.inv).obj A.obj, dbCoh_pull_iso s.symm A.property⟩,
      ⟨(DbCoh _).fullyFaithfulι.preimageIso (pullPullInvIso s A.obj)⟩⟩⟩ }
  · let _ := modulesLinearOver k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    have := linear_pull k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) s.hom f hs
    exact ⟨fun g r ↦ ObjectProperty.hom_ext _ (this.map_smul g.hom r)⟩

/-- An algebraic space with a subset of points that is open and closed, and neither empty nor
everything, has at least two connected components. -/
theorem nontrivial_connectedComponents (hV : IsClopen V) (h : V.Nonempty) (h' : Vᶜ.Nonempty) :
    Nontrivial (ConnectedComponents (Pts X)) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p, q, fun e ↦ hq (hV.connectedComponent_subset hp
    (ConnectedComponents.coe_eq_coe'.1 e.symm))⟩

/-! ### Two points over a field -/

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The structure morphism `Spec (k × k) ⟶ Spec k`. -/
abbrev twoPointsHom (k : Type u) [Field k] : Spec (.of (k × k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))

instance : IsFinite (twoPointsHom k) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

variable (hS) in
/-- The scheme `Spec (k × k)`, as an algebraic space. -/
def twoPoints : AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (overFieldObject hS hk σ (twoPointsHom k))

/-- The exchange of the two factors of `k × k`, Mathlib's `RingEquiv.prodComm` as a ring
homomorphism.  It is an abbreviation, so that its values at the elements of `k × k` are found by
unfolding. -/
abbrev exchangeRingHom (k : Type u) [Field k] : k × k →+* k × k :=
  (RingHom.snd k k).prod (RingHom.fst k k)

/-- The exchange of the two points of `Spec (k × k)` is an involution. -/
theorem specMap_exchangeRingHom_comp_self (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (exchangeRingHom k)) ≫
      Spec.map (CommRingCat.ofHom (exchangeRingHom k)) = 𝟙 _ := by
  have h : (exchangeRingHom k).comp (exchangeRingHom k) = RingHom.id _ :=
    RingHom.ext fun _ ↦ rfl
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_id, Spec.map_id]

/-- The exchange of the two points of `Spec (k × k)` is a morphism over `Spec k`. -/
theorem specMap_exchangeRingHom_comp_twoPointsHom (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (exchangeRingHom k)) ≫ twoPointsHom k = twoPointsHom k := by
  have h : (exchangeRingHom k).comp (algebraMap k (k × k)) = algebraMap k (k × k) :=
    RingHom.ext fun _ ↦ rfl
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

variable (hS) in
/-- The exchange of the two points of `Spec (k × k)`, as a morphism of the site. -/
def exchangeSiteHom :
    overFieldObject hS hk σ (twoPointsHom k) ⟶ overFieldObject hS hk σ (twoPointsHom k) :=
  Over.homMk ⟨Spec.map (CommRingCat.ofHom (exchangeRingHom k))⟩
    (InducedCategory.hom_ext ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ σ) (specMap_exchangeRingHom_comp_twoPointsHom k))))

/-- The exchange of the two points is an involution. -/
theorem exchangeSiteHom_comp_self : exchangeSiteHom hS hk σ ≫ exchangeSiteHom hS hk σ = 𝟙 _ :=
  Over.OverMorphism.ext (InducedCategory.hom_ext (specMap_exchangeRingHom_comp_self k))

/-- The exchange of the two points is a morphism over `Spec k`. -/
theorem exchangeSiteHom_comp_overFieldSiteHom :
    exchangeSiteHom hS hk σ ≫ overFieldSiteHom hS hk σ (twoPointsHom k) =
      overFieldSiteHom hS hk σ (twoPointsHom k) :=
  Over.OverMorphism.ext (InducedCategory.hom_ext (specMap_exchangeRingHom_comp_twoPointsHom k))

variable (hS) in
/-- The automorphism of the algebraic space `Spec (k × k)` that exchanges the two points. -/
def exchange : twoPoints hS hk σ ≅ twoPoints hS hk σ where
  hom := representedSpaceMap B S hS (exchangeSiteHom hS hk σ)
  inv := representedSpaceMap B S hS (exchangeSiteHom hS hk σ)
  hom_inv_id := ObjectProperty.hom_ext _ ((yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map (exchangeSiteHom_comp_self hk σ)).trans (yoneda.map_id _)))
  inv_hom_id := ObjectProperty.hom_ext _ ((yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map (exchangeSiteHom_comp_self hk σ)).trans (yoneda.map_id _)))

/-- There are an open and closed subset `V` of `|Spec (k × k)|` and a point of `V` that the exchange
sends to a point outside `V`. -/
theorem exists_isClopen_exchange : ∃ (V : Set (Pts (twoPoints hS hk σ))) (p : Pts _),
    IsClopen V ∧ p ∈ V ∧ ptsMap (exchange hS hk σ).hom p ∉ V := by
  let T := overFieldObject hS hk σ (twoPointsHom k)
  let φ : Pts (twoPoints hS hk σ) ≃ₜ PrimeSpectrum (k × k) := schemePointsHomeomorph B S hS T
  have he : IsIdempotentElem ((1, 0) : k × k) := by simp [IsIdempotentElem]
  obtain ⟨x, hx⟩ : Set.Nonempty
      (SetLike.coe (PrimeSpectrum.basicOpen ((1, 0) : k × k))) :=
    Set.nonempty_iff_ne_empty.2 fun h ↦ by
      have := PrimeSpectrum.basicOpen_injOn_isIdempotentElem he .zero
        (by rw [PrimeSpectrum.basicOpen_zero]; exact TopologicalSpace.Opens.ext h)
      simp at this
  refine ⟨φ ⁻¹' PrimeSpectrum.basicOpen ((1, 0) : k × k), φ.symm x,
    (PrimeSpectrum.isClopen_iff.2 ⟨_, he, rfl⟩).preimage φ.continuous, by simpa using hx, ?_⟩
  have h₁ : ptsMap (exchange hS hk σ).hom (φ.symm x) =
      φ.symm (PrimeSpectrum.comap ((RingHom.snd k k).prod (RingHom.fst k k)) x) :=
    (pointsEquivScheme_symm_map B S hS (exchangeSiteHom hS hk σ) x).symm
  have h₂ : ((0, 1) : k × k) ∈ x.asIdeal :=
    (x.isPrime.mem_or_mem (x := ((1, 0) : k × k)) (y := (0, 1)) (by
      rw [show ((1, 0) : k × k) * (0, 1) = 0 by ext <;> simp]
      exact x.asIdeal.zero_mem)).resolve_left hx
  rw [h₁]
  simpa using h₂

/-- The space `Spec (k × k)` has more than one connected component. -/
theorem nontrivial_connectedComponents_twoPoints :
    Nontrivial (ConnectedComponents (Pts (twoPoints hS hk σ))) :=
  have ⟨_, _, hV, hp, hp'⟩ := exists_isClopen_exchange (hS := hS) hk σ
  nontrivial_connectedComponents hV ⟨_, hp⟩ ⟨_, hp'⟩

/-- The exchange of the two points, as an automorphism of the algebraic space `Spec (k × k)`, is a
morphism over `Spec k`. -/
theorem exchange_hom_comp_overFieldHom : (exchange hS hk σ).hom ≫
    overFieldHom hS hk σ (twoPointsHom k) = overFieldHom hS hk σ (twoPointsHom k) :=
  ObjectProperty.hom_ext _ ((yoneda.map_comp _ _).symm.trans
    (congrArg yoneda.map (exchangeSiteHom_comp_overFieldSiteHom hk σ)))

/-- The equivalence `Lσ^*` of `D^b_coh(Spec (k × k))`, for the exchange `σ` of the two points, is
not isomorphic to the identity functor.  By `pullDbCoh_properties_of_iso` it is a `k`-linear exact
equivalence that preserves perfect objects. -/
theorem isEmpty_dbCohMap_pull_exchange_iso :
    IsEmpty (SingularityCategory.dbCohMap (pull (exchange hS hk σ).hom)
      (fun _ h ↦ dbCoh_pull_iso (exchange hS hk σ) h) ≅ 𝟭 _) := by
  obtain ⟨V, p, hV, hp, hp'⟩ := exists_isClopen_exchange (hS := hS) hk σ
  exact ⟨fun e ↦ (isEmpty_pull_partObj_iso hV (exchange hS hk σ).hom p hp hp').false
    ((DbCoh _).ι.mapIso (e.app ⟨_, dbCoh_partObj hV⟩))⟩

end DCAG.Examples
