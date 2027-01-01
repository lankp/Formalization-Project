/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularLocalRings
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedGlobalSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibreDimension
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AffineElementaryEtaleNeighborhood
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FibreDimension
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleGerm
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.CanonicalMorphism
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularFibreProduct
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ResidueField.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Support
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.IndexOne
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSup
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Quot.CurvesH01
import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibreIndex
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibrePoints
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Lift
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalFunctor
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Descent
import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular

/-!
# Fibres of index one

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y` and let
`x` be a point of `X`.  The fibre of `f` over `x` has index `1` if the residue field of `x` is
algebraically closed, if the dimension of the fibre is at most two, and if `X` is regular at `x`.

More generally, let `(U, u)` be an étale neighbourhood of `x` with the residue field of `x`.  The
index is `1` if, over the local ring `𝒪_{U,u}`, the residue field of `u` is the derived direct image
of an object of `D^b_coh` supported on the closed fibre.

## Main results

* `DCAG.DirectImageLocalization.hasFibreIndexOne_of_isAlgClosed`: the fibre has index `1` if the
  residue field is algebraically closed (Proposition A.11 (a)).
* `DCAG.DirectImageLocalization.fibreDimensionLE_of_forall_specializes`: the dimension of
  the closed fibre bounds the dimensions of all fibres.
* `DCAG.DirectImageLocalization.exists_dbCohSupported_derivedSections_iso_residueField`: the
  residue field of a Noetherian local ring as an object of `D^b_coh`.
* `DCAG.DirectImageLocalization.hasFibreIndexOne_of_forall_etaleGerm`: the reduction to
  the local rings of étale neighbourhoods.
* `DCAG.DirectImageLocalization.hasFibreIndexOne_of_dimension_le_two`: the fibre has index `1` if
  its dimension is at most two (Proposition A.11 (b)).
* `DCAG.DirectImageLocalization.hasFibreIndexOne_of_isRegularAt`: the fibre has index `1` if `X` is
  regular at the point (Proposition A.11 (c)).

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Proposition A.11.
* [Stacks] The Stacks Project, Tags 00O7, 0BBP, 0D4M, 0D4N, 0D4Q, 0EMX.

## Tags

Euler characteristic, index, dimension of fibres, regular point, local ring
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open BigFppfOver IsLocalRing
open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

namespace DCAG.DirectImageLocalization

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-! ### Algebraically closed residue fields -/

/-- **Proposition A.11 (a)** (`prop:index-tests-closed`): let `f : Y ⟶ X` be a proper morphism with
`𝒪_X ≅ Rf_* 𝒪_Y`, and let `x` be a point of `X` whose residue field is algebraically closed, that is
a monomorphism from the spectrum of an algebraically closed field represents `x`.  Then the fibre
of `f` over `x` has index `1`.

Source statement: "Suppose that one of the following conditions holds: [(a)] the residue field
$\kappa(x)$ is algebraically closed [...]. Then $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$."

The bases need not be Noetherian. -/
@[paper Lan26m "prop:index-tests-closed"]
theorem hasFibreIndexOne_of_isAlgClosed {f : Y ⟶ X} (h : IsStructureUnitIso f)
    (hf : IsProperHom f) {x : Pts X} {r : Representative X} (hr : r.Represents x)
    [hm : Mono r.hom.hom] [IsAlgClosed r.carrier] : HasFibreIndexOne f x := by
  have : Nonempty (Pts (pullback f r.hom)) :=
    (nonempty_pts_pullback_iff_mem_range f hr).2 (h.surjective_ptsMap hf x)
  exact ⟨r, hr, hm, eulerIndex_eq_one_of_isAlgClosed (BaseChange.isProperHom_snd hf)⟩

/-! ### The dimension of the fibres after a change of the base -/

/-- AxiomMath's dimension of the fibre at a point is the dimension of the fibre over any
representative of the point (Stacks 0D4M). -/
theorem fiberDimension_point_eq {f : Y ⟶ X} (hf : IsProperHom f) (r : Representative X) :
    fiberDimension B S hS f.hom r.point =
      dimension B S hS (pullback f r.hom).1 (pullback f r.hom).2 :=
  (fiberDimension_eq_dimension_pullback B S hS f.hom Y.2 X.2 hf.2.1 r).1.trans
    (dimension_pullback_presheaf_eq hf rfl)

/-- If every point of the base specializes to `x`, then the dimension of all fibres of a proper
morphism is bounded by the dimension of the fibre over `x` (Stacks 0D4Q). -/
theorem fibreDimensionLE_of_forall_specializes {f : Y ⟶ X} (hX : IsQuasiSeparatedSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : ∀ t : Pts X, t ⤳ x) {e : ℕ}
    (h : fiberDimension B S hS f.hom x ≤ e) : FibreDimensionLE f hX e := by
  have hlt (t : Pts X) : fiberDimension B S hS f.hom t < e + 1 ↔
      fiberDimension B S hS f.hom t ≤ e := ENat.WithBot.lt_add_one_iff
  have ho : IsOpen {t | fiberDimension B S hS f.hom t < e + 1} :=
    (upperSemicontinuous_fiberDimension B S hS Y.2 X.2 f.hom hf).isOpen_preimage _
  intro t
  rw [← fiberDimension_point_eq hf]
  exact (hlt _).1 ((hx _).mem_open ho ((hlt x).2 h))

/-! ### The residue field of a local ring as an object of the derived category -/

/-- The support of the residue field of a local ring is the only closed point of its spectrum. -/
private theorem eq_of_mem_support_residueField {A : Type u} [CommRing A] [IsLocalRing A]
    {T : Type*} [TopologicalSpace T] (h : T ≃ₜ PrimeSpectrum A) {x p : T}
    (hx : IsClosed ({x} : Set T)) (hp : h p ∈ Module.support A (ResidueField A)) : p = x := by
  have hc (q : PrimeSpectrum A) (hq : IsClosed ({q} : Set (PrimeSpectrum A))) :
      q = closedPoint A := by
    have h := (specializes_closedPoint q).mem_closure
    rw [hq.closure_eq] at h
    exact h.symm
  have h1 : h p ∈ PrimeSpectrum.zeroLocus (maximalIdeal A : Set A) := by
    rw [Module.support_eq_zeroLocus] at hp
    exact (congrArg (fun I : Ideal A ↦ PrimeSpectrum.zeroLocus (I : Set A))
      (Ideal.annihilator_quotient (I := maximalIdeal A))).le hp
  have h2 : h p = closedPoint A :=
    PrimeSpectrum.ext ((maximalIdeal.isMaximal A).eq_of_le (h p).2.ne_top h1).symm
  exact h.injective (h2.trans (hc (h x) (by simpa using h.isClosedMap _ hx)).symm)

section Residue

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]

/-- On the spectrum of a Noetherian local ring there is an object of `D^b_coh` supported in the
closed point whose derived global sections are the residue field. -/
theorem exists_dbCohSupported_derivedSections_iso_residueField
    (hU : IsNoetherianSpace (Affine.space U)) {x : Pts (Affine.space U)} (hx : IsClosedPt x) :
    ∃ M : D B S hS (Affine.space U), DbCohSupported (Affine.space U) {x} M ∧
      Nonempty ((Affine.derivedSections U).obj M ≅ (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤)
          (ResidueField Γ((toScheme B S hS).obj U, ⊤)))) := by
  let A := Γ((toScheme B S hS).obj U, ⊤)
  have hR : IsNoetherianRing A :=
    isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  let κ := ModuleCat.of A (ResidueField A)
  let M := (Affine.derivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj κ)
  let e : M ≅ (DerivedCategory.singleFunctor _ 0).obj ((Affine.associated U).obj κ) :=
    (Affine.singleFunctorDerivedAssociatedIso U 0).app κ
  have hκ : coh (Affine.space U) ((Affine.associated U).obj κ) :=
    (Affine.coh_associated_iff U κ).2 (inferInstanceAs (Module.Finite A (ResidueField A)))
  have := (Affine.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).2.1
    ((DerivedCategory.singleFunctor _ 0).obj κ)
  have := isClosedUnderIsomorphisms_dbCohSupported (Affine.space U) {x}
  refine ⟨M, (DbCohSupported (Affine.space U) {x}).prop_of_iso e.symm
    (dbCohSupported_singleAt hU 0 hκ fun p hp ↦ ?_),
    ⟨(asIso ((Affine.derivedAssociatedAdjunction U).unit.app _)).symm⟩⟩
  have h := (Affine.mem_supportOfSheaf_associated_iff U κ p).1 hp
  exact eq_of_mem_support_residueField ((schemePointsHomeomorph B S hS U).trans
    ((toScheme B S hS).obj U).isoSpec.hom.homeomorph) hx h

omit [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] in
/-- Let `g : V ⟶ U` be a morphism to an affine scheme.  If `M` is the direct image of `E`, then the
derived global sections of `E` are those of `M`. -/
theorem nonempty_derivedGlobalSections_iso {V : AlgebraicSpaces B S hS} (g : V ⟶ Affine.space U)
    {M : D B S hS (Affine.space U)} {E : D B S hS V} (e : M ≅ (push g).obj E)
    {K : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))}
    (h : Nonempty ((Affine.derivedSections U).obj M ≅ K)) :
    Nonempty ((Affine.derivedGlobalSections U g).obj E ≅ K) :=
  h.map fun e' ↦ (Affine.pushCompDerivedSectionsIso U g).symm.app E ≪≫
    (Affine.derivedSections U).mapIso e.symm ≪≫ e'

/-- **Proposition A.11** (`prop:index-tests`), the common step of (b) and (c): let `g : V ⟶ U` be a
proper morphism to the spectrum of a Noetherian local ring.  If every object of `D^b_coh(U)`
supported in the closed point `x` is the direct image of an object of `D^b_coh(V)` supported over
`x`, then the fibre over every monomorphism from the spectrum of a field that represents `x` has
index `1`. -/
theorem eulerIndex_pullback_eq_one_of_forall_exists_iso_push {V : AlgebraicSpaces B S hS}
    (g : V ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g)
    {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    (h : ∀ M : D B S hS (Affine.space U), DbCohSupported (Affine.space U) {x} M →
      ∃ E : D B S hS V, DbCohSupported V (ptsMap g ⁻¹' {x}) E ∧ Nonempty (M ≅ (push g).obj E))
    {r : Representative (Affine.space U)} (hr : r.Represents x) (hm : Mono r.hom.hom) :
    eulerIndex (hk := r.contained) (σ := r.toBase) (pullback.snd g r.hom) = 1 := by
  obtain ⟨M, hM, hκ⟩ := exists_dbCohSupported_derivedSections_iso_residueField hU hx
  obtain ⟨E, hE, ⟨e⟩⟩ := h M hM
  exact eulerIndex_pullback_eq_one_of_iso_residueField g hU hg hx hE
    (nonempty_derivedGlobalSections_iso g e hκ).some hr hm

end Residue

/-! ### The local ring of an étale neighbourhood -/

/-- Let `x` be a point of a decent algebraic space `X`.  There are an étale neighbourhood
`(U, u) ⟶ (X, x)` and a monomorphism from the spectrum of a field to `Spec 𝒪_{U,u}` that represents
the closed point and whose composite with `Spec 𝒪_{U,u} ⟶ X` is a monomorphism: the residue field of
`u` is that of `x` (Stacks, Tags 0BBP and 0EMX). -/
theorem exists_etaleGerm_mono (hX : IsDecentSpace B S hS X.1) (x : Pts X) :
    ∃ (s : EtaleGerm X x) (r : Representative s.localSpace),
      r.Represents (stalkClosedPoint s.point) ∧ Mono r.hom.hom ∧
        Mono (r.hom ≫ s.localHom).hom := by
  obtain ⟨E, -, -⟩ := exists_affine_elementaryEtaleNeighborhood B S hS X.2 hX x
  let s : EtaleGerm X x :=
    { U := E.scheme
      hom := ObjectProperty.homMk E.toSpace
      isEtale_hom := E.etale_toSpace
      point := E.point
      ptsMap_point := ptsMap_symm_eq_of_chartPoint (by
        have := chartPoint_pointsToScheme B S hS E.scheme E.toSpace
          (presheafPoint B S hS E.scheme E.point E.residueField_contained)
        rwa [pointsToScheme_presheafPoint, E.map_point] at this) }
  let t : fieldSpace hS E.residueField_contained
      (((toScheme B S hS).obj E.scheme).fromSpecResidueField E.point ≫ E.scheme.hom.1) ⟶
        s.localSpace := ObjectProperty.homMk (yoneda.map (residueFieldObjectHom s.U s.point))
  have ht : (ofHom t).hom = t := hom_ofHom t
  have hm : Mono (t ≫ s.localHom).hom := E.mono_residueField
  refine ⟨s, ofHom t, ?_, ?_, ?_⟩
  · refine injective_pointsToScheme B S hS _ (Eq.trans ?_
      ((pointsEquivScheme B S hS _).apply_symm_apply _).symm)
    exact PrimeSpectrum.comap_residue _ _
  · rw [ht]
    exact @mono_of_mono _ _ _ _ _ t.hom s.localHom.hom hm
  · rwa [ht]

/-- The morphism `Spec 𝒪_{U,u} ⟶ X` of an étale neighbourhood `(U, u)` of `x` maps the closed point
to `x`. -/
theorem ptsMap_localHom_stalkClosedPoint {x : Pts X} (s : EtaleGerm X x) :
    ptsMap s.localHom (stalkClosedPoint s.point) = x := by
  rw [s.ptsMap_localHom, (isFlatHom_and_ptsMap_stalkHom s.U s.point).2, s.ptsMap_point]

/-- Every point of `Spec 𝒪_{T,p}` specializes to the closed point. -/
theorem specializes_stalkClosedPoint {T : BigFppfOver B S hS} (p : (toScheme B S hS).obj T)
    (t : Pts (AlgebraicGeometry.yonedaSpace B S hS (stalkObject T p))) :
    t ⤳ stalkClosedPoint p := by
  refine (schemePointsHomeomorph B S hS (stalkObject T p)).isInducing.specializes_iff.1 ?_
  rw [show schemePointsHomeomorph B S hS (stalkObject T p) (stalkClosedPoint p) = closedPoint _ from
    (pointsEquivScheme B S hS _).apply_symm_apply _]
  exact specializes_closedPoint _

/-- **Proposition A.11** (`prop:index-tests`), the reduction in (b) and (c) to a local ring: let
`f : Y ⟶ X` be a proper morphism to a Noetherian algebraic space and `x` a point of `X`.  Assume
that, for every étale neighbourhood `(U, u)` of `x`, every object of `D^b_coh(Spec 𝒪_{U,u})`
supported in the closed point is the direct image of an object of `D^b_coh` supported over the
closed point, for the base change of `f` to `Spec 𝒪_{U,u}`.  Then the fibre of `f` over `x` has
index `1`. -/
theorem hasFibreIndexOne_of_forall_etaleGerm {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X}
    (h : ∀ (s : EtaleGerm X x) (M), DbCohSupported s.localSpace {stalkClosedPoint s.point} M →
      ∃ E, DbCohSupported (pullback f s.localHom)
        (ptsMap (pullback.snd f s.localHom) ⁻¹' {stalkClosedPoint s.point}) E ∧
          Nonempty (M ≅ (push (pullback.snd f s.localHom)).obj E)) :
    HasFibreIndexOne f x := by
  obtain ⟨s, r, hr, hm, hm'⟩ := exists_etaleGerm_mono (isDecentSpace_of_isNoetherianSpace hX) x
  let R := ((toScheme B S hS).obj s.U).presheaf.stalk s.point
  have : IsAffine ((toScheme B S hS).obj (stalkObject s.U s.point)) :=
    inferInstanceAs (IsAffine (Spec R))
  have : IsLocalRing Γ((toScheme B S hS).obj (stalkObject s.U s.point), ⊤) :=
    (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.isLocalRing
  have h1 := hasFibreIndexOne_of_eulerIndex_pullback_snd hf s.localHom r
    (eulerIndex_pullback_eq_one_of_forall_exists_iso_push _ (s.isNoetherianSpace_localSpace hX)
      (BaseChange.isProperHom_snd hf) (isClosed_stalkClosedPoint s.point) (h s) hr hm)
  rwa [hr, ptsMap_localHom_stalkClosedPoint s] at h1

/-- **Proposition A.11 (b)** (`prop:index-tests-dim`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y`, and let `x` be a point of `X`.  If the fibre
`Y ×_X Spec κ(x)` has dimension at most two, then it has index `1`.

Source statement: "Suppose that one of the following conditions holds: [...] [(b)] the fiber
$Y \times_X \operatorname{Spec}(\kappa(x))$ has dimension at most two [...].  Then
$d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$."

The dimension is that of the fibre over any morphism `Spec k ⟶ X` from the spectrum of a field that
represents `x`; it does not depend on the choice (Stacks, Tag 0D4M). -/
@[paper Lan26m "prop:index-tests-dim"]
theorem hasFibreIndexOne_of_dimension_le_two {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {x : Pts X} {r : Representative X}
    (hr : r.Represents x)
    (h2 : dimension B S hS (pullback f r.hom).1 (pullback f r.hom).2 ≤ 2) :
    HasFibreIndexOne f x := by
  refine hasFibreIndexOne_of_forall_etaleGerm hX hf fun s M hM ↦ ?_
  have hN := s.isNoetherianSpace_localSpace hX
  refine exists_nonempty_iso_push hN (BaseChange.isProperHom_snd hf)
    (h.pullback_snd hf s.isFlatHom_localHom) ?_ (isClosed_stalkClosedPoint s.point) hM
  refine fibreDimensionLE_of_forall_specializes hN.2.1 (BaseChange.isProperHom_snd hf)
    (specializes_stalkClosedPoint s.point) ?_
  have sq := ((IsPullback.of_hasPullback f s.localHom).map (ObjectProperty.ι _)).flip
  refine (congrFun (fiberDimension_eq_comp_of_isPullback sq Y.2 X.2 s.localSpace.2 hf.2.1)
    _).trans_le ?_
  change fiberDimension B S hS f.hom (ptsMap s.localHom _) ≤ _
  rwa [ptsMap_localHom_stalkClosedPoint s, ← hr, fiberDimension_point_eq hf]

/-- **Proposition A.11 (c)** (`prop:index-tests-regular`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y`, and let `x` be a point of `X`.  If `X` is
regular at `x`, then the fibre `Y ×_X Spec κ(x)` has index `1`.

Source statement: "Suppose that one of the following conditions holds: [...] [(c)] the algebraic
space $X$ is regular at $x$.  Then $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$." -/
@[paper Lan26m "prop:index-tests-regular"]
theorem hasFibreIndexOne_of_isRegularAt {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {x : Pts X}
    (hx : IsRegularAt B S hS X.1 x) : HasFibreIndexOne f x := by
  refine hasFibreIndexOne_of_forall_etaleGerm hX hf fun s M hM ↦ ?_
  have hN := s.isNoetherianSpace_localSpace hX
  let p := pullback.snd f s.localHom
  have hp : IsProperHom p := BaseChange.isProperHom_snd hf
  have hreg : IsRegularSpace s.localSpace := by
    rw [← s.ptsMap_point, isRegularAt_iff_isRegularLocalRing_stalk s.isEtale_hom] at hx
    have : IsRegularRing (((toScheme B S hS).obj s.U).presheaf.stalk s.point) :=
      (IsLocalRing.isRegularRing_tfae.out 1 3).1 hx
    exact (isRegularSpace_yonedaSpace_iff _).2 (DCAG.isRegular_spec_of_isRegularRing
      (((toScheme B S hS).obj s.U).presheaf.stalk s.point))
  have := h.pullback_snd hf s.isFlatHom_localHom
  have hu := this.isIso_unit_app hp (fun n ↦ ((dminusCoh_of_dbCoh hN hM.1).2 n).1)
  have hV := BaseChange.isNoetherianSpace_of_isProperHom p hN hp
  have hperf := Perfectness.perf_pull p
    (Perfectness.dbCoh_le_perf_of_isRegularSpace hN.1 hreg _ hM.1)
  exact ⟨(pull p).obj M, ⟨Perfectness.perf_le_dbCoh hV.1 _ hperf, supp_pull_subset p hM.2⟩,
    ⟨asIso ((pullPushAdj p).unit.app M)⟩⟩

end DCAG.DirectImageLocalization
