/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedRestrictScalars
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.ZeroLocus
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.ClosedPoint
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Composition
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibreIndex
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence

/-!
# A point of the closed fibre

Let `(A, 𝔞, κ)` be a Noetherian local ring and `q : W ⟶ Spec A` a proper morphism of algebraic
spaces with `W` nonempty.  Then the closed fibre is nonempty and has a closed point `z`, whose
residue field is finite over `κ`.  The composite `e : Spec κ(z) ⟶ W` is a closed immersion,
`Re_*κ(z)` is a coherent module supported in the closed fibre, and `Rq_*Re_*κ(z)` is the `A`-module
`κ(z)`, a nonzero direct sum of copies of `κ`.

## Main results

* `DCAG.DirectImageLocalization.singleton_eq_zeroLocusPoints_maximalIdeal`: the closed
  point of `Spec A` is `V(𝔞)`.
* `DCAG.DirectImageLocalization.exists_isClosedImmersion_isField`: the point.
* `DCAG.DirectImageLocalization.exists_dbCohSupported_push_iso_single`: its direct image.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of Lemma 6.8.

## Tags

closed fibre, closed point, residue field, derived direct image
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
open DCAG.Examples.Elliptic (dbCoh_structureObj)

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

/-- The closed point `x` of the spectrum of a local ring `(A, 𝔞)` is the closed subset `V(𝔞)`. -/
theorem singleton_eq_zeroLocusPoints_maximalIdeal [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    {x : Pts (Affine.space U)} (hx : IsClosedPt x) :
    {x} = Affine.zeroLocusPoints U (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) := by
  refine (singleton_subset_zeroLocusPoints hx).antisymm fun y hy ↦ ?_
  have h := (singleton_subset_zeroLocusPoints hx rfl : x ∈ _)
  rw [Affine.mem_zeroLocusPoints_iff, PrimeSpectrum.zeroLocus_eq_singleton] at hy h
  exact (schemePointsHomeomorph B S hS U).injective
    (((toScheme B S hS).obj U).isoSpec.hom.homeomorph.injective (hy.trans h.symm))

/-- A nonempty proper algebraic space over a field has a closed subspace which is the spectrum of a
field: a closed point `y` with its residue field, by Lemma 3.8 (2)
(`isClosedImmersion_and_finite_of_isClosedPt`). -/
private theorem exists_isClosedImmersion_isField_of_fieldSpace {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {P : AlgebraicSpaces B S hS}
    {f : P ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) [Nonempty (Pts P)] :
    ∃ (U' : BigFppfOver B S hS) (_ : IsAffine ((toScheme B S hS).obj U'))
      (e : Affine.space U' ⟶ P), IsField Γ((toScheme B S hS).obj U', ⊤) ∧
        IsClosedImmersion B S hS e.hom := by
  obtain ⟨y, hy⟩ := exists_isClosedPt_of_isProperHom hf
  obtain ⟨(x : Representative P), hx, hm, -⟩ :=
    (isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf).1 y
  refine ⟨x.siteObject B S hS _, inferInstanceAs (IsAffine (Spec (.of x.carrier))), x.hom, ?_,
    (isClosedImmersion_and_finite_of_isClosedPt hf hy hx (hm := hm)).1⟩
  let := x.field
  exact MulEquiv.isField (Field.toIsField x.carrier)
    (Scheme.ΓSpecIso (.of x.carrier)).commRingCatIsoToRingEquiv.toMulEquiv

/-- Let `q : W ⟶ Spec A` be proper with `W` nonempty, for a Noetherian local ring `(A, 𝔞)`.  Then
there is a closed immersion `e : Spec κ(z) ⟶ W` of the spectrum of a field whose image under `q` is
the closed point. -/
theorem exists_isClosedImmersion_isField [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (q : W ⟶ Affine.space U) (hq : IsProperHom q)
    [Nonempty (Pts W)] :
    ∃ (U' : BigFppfOver B S hS) (_ : IsAffine ((toScheme B S hS).obj U'))
      (e : Affine.space U' ⟶ W), IsField Γ((toScheme B S hS).obj U', ⊤) ∧
        IsClosedImmersion B S hS e.hom ∧ ∀ p, ptsMap (e ≫ q) p ∈
          Affine.zeroLocusPoints U (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) := by
  obtain ⟨t, ⟨w, hw⟩, ht⟩ := exists_isClosedPt_of_isClosed hU
    (BaseChange.isClosedMap_ptsMap_of_isProperHom q hq).isClosed_range (Set.range_nonempty _)
  let r := Openness.residueRepresentative hU.2.1 t
  obtain ⟨hr, hrt⟩ : IsClosedImmersion B S hS r.hom.hom ∧ Set.range (ptsMap r.hom) = {t} :=
    isClosedImmersion_hom_and_range hU ht
      (Openness.residueRepresentative_represents hU.2.1 t)
      (Openness.mono_fieldMorphism_residueRepresentative hU.2.1 t)
  have sq := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback q r.hom)
  obtain ⟨s, hs⟩ : ptsMap q w ∈ Set.range (ptsMap r.hom) := by
    rw [hrt, hw]
    exact Set.mem_singleton t
  obtain ⟨v, -, -⟩ := exists_points_of_isPullback B S hS sq w s hs.symm
  have : Nonempty (Pts (pullback q r.hom)) := ⟨v⟩
  obtain ⟨U', hU', e, hF, he⟩ := exists_isClosedImmersion_isField_of_fieldSpace
    (hk := r.contained) (σ := r.toBase) (f := pullback.snd q r.hom) (BaseChange.isProperHom_snd hq)
  refine ⟨U', hU', e ≫ pullback.fst q r.hom, hF, isClosedImmersion_comp B S hS _ _ he
    ((isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback sq.flip hr), fun p ↦ ?_⟩
  refine singleton_subset_zeroLocusPoints ht (hrt.subset ⟨ptsMap (e ≫ pullback.snd q r.hom) p, ?_⟩)
  rw [← BaseChange.ptsMap_comp_apply, Category.assoc, Category.assoc, pullback.condition]

/-- Let `g : Spec A' ⟶ Spec A` be a morphism with image in `V(I)`, where `A'` is a field.  Then
`A ⟶ A'` kills `I`. -/
private theorem map_eq_zero_of_forall_mem_zeroLocusPoints {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] (hF : IsField Γ((toScheme B S hS).obj U', ⊤))
    (g : U' ⟶ U) {I : Ideal Γ((toScheme B S hS).obj U, ⊤)}
    (hg : ∀ p, ptsMap (schemeSpaceMap g) p ∈ Affine.zeroLocusPoints U I)
    {a : Γ((toScheme B S hS).obj U, ⊤)} (ha : a ∈ I) :
    (representedAffineCommRingCatHom B S hS g).hom a = 0 := by
  let := hF.toField
  let z : PrimeSpectrum Γ((toScheme B S hS).obj U', ⊤) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨p, hp⟩ := ((toScheme B S hS).obj U').isoSpec.hom.homeomorph.surjective z
  obtain ⟨p, rfl⟩ := (schemePointsHomeomorph B S hS U').surjective p
  have h : p ∈ Affine.zeroLocusPoints U'
      (I.map (representedAffineCommRingCatHom B S hS g).hom) :=
    Affine.preimage_zeroLocusPoints g I ▸ hg p
  have h' : z ∈ PrimeSpectrum.zeroLocus
      (I.map (representedAffineCommRingCatHom B S hS g).hom : Set _) := hp ▸ h
  exact h' (Ideal.mem_map_of_mem _ ha)

/-- The derived direct image of the structure sheaf along a morphism `g : Spec A' ⟶ Spec A`
corresponds to the `A`-module `A'`, since derived direct image along `g` corresponds to restriction
of scalars ([Lan26m, Lemma 2.6 (4)]). -/
private theorem nonempty_push_schemeSpaceMap_structureObj_iso {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U) :
    Nonempty ((push (schemeSpaceMap g)).obj (structureObj (Affine.space U')) ≅
      (Affine.derivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g).hom).obj
          (ModuleCat.of _ Γ((toScheme B S hS).obj U', ⊤))))) := by
  let i := (push (schemeSpaceMap g)).mapIso
    (representedAffineDerivedAssociatedSingleUnitIso B S hS U' 0).symm
  let j := (asIso (Affine.derivedAssociatedPushMap g)).symm.app
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of _ Γ((toScheme B S hS).obj U', ⊤)))
  let k := (Affine.derivedAssociated U).mapIso
    (((ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g).hom
      ).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of _ Γ((toScheme B S hS).obj U', ⊤)))
  exact ⟨i ≪≫ j ≪≫ k⟩

/-- Let `q : W ⟶ Spec A` be proper with `W` nonempty, for a Noetherian local ring `(A, 𝔞)`.  Then
there is an object `E` of `D^b_coh(W)`, supported in `|q|⁻¹(V(𝔞))`, such that `Rq_*E` corresponds to
a nonzero `A`-module `L` with `𝔞 L = 0`, placed in degree `0`.  Here `E = Re_*κ(z)` for a closed
immersion `e : Spec κ(z) ⟶ W` as in `exists_isClosedImmersion_isField`, and `L = κ(z)`. -/
theorem exists_dbCohSupported_push_iso_single [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (q : W ⟶ Affine.space U) (hq : IsProperHom q)
    [Nonempty (Pts W)] :
    ∃ (E : D B S hS W) (L : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)),
      DbCohSupported W (ptsMap q ⁻¹'
        Affine.zeroLocusPoints U (maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) E ∧
      Nontrivial L ∧ Module.IsTorsionBySet Γ((toScheme B S hS).obj U, ⊤) L
        (maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) ∧
      Nonempty ((push q).obj E ≅ (Affine.derivedAssociated U).obj
        ((DerivedCategory.singleFunctor _ 0).obj L)) := by
  obtain ⟨U', _, e, hF, he, hp⟩ := exists_isClosedImmersion_isField hU q hq
  have hW := BaseChange.isNoetherianSpace_of_isProperHom q hU hq
  obtain ⟨g, hg⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective (e ≫ q).hom
  have hg' : schemeSpaceMap g = e ≫ q := InducedCategory.hom_ext hg
  let φ := (representedAffineCommRingCatHom B S hS g).hom
  let L := (ModuleCat.restrictScalars φ).obj (ModuleCat.of _ Γ((toScheme B S hS).obj U', ⊤))
  refine ⟨(push e).obj (structureObj _), L, dbCohSupported_push e hW
    (isProper_of_isClosedImmersion B S hS (Affine.space U').2 W.2 _ he)
    ((Affine.isClosed_zeroLocusPoints _).preimage (continuous_pointsMap B S hS q.hom)) _
      ⟨dbCoh_structureObj _, fun p _ ↦ ptsMap_comp_preimage e q _ ▸ hp p⟩, ?_, ?_, ?_⟩
  · exact hF.nontrivial
  · have h (a) (ha : a ∈ maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) : φ a = 0 :=
      map_eq_zero_of_forall_mem_zeroLocusPoints hF g (fun p ↦ hg' ▸ hp p) ha
    exact fun (l : Γ((toScheme B S hS).obj U', ⊤)) a ↦
      (congrArg (· * l) (h a a.2)).trans (zero_mul l)
  · obtain ⟨i⟩ := nonempty_push_schemeSpaceMap_structureObj_iso g
    rw [hg'] at i
    exact ⟨(BaseChange.canonicalPushComp e q).symm.app _ ≪≫ i⟩

end DCAG.DirectImageLocalization
