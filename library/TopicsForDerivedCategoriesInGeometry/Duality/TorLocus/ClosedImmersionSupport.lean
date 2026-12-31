/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedPushforward
public import Preliminaries.DerivedCategories.Modules.SurjectionHomVanishing
public import TopicsForDerivedCategoriesInGeometry.Duality.FlatPerfectBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentExtension

/-!
# The two adjoints of the direct image along a closed immersion have the same kernel

Let `i : U ⟶ V` be a closed immersion of finite Tor-dimension into a Noetherian algebraic space.
Then `Li^*H = 0` if and only if `i^×H = 0`, for `H ∈ D_qc(V)`.  Over an affine scheme
`V = Spec R` these are `A ⊗^L_R H` and `RHom_R(A, H)`, for the quotient `A` of `R`, and the
statement is that of `DerivedCategory.isZero_leftAdjoint_obj_iff_isZero_rightAdjoint_obj`; the
general case follows by an étale covering, as `i^×` commutes with flat base change.

## Main definitions

* `pushSectionsIso`: the sections of `Rg_*M` over an affine scheme, for `g` affine.
* `restrictScalarsUpperTimesAdj`: `g^×` as the right adjoint of restriction of scalars.

## Main results

* `isZero_pullQc_iff_isZero_upperTimes_of_surjective`: the case of affine schemes.
* `isZero_pullQc_iff_isZero_upperTimes_of_isClosedImmersion`: the general case.

## References

* [Nee23, Lemma 6.5].
* [ILN15] S. B. Iyengar, J. Lipman, A. Neeman, *Relation between two twisted inverse image
  pseudofunctors in duality theory*, Compos. Math. 151 (2015), Appendix A.

## Tags

Grothendieck duality, closed immersion, support
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Affine

variable {V U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] (g : V ⟶ U)

/-- The sections of `Rg_*M` over `U` are the sections of `M`, regarded as a complex over
`Γ(U)`. -/
def pushSectionsIso :
    push (representedSpaceMap B S hS g) ⋙ representedAffineDerivedSections B S hS U ≅
      representedAffineDerivedSections B S hS V ⋙
        DerivedCategory.restrictScalarsFunctor (representedAffineCommRingCatHom B S hS g).hom :=
  conjugateIsoEquiv
    ((representedAffineDerivedAdjunction B S hS U).comp
      (smallEtaleDerivedModuleAdjunction B S hS (representedSpaceMap B S hS g)))
    ((RingTheory.TorIndependence.totalDerivedExtensionScalarsAdjunction
      (representedAffineCommRingCatHom B S hS g).hom).comp
        (representedAffineDerivedAdjunction B S hS V))
    (representedAffineDerivedBaseChangeIso B S hS g).symm

/-- The inverse of the equivalence `D(Γ(U)) ≌ D_qc(U)` is `RΓ`. -/
def representedAffineDerivedEquivalenceInverseIso (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] :
    (representedAffineDerivedEquivalence B S hS U).inverse ≅
      representedAffineDerivedSectionsQcoh B S hS U :=
  (representedAffineDerivedEquivalence B S hS U).toAdjunction.rightAdjointUniq
    (representedAffineDerivedQcohAdjunction B S hS U)

variable (hg : IsQcqsHom (representedSpaceMap B S hS g))

/-- Under the equivalences `D(Γ(U)) ≌ D_qc(U)` and `D(Γ(V)) ≌ D_qc(V)`, the functor `Rg_*` is
restriction of scalars. -/
def pushQcEquivalenceIso :
    (representedAffineDerivedEquivalence B S hS V).functor ⋙
        pushQc (representedSpaceMap B S hS g) hg.qc hg.qs ⋙
          (representedAffineDerivedEquivalence B S hS U).inverse ≅
      DerivedCategory.restrictScalarsFunctor (representedAffineCommRingCatHom B S hS g).hom :=
  let R := DerivedCategory.restrictScalarsFunctor (representedAffineCommRingCatHom B S hS g).hom
  let e₁ : pushQc (representedSpaceMap B S hS g) hg.qc hg.qs ⋙
      (representedAffineDerivedEquivalence B S hS U).inverse ≅
        (representedAffineDerivedEquivalence B S hS V).inverse ⋙ R :=
    Functor.isoWhiskerLeft _ (representedAffineDerivedEquivalenceInverseIso U) ≪≫
      Functor.isoWhiskerLeft (AlgebraicSpace.Dqc (representedSpace V)).ι (pushSectionsIso g) ≪≫
        Functor.isoWhiskerRight (representedAffineDerivedEquivalenceInverseIso V).symm R
  Functor.isoWhiskerLeft _ e₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (representedAffineDerivedEquivalence B S hS V).unitIso.symm R ≪≫
      R.leftUnitor

/-- Restriction of scalars along `Γ(U) → Γ(V)` is left adjoint to `g^×`, for the equivalences
`D(Γ(U)) ≌ D_qc(U)` and `D(Γ(V)) ≌ D_qc(V)`. -/
def restrictScalarsUpperTimesAdj :
    DerivedCategory.restrictScalarsFunctor (representedAffineCommRingCatHom B S hS g).hom ⊣
      (representedAffineDerivedEquivalence B S hS U).functor ⋙
        upperTimes (representedSpaceMap B S hS g) hg ⋙
          (representedAffineDerivedEquivalence B S hS V).inverse :=
  ((representedAffineDerivedEquivalence B S hS V).toAdjunction.comp
    ((upperTimesAdj _ hg).comp
      (representedAffineDerivedEquivalence B S hS U).symm.toAdjunction)).ofNatIsoLeft
        (pushQcEquivalenceIso g hg)

/-- **The kernels of the two adjoints along a closed immersion**, over an affine base: let
`g : V ⟶ U` be a morphism of affine schemes, `U` Noetherian, with `Γ(U) → Γ(V)` surjective.  Then
`Lg^*H = 0` if and only if `g^×H = 0`, for `H ∈ D_qc(U)`. -/
theorem isZero_pullQc_iff_isZero_upperTimes_of_surjective
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
    (hφ : Function.Surjective (representedAffineCommRingCatHom B S hS g).hom)
    (H : (AlgebraicSpace.Dqc (representedSpace U)).FullSubcategory) :
    IsZero ((pullQc (representedSpaceMap B S hS g)).obj H) ↔
      IsZero ((upperTimes (representedSpaceMap B S hS g) hg).obj H) := by
  let eU := representedAffineDerivedEquivalence B S hS U
  let eV := representedAffineDerivedEquivalence B S hS V
  let M := eU.inverse.obj H
  let L := (representedAffineDerivedExtension B S hS g).functor
  have key := DerivedCategory.isZero_leftAdjoint_obj_iff_isZero_rightAdjoint_obj hφ
    (RingTheory.TorIndependence.totalDerivedExtensionScalarsAdjunction
      (representedAffineCommRingCatHom B S hS g).hom) (restrictScalarsUpperTimesAdj g hg) M
  have h₁ : IsZero ((pullQc (representedSpaceMap B S hS g)).obj H) ↔ IsZero (L.obj M) := by
    let e : (pullQc (representedSpaceMap B S hS g)).obj H ≅ eV.functor.obj (L.obj M) :=
      (pullQc _).mapIso (eU.counitIso.app H).symm ≪≫
        ObjectProperty.isoMk _ ((representedAffineDerivedBaseChangeIso B S hS g).app M)
    exact e.isZero_iff.trans
      ⟨IsZero.of_full_of_faithful_of_isZero eV.functor _, eV.functor.map_isZero⟩
  have h₂ : IsZero ((upperTimes (representedSpaceMap B S hS g) hg).obj H) ↔
      IsZero (eV.inverse.obj ((upperTimes _ hg).obj (eU.functor.obj M))) :=
    ((upperTimes _ hg).mapIso (eU.counitIso.app H)).symm.isZero_iff.trans
      ⟨eV.inverse.map_isZero, IsZero.of_full_of_faithful_of_isZero eV.inverse _⟩
  exact h₁.trans (key.trans h₂.symm)

end Affine

/-- A closed immersion `i : U ⟶ V` into a Noetherian algebraic space becomes, after an étale
surjective base change `θ : T ⟶ V` with `T` affine and Noetherian, a closed immersion of affine
schemes. -/
theorem exists_isPullback_representedSpaceMap_of_isClosedImmersion {U V : AlgebraicSpaces B S hS}
    (i : U ⟶ V) (hi : IsClosedImmersion B S hS i.hom) (hVN :
      IsNoetherian B S hS V.1) :
    ∃ (T' T : BigFppfOver B S hS) (g : T' ⟶ T) (σ : representedSpace T' ⟶ U)
      (θ : representedSpace T ⟶ V), IsPullback σ (representedSpaceMap B S hS g) i θ ∧
        IsEtale B S hS θ.hom ∧ IsSurjective B S hS θ.hom ∧
        IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧
        AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) ∧
        AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map g) := by
  obtain ⟨W, hsurj, haff, hN, -, -⟩ := exists_noetherian_chart V hVN
  let σ : representedSpace (hi.1.pullback W.1.hom) ⟶ U := ObjectProperty.homMk (hi.1.fst W.1.hom)
  refine ⟨hi.1.pullback W.1.hom, W.1.left, hi.1.snd W.1.hom, σ, ObjectProperty.homMk W.1.hom,
    IsPullback.of_map_of_faithful (ObjectProperty.ι _) (hi.1.isPullback W.1.hom), ?_, hsurj, haff,
    hN, ?_⟩
  · exact isEtale_chartToSpace B S hS V W
  · exact hi.2 _ _ _ (hi.1.isPullback W.1.hom)

/-- **The kernels of the two adjoints along a closed immersion** `i : U ⟶ V` of finite
Tor-dimension, `V` a Noetherian algebraic space: `Li^*H = 0` if and only if `i^×H = 0`, for
`H ∈ D_qc(V)` ([ILN15, Proposition A.3 (i)] for the structure sheaf of `U`). -/
theorem isZero_pullQc_iff_isZero_upperTimes_of_isClosedImmersion {U V : AlgebraicSpaces B S hS}
    (i : U ⟶ V) (hi : IsClosedImmersion B S hS i.hom) (hip : Space.IsPerfect B S hS i.hom)
    (hiq : IsQcqsHom i) (hVN : IsNoetherian B S hS V.1)
    (H : (AlgebraicSpace.Dqc V).FullSubcategory) :
    IsZero ((pullQc i).obj H) ↔ IsZero ((upperTimes i hiq).obj H) := by
  obtain ⟨T', T, g, σ, θ, sq, hθ, hθs, haff, hN, hg⟩ :=
    exists_isPullback_representedSpaceMap_of_isClosedImmersion i hi hVN
  have hip' := isProper_of_isClosedImmersion B S hS U.2 V.2 i.hom hi
  have hUN := BaseChange.isNoetherianSpace_of_isProperHom i hVN hip'
  have hTN : IsNoetherian B S hS (representedSpace T).1 :=
    isNoetherian_yoneda_of_isNoetherian T
  have hθf := isFlat_of_isEtale B S hS hθ
  have hσf : IsFlat B S hS σ.hom := isFlat_of_isPullback_of_isAlgebraicSpace B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sq) (representedSpace T).2 V.2 hθf
  have hσs : IsSurjective B S hS σ.hom := isSurjective_of_isPullback B S hS sq.flip hθs
  have hgq := isQcqsHom_of_isPullback sq hiq hTN.1 hTN.2.1
  have hσ (K : (AlgebraicSpace.Dqc U).FullSubcategory) : IsZero ((pullQc σ).obj K) ↔ IsZero K := by
    refine ⟨fun h ↦ (isZero_iff_isZero_obj _).2 ?_, fun h ↦
      (isZero_iff_isZero_obj _).2 (isZero_pull_obj σ ((isZero_iff_isZero_obj _).1 h))⟩
    exact AlgebraicSpace.isZero_of_isZero_pull_of_isFlat_of_isSurjective σ hσf hσs K.obj K.property
      ((isZero_iff_isZero_obj _).1 h)
  obtain ⟨_, hφ⟩ := AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine
    ((BigFppfOver.toScheme B S hS).map g)
  have : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let e₁ : (pullQc σ).obj ((pullQc i).obj H) ≅
      (pullQc (representedSpaceMap B S hS g)).obj ((pullQc θ).obj H) :=
    (quasicoherentDerivedModulePullbackCompIso σ i).app H ≪≫
      eqToIso (congrArg (fun k ↦ (pullQc k).obj H) sq.w) ≪≫
        (quasicoherentDerivedModulePullbackCompIso (representedSpaceMap B S hS g) θ).symm.app H
  have := isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq hiq hip' hUN hVN hTN hθf
    (isPerfect_of_isPullback_of_isFlat B S hS sq hθf hip) H
  let e₂ : (pullQc σ).obj ((upperTimes i hiq).obj H) ≅
      (upperTimes (representedSpaceMap B S hS g) hgq).obj ((pullQc θ).obj H) :=
    @asIso _ _ _ _ _ this
  rw [← hσ, ← hσ, e₁.isZero_iff, e₂.isZero_iff]
  exact isZero_pullQc_iff_isZero_upperTimes_of_surjective g hgq hφ _

end DCAG.Duality
