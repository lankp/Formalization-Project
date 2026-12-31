/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Normalization of a reduced scheme over affine opens

Let `X` be a reduced scheme whose quasi-compact opens have finitely many irreducible components.
Over an affine open `Spec A`, the normalization of `X` is the spectrum of the integral closure of
`A` in its total ring of fractions.

## Main definitions

* `AlgebraicGeometry.preimageNormalizationIsoSpecIntegralClosure`: the isomorphism.
* `AlgebraicGeometry.relativeNormalizationPreimageIso`: the corresponding isomorphism for relative
  normalizations.
* `AlgebraicGeometry.genericPointsInOpenEquivMinimalPrimes`: the generic points of `X` in an affine
  open are the minimal primes of its ring.
* `AlgebraicGeometry.genericPreimageSectionsAlgEquivFractionRing`: the sections over an affine open
  of the disjoint union of the spectra of the residue fields at the generic points form the total
  ring of fractions.

## Main results

* `AlgebraicGeometry.preimageNormalizationIsoSpecIntegralClosure_hom_comp`: the isomorphism is
  compatible with the morphisms to `Spec A`.

## Implementation notes

An affine open `U` is given with an isomorphism `Spec A ≅ U`, for any such ring `A`.

## References

* [Stacks Project, Tag 035P](https://stacks.math.columbia.edu/tag/035P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On sections, the morphism `Spec 𝒪_{X,x} ⟶ X` is the map to the stalk. -/
lemma fromSpecStalk_appLE_germ
    (X : Scheme.{u}) (U : X.Opens) (x : X) (hx : x ∈ U)
    (hle : ⊤ ≤ X.fromSpecStalk x ⁻¹ᵁ U) :
    (X.fromSpecStalk x).appLE U ⊤ hle ≫
      (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom = X.presheaf.germ U x hx := by
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc]
  have hc :
      (homOfLE (show X.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤ from le_top)).op ≫
          (homOfLE hle).op =
        𝟙 (Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens)) := Subsingleton.elim _ _
  rw [hc]
  simp

/-- The map of `f` on sections over the whole schemes is its map on global sections. -/
private lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := by
  convert Scheme.Hom.appLE_eq_app f (U := ⊤) using 1 <;> simp
  rfl

/-- On sections, the morphism `Spec κ(x) ⟶ X` is evaluation at `x`. -/
lemma fromSpecResidueField_appLE_eval
    (X : Scheme.{u}) (U : X.Opens) (x : X) (hx : x ∈ U)
    (hle : ⊤ ≤ (X.fromSpecResidueField x) ⁻¹ᵁ U) :
    (X.fromSpecResidueField x).appLE U ⊤ hle ≫
      (Scheme.ΓSpecIso (X.residueField x)).hom = X.evaluation U x hx := by
  have h1 : ⊤ ≤ X.fromSpecStalk x ⁻¹ᵁ U := fun y _ ↦ by
    have hs : X.fromSpecStalk x y ∈ Set.range (X.fromSpecStalk x) := ⟨y, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hs
    exact hs.mem_open U.isOpen hx
  have h2 : ⊤ ≤ Spec.map (X.residue x) ⁻¹ᵁ (⊤ : (Spec (X.presheaf.stalk x)).Opens) := by
    simp
  change (Spec.map (X.residue x) ≫ X.fromSpecStalk x).appLE U ⊤ hle ≫
      (Scheme.ΓSpecIso (X.residueField x)).hom = _
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (X.residue x)) (X.fromSpecStalk x)
    U ⊤ ⊤ h1 h2]
  rw [appLE_top_top, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc,
    fromSpecStalk_appLE_germ X U x hx h1]
  rfl

/-- The isomorphism between the sections over an open `U` and the global sections of the open
subscheme is given by the inclusion of `U`. -/
lemma opensTopIso_inv_eq_ι_appLE (X : Scheme.{u}) (U : X.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
  congr 1

/-- Pullback of sections over `U` to `f⁻¹(U)` and along a morphism to `f⁻¹(U)` is pullback along the
composite. -/
lemma app_comp_preimage_topIso_inv_appTop
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)
    (m : Z ⟶ (f ⁻¹ᵁ U).toScheme)
    (hle : ⊤ ≤ (m ≫ (f ⁻¹ᵁ U).ι ≫ f) ⁻¹ᵁ U) :
    f.app U ≫ (f ⁻¹ᵁ U).topIso.inv ≫ m.appTop =
      (m ≫ (f ⁻¹ᵁ U).ι ≫ f).appLE U ⊤ hle := by
  let W := f ⁻¹ᵁ U
  have hTop : ⊤ ≤ m ⁻¹ᵁ (⊤ : W.toScheme.Opens) := by simp
  rw [opensTopIso_inv_eq_ι_appLE Y W]
  have hcomp : ⊤ ≤ (W.ι ≫ f) ⁻¹ᵁ U := fun y _ ↦ y.2
  have h12 : f.app U ≫ W.topIso.inv = (W.ι ≫ f).appLE U ⊤ hcomp := by
    rw [opensTopIso_inv_eq_ι_appLE Y W]
    convert Scheme.Hom.appLE_comp_appLE W.ι f U W ⊤ le_rfl W.ι_preimage_self.ge using 1
    simp [W, Scheme.Hom.app_eq_appLE]
  rw [← opensTopIso_inv_eq_ι_appLE Y W, ← Category.assoc, h12]
  rw [← appLE_top_top m hTop, Scheme.Hom.appLE_comp_appLE m (W.ι ≫ f) U ⊤ ⊤ hcomp hTop]

/-- The irreducible components of `Spec R` correspond to the minimal primes of `R`, by their
vanishing ideals. Mathlib's `minimalPrimes.equivIrreducibleComponents` does not show this value. -/
@[ega "I 1.1.14"]
noncomputable def componentsEquivMinimalPrimes (R : Type u) [CommRing R] :
    irreducibleComponents (PrimeSpectrum R) ≃ minimalPrimes R := by
  classical
  let g : irreducibleComponents (PrimeSpectrum R) → minimalPrimes R := fun C =>
    ⟨PrimeSpectrum.vanishingIdeal (C : Set (PrimeSpectrum R)), by
      rw [← PrimeSpectrum.vanishingIdeal_irreducibleComponents R]
      exact ⟨C, C.property, rfl⟩⟩
  have hinj : Function.Injective g := fun C D h ↦ Subtype.ext <| by
    have hval := congrArg (fun I : Ideal R => PrimeSpectrum.zeroLocus (I : Set R))
      (congrArg Subtype.val h)
    simp only [g, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hval
    rwa [(isClosed_of_mem_irreducibleComponents _ C.2).closure_eq,
      (isClosed_of_mem_irreducibleComponents _ D.2).closure_eq] at hval
  have hsurj : Function.Surjective g := fun p ↦ by
    obtain ⟨C, hC, hEq⟩ : (p : Ideal R) ∈ PrimeSpectrum.vanishingIdeal ''
        irreducibleComponents (PrimeSpectrum R) := by
      rw [PrimeSpectrum.vanishingIdeal_irreducibleComponents]
      exact p.property
    exact ⟨⟨C, hC⟩, Subtype.ext hEq⟩
  exact Equiv.ofBijective g ⟨hinj, hsurj⟩

/-- The generic points of an affine open correspond to the minimal primes of its ring. -/
noncomputable def genericPointsAffineOpenEquiv {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) :
    genericPoints (U : Set X) ≃ minimalPrimes Γ(X, U) := by
  let f : U.toScheme ≃ₜ Spec Γ(X, U) := hU.isoSpec.hom.homeomorph
  letI : QuasiSober (U : Set X) := f.isOpenEmbedding.quasiSober
  let ce := irreducibleComponentsEquivOfIsPreirreducibleFiber f f.continuous f.isOpenMap
    (fun x => (Set.subsingleton_singleton.preimage f.injective).isPreirreducible) f.surjective
  let e1 : genericPoints (U : Set X) ≃ irreducibleComponents (U : Set X) := genericPoints.equiv
  let e2 : irreducibleComponents (U : Set X) ≃ irreducibleComponents (PrimeSpectrum Γ(X, U)) :=
    ce.symm.toEquiv
  let e3 : irreducibleComponents (PrimeSpectrum Γ(X, U)) ≃ minimalPrimes Γ(X, U) :=
    componentsEquivMinimalPrimes (Γ(X, U))
  exact e1.trans (e2.trans e3)

/-- The minimal prime given by a generic point of an affine open is the prime of that point. -/
lemma genericPointsAffineOpenEquiv_asIdeal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (η : genericPoints (U : Set X)) :
    ((genericPointsAffineOpenEquiv hU η : minimalPrimes Γ(X, U)) : Ideal Γ(X, U)) =
      (hU.isoSpec.hom η.1).asIdeal := by
  classical
  let f : U.toScheme ≃ₜ Spec Γ(X, U) := hU.isoSpec.hom.homeomorph
  let : QuasiSober (U : Set X) := f.isOpenEmbedding.quasiSober
  let ce := irreducibleComponentsEquivOfIsPreirreducibleFiber f f.continuous f.isOpenMap
    (fun x => (Set.subsingleton_singleton.preimage f.injective).isPreirreducible) f.surjective
  let x : U.toScheme := ⟨η.1.1, η.1.2⟩
  have hx : x = η.1 := rfl
  have hcl : f '' closure {x} = closure {f x} := by
    rw [← f.isClosedMap.closure_image_eq_of_continuous f.continuous, Set.image_singleton]
  let η' : genericPoints (PrimeSpectrum Γ(X, U)) :=
    ⟨f x, by
      change closure {f x} ∈ irreducibleComponents (PrimeSpectrum Γ(X, U))
      rw [← hcl]
      change f '' (genericPoints.component η).1 ∈ irreducibleComponents _
      exact (ce.symm (genericPoints.component η)).property⟩
  have hcomp : genericPoints.component η' = ce.symm (genericPoints.component η) :=
    Subtype.ext hcl.symm
  change PrimeSpectrum.vanishingIdeal
      (ce.symm (genericPoints.component η)).1 = _
  rw [← hcomp]
  change PrimeSpectrum.vanishingIdeal (closure ({f x} : Set (PrimeSpectrum Γ(X, U)))) = _
  rw [PrimeSpectrum.vanishingIdeal_closure]
  exact PrimeSpectrum.vanishingIdeal_singleton (f x)

/-- The generic points of `X` in an affine open correspond to the minimal primes of its ring. -/
noncomputable def genericPointsInOpenEquivMinimalPrimes
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    {η : genericPoints X // η.1 ∈ U} ≃ minimalPrimes Γ(X, U) :=
  (Scheme.genericPointsInOpenEquiv X U).trans (genericPointsAffineOpenEquiv hU)

/-- The minimal prime given by a generic point of `X` in an affine open is the prime of that point.
-/
lemma genericPointsInOpenEquivMinimalPrimes_asIdeal
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (η : {η : genericPoints X // η.1 ∈ U}) :
    ((genericPointsInOpenEquivMinimalPrimes hU η : minimalPrimes Γ(X, U)) :
        Ideal Γ(X, U)) =
      (hU.primeIdealOf ⟨η.1.1, η.2⟩).asIdeal := by
  classical
  have hη : (Scheme.genericPointsInOpenEquiv X U η).1 =
      (⟨η.1.1, η.2⟩ : U.toScheme) :=
    Subtype.ext rfl
  change ((genericPointsAffineOpenEquiv hU (Scheme.genericPointsInOpenEquiv X U η) :
      minimalPrimes Γ(X, U)) : Ideal Γ(X, U)) = _
  simpa only [IsAffineOpen.primeIdealOf, hη] using
    genericPointsAffineOpenEquiv_asIdeal hU (Scheme.genericPointsInOpenEquiv X U η)

/-- The local ring of a reduced scheme at a generic point is the residue field. -/
@[sga "3 VIB 3.11" "partial"]
lemma residue_isIso_of_genericPoint
    (X : Scheme.{u}) [IsReduced X] (η : genericPoints X) :
    IsIso (X.residue η.1) := by
  let : Field (X.presheaf.stalk η.1) :=
    (isField_stalk_of_closure_mem_irreducibleComponents X η.1 η.2).toField
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨RingHom.injective (X.residue η.1).hom, X.residue_surjective η.1⟩

/-- The residue field of a reduced scheme at a generic point in an affine open is the localization
of the ring of the open at the prime of the point. -/
lemma residueField_isLocalizationAtPrime
    {X : Scheme.{u}} [IsReduced X] {U : X.Opens} (hU : IsAffineOpen U)
    (η : {η : genericPoints X // η.1 ∈ U}) :
    letI : Algebra Γ(X, U) (X.residueField η.1.1) :=
      (X.evaluation U η.1.1 η.2).hom.toAlgebra
    IsLocalization.AtPrime (X.residueField η.1.1)
      (hU.primeIdealOf ⟨η.1.1, η.2⟩).asIdeal := by
  let x : U := ⟨η.1.1, η.2⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk η.1.1) :=
    X.presheaf.algebra_section_stalk x
  let : IsLocalization.AtPrime (X.presheaf.stalk η.1.1)
      (hU.primeIdealOf x).asIdeal := hU.isLocalization_stalk x
  let : Algebra Γ(X, U) (X.residueField η.1.1) :=
    (X.evaluation U η.1.1 η.2).hom.toAlgebra
  let : IsIso (X.residue η.1.1) := residue_isIso_of_genericPoint X η.1
  let hres : (X.presheaf.stalk η.1.1) ≃+* (X.residueField η.1.1) :=
    (asIso (X.residue η.1.1)).commRingCatIsoToRingEquiv
  let hAlg : (X.presheaf.stalk η.1.1) ≃ₐ[Γ(X, U)] (X.residueField η.1.1) :=
    AlgEquiv.ofRingEquiv (f := hres) fun _ ↦ rfl
  exact IsLocalization.isLocalization_of_algEquiv
    (hU.primeIdealOf x).asIdeal.primeCompl hAlg

/-- The morphism from the disjoint union of the spectra of the residue fields at the generic points
of `X` in an open `U` to the one for all generic points. -/
noncomputable def genericPointResidueSpectrumInclusion (X : Scheme.{u}) (U : X.Opens) :
    (∐ fun η : {η : genericPoints X // η.1 ∈ U} => Spec (.of (X.residueField η.1.1))) ⟶
      Scheme.genericPointResidueSpectrum X :=
  Sigma.desc fun η => Sigma.ι (fun ξ : genericPoints X => Spec (.of (X.residueField ξ.1))) η.1

/-- On the member of a generic point, `genericPointResidueSpectrumInclusion` followed by the
morphism to `X` is the canonical morphism from the spectrum of the residue field. -/
@[reassoc]
lemma ι_genericPointResidueSpectrumInclusion_comp (X : Scheme.{u}) (U : X.Opens)
    (η : {η : genericPoints X // η.1 ∈ U}) :
    Sigma.ι (fun η : {η : genericPoints X // η.1 ∈ U} => Spec (.of (X.residueField η.1.1))) η ≫
      genericPointResidueSpectrumInclusion X U ≫ Scheme.fromGenericPointResidueFields X =
        X.fromSpecResidueField η.1.1 := by
  exact (Sigma.ι_comp_desc_assoc _ _ _).trans
    (Scheme.genericPointResidueSpectrum_ι_fromGenericPointResidueFields X η.1)

/-- The inclusion of the disjoint union for the generic points in `U` is an open immersion. -/
instance (X : Scheme.{u}) (U : X.Opens) :
    IsOpenImmersion (genericPointResidueSpectrumInclusion X U) := by
  let C : genericPoints X → Scheme := fun η => Spec (.of (X.residueField η.1))
  refine isOpenImmersion_sigmaDesc (fun η : {η : genericPoints X // η.1 ∈ U} => C η.1)
    (fun η => Sigma.ι C η.1) fun i j hij => Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hz : Sigma.ι C i.1 x ∈
      (Sigma.ι C i.1).opensRange ⊓ (Sigma.ι C j.1).opensRange := ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
  rwa [disjoint_iff.mp (disjoint_opensRange_sigmaι C i.1 j.1 fun h ↦ hij (Subtype.ext h))] at hz

/-- The image of `genericPointResidueSpectrumInclusion X U` is the preimage of `U`. -/
lemma range_genericPointResidueSpectrumInclusion (X : Scheme.{u}) (U : X.Opens) :
    Set.range (genericPointResidueSpectrumInclusion X U) =
      Scheme.fromGenericPointResidueFields X ⁻¹' (U : Set X) := by
  let C : genericPoints X → Scheme := fun η => Spec (.of (X.residueField η.1))
  let B : {η : genericPoints X // η.1 ∈ U} → Scheme := fun η => C η.1
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨⟨η, x⟩, rfl⟩ := (sigmaMk B).surjective w
    have h := congrArg (fun h : B η ⟶ X => h x) (ι_genericPointResidueSpectrumInclusion_comp X U η)
    rw [sigmaMk_mk]
    exact Set.mem_preimage.mpr ((h.trans (Scheme.fromSpecResidueField_apply _ _)).symm ▸ η.2)
  · intro hz
    obtain ⟨⟨η, x⟩, rfl⟩ := (sigmaMk C).surjective z
    have h := congrArg (fun h : C η ⟶ X => h x)
      (Scheme.genericPointResidueSpectrum_ι_fromGenericPointResidueFields X η)
    rw [sigmaMk_mk] at hz ⊢
    have hη : η.1 ∈ U := (h.trans (Scheme.fromSpecResidueField_apply _ _)) ▸ hz
    exact ⟨Sigma.ι B ⟨η, hη⟩ x, congrArg (fun h : B ⟨η, hη⟩ ⟶ ∐ C => h x)
      (Sigma.ι_comp_desc (fun η : {η : genericPoints X // η.1 ∈ U} => Sigma.ι C η.1) ⟨η, hη⟩)⟩

/-- The preimage of an open `U` in the disjoint union of the spectra of the residue fields at the
generic points of `X` is the disjoint union for the generic points in `U`. -/
noncomputable def genericPreimageIsoSigma (X : Scheme.{u}) (U : X.Opens) :
    (∐ fun η : {η : genericPoints X // η.1 ∈ U} =>
      Spec (.of (X.residueField η.1.1))) ≅
        (Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U).toScheme :=
  IsOpenImmersion.isoOfRangeEq (genericPointResidueSpectrumInclusion X U)
    (Scheme.Opens.ι (Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U))
    ((range_genericPointResidueSpectrumInclusion X U).trans
      (Scheme.Opens.range_ι (Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U)).symm)

/-- Followed by the inclusion of the preimage of `U`, the isomorphism `genericPreimageIsoSigma` is
the inclusion of the disjoint union for the generic points in `U`. -/
@[reassoc]
lemma genericPreimageIsoSigma_hom_ι (X : Scheme.{u}) (U : X.Opens) :
    (genericPreimageIsoSigma X U).hom ≫ (Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U).ι =
      genericPointResidueSpectrumInclusion X U := by
  rw [genericPreimageIsoSigma]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- On the member of a generic point, the isomorphism `genericPreimageIsoSigma` followed by the
morphism to `X` is the canonical morphism from the spectrum of the residue field. -/
lemma genericPreimageIsoSigma_ι_comp (X : Scheme.{u}) (U : X.Opens)
    (η : {η : genericPoints X // η.1 ∈ U}) :
    Sigma.ι (fun η : {η : genericPoints X // η.1 ∈ U} =>
      Spec (.of (X.residueField η.1.1))) η ≫
        (genericPreimageIsoSigma X U).hom ≫
          (Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U).ι ≫
            Scheme.fromGenericPointResidueFields X =
      X.fromSpecResidueField η.1.1 := by
  rw [genericPreimageIsoSigma_hom_ι_assoc, ι_genericPointResidueSpectrumInclusion_comp]

/-- If an open `U` has finitely many generic points of `X`, the sections of
`genericPointResidueSpectrum X` over the preimage of `U` form the product of the residue fields at
these points. -/
noncomputable def genericPreimageSectionsRingEquiv (X : Scheme.{u}) (U : X.Opens)
    [Finite {η : genericPoints X // η.1 ∈ U}] :
    Γ(Scheme.genericPointResidueSpectrum X,
      Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) ≃+*
      (∀ η : {η : genericPoints X // η.1 ∈ U}, X.residueField η.1.1) := by
  classical
  let I := {η : genericPoints X // η.1 ∈ U}
  let R : I → CommRingCat := fun η => .of (X.residueField η.1.1)
  let σ := sigmaSpec R
  letI : IsIso σ := inferInstance
  let eSigma : (∐ fun η : I => Spec (R η)) ≅ Spec (.of (∀ η : I, X.residueField η.1.1)) :=
    asIso σ
  let W := Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U
  let eW : W.toScheme ≅ Spec (.of (∀ η : I, X.residueField η.1.1)) :=
    (genericPreimageIsoSigma X U).symm ≪≫ eSigma
  haveI : IsIso eW.inv.appTop := by
    change IsIso (eW.inv.app ⊤)
    infer_instance
  exact ((W.topIso).symm ≪≫ asIso eW.inv.appTop ≪≫
    Scheme.ΓSpecIso (.of (∀ η : I, X.residueField η.1.1))).commRingCatIsoToRingEquiv

/-- For a finite family of rings `R i`, the closed immersion `Spec (R i) ⟶ Spec (∏ i, R i)` is the
inclusion of a member of the disjoint union of the `Spec (R i)`. -/
lemma specMap_evalRingHom_comp_inv_sigmaSpec {I : Type u} [Finite I] (R : I → CommRingCat.{u})
    (i : I) : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i => R i) i)) ≫ inv (sigmaSpec R) =
      Sigma.ι (fun i => Spec (R i)) i := by
  rw [IsIso.comp_inv_eq]
  exact (ι_sigmaSpec R i).symm

/-- A component of `genericPreimageSectionsRingEquiv` is the restriction of sections to the
corresponding member. -/
lemma genericPreimageSectionsRingEquiv_eval_component
    (X : Scheme.{u}) (U : X.Opens)
    [Finite {η : genericPoints X // η.1 ∈ U}]
    (η : {η : genericPoints X // η.1 ∈ U}) :
    CommRingCat.ofHom (genericPreimageSectionsRingEquiv X U).toRingHom ≫
        CommRingCat.ofHom
          (Pi.evalRingHom (fun η : {η : genericPoints X // η.1 ∈ U} =>
            X.residueField η.1.1) η) =
      (Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U).topIso.inv ≫
        (Sigma.ι (fun η : {η : genericPoints X // η.1 ∈ U} =>
          Spec (.of (X.residueField η.1.1))) η ≫
            (genericPreimageIsoSigma X U).hom).appTop ≫
              (Scheme.ΓSpecIso (X.residueField η.1.1)).hom := by
  classical
  let I := {η : genericPoints X // η.1 ∈ U}
  let R : I → CommRingCat := fun η => .of (X.residueField η.1.1)
  let W := Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U
  let eW : W.toScheme ≅ Spec (.of (∀ η : I, X.residueField η.1.1)) :=
    (genericPreimageIsoSigma X U).symm ≪≫ asIso (sigmaSpec R)
  have : IsIso eW.inv.appTop := inferInstanceAs (IsIso (eW.inv.app ⊤))
  change (W.topIso.symm ≪≫ asIso eW.inv.appTop ≪≫
      Scheme.ΓSpecIso (.of (∀ η : I, X.residueField η.1.1))).hom ≫
        CommRingCat.ofHom (Pi.evalRingHom _ η) = _
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    ← Scheme.ΓSpecIso_naturality]
  have hgeom :
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom
          (fun η : I => X.residueField η.1.1) η)) ≫ eW.inv =
        Sigma.ι (fun η : I => Spec (.of (X.residueField η.1.1))) η ≫
          (genericPreimageIsoSigma X U).hom :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (genericPreimageIsoSigma X U).hom)
        (specMap_evalRingHom_comp_inv_sigmaSpec R η))
  calc
    _ = W.topIso.inv ≫
        (Spec.map (CommRingCat.ofHom (Pi.evalRingHom
          (fun η : I => X.residueField η.1.1) η)) ≫ eW.inv).appTop ≫
            (Scheme.ΓSpecIso (X.residueField η.1.1)).hom := by
      exact congrArg (W.topIso.inv ≫ ·) <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Scheme.Hom.comp_appTop _ _).symm)
    _ = _ := by rw [hgeom]

/-- Pullback of a section over `U` followed by a component of `genericPreimageSectionsRingEquiv` is
evaluation at the generic point. -/
lemma genericPreimageSectionsRingEquiv_comp_app
    (X : Scheme.{u}) (U : X.Opens)
    [Finite {η : genericPoints X // η.1 ∈ U}]
    (η : {η : genericPoints X // η.1 ∈ U}) :
    (Scheme.fromGenericPointResidueFields X).app U ≫
        CommRingCat.ofHom (genericPreimageSectionsRingEquiv X U).toRingHom ≫
          CommRingCat.ofHom
            (Pi.evalRingHom (fun η : {η : genericPoints X // η.1 ∈ U} =>
              X.residueField η.1.1) η) =
      X.evaluation U η.1.1 η.2 := by
  classical
  let f := Scheme.fromGenericPointResidueFields X
  let W := f ⁻¹ᵁ U
  let m : Spec (.of (X.residueField η.1.1)) ⟶ W.toScheme :=
    Sigma.ι (fun η : {η : genericPoints X // η.1 ∈ U} =>
      Spec (.of (X.residueField η.1.1))) η ≫ (genericPreimageIsoSigma X U).hom
  have hm : m ≫ W.ι ≫ f = X.fromSpecResidueField η.1.1 :=
    genericPreimageIsoSigma_ι_comp X U η
  have hle : ⊤ ≤ (m ≫ W.ι ≫ f) ⁻¹ᵁ U := by
    rw [hm]
    intro y _
    change X.fromSpecResidueField η.1.1 y ∈ U
    rw [Scheme.fromSpecResidueField_apply]
    exact η.2
  rw [genericPreimageSectionsRingEquiv_eval_component X U η]
  change f.app U ≫ W.topIso.inv ≫ m.appTop ≫
      (Scheme.ΓSpecIso (X.residueField η.1.1)).hom = _
  have hle' : ⊤ ≤ (X.fromSpecResidueField η.1.1) ⁻¹ᵁ U := by
    simpa only [hm] using hle
  calc
    _ = (f.app U ≫ W.topIso.inv ≫ m.appTop) ≫
        (Scheme.ΓSpecIso (X.residueField η.1.1)).hom := by rfl
    _ = (m ≫ W.ι ≫ f).appLE U ⊤ hle ≫
        (Scheme.ΓSpecIso (X.residueField η.1.1)).hom := by
      rw [app_comp_preimage_topIso_inv_appTop f U m hle]
    _ = X.evaluation U η.1.1 η.2 := by
      simpa only [hm] using fromSpecResidueField_appLE_eval X U η.1.1 η.2 hle'

/-- Let `X` be reduced and let the affine open `U` have finitely many generic points of `X`. The
product of the residue fields at these points is the total ring of fractions of `Γ(X, U)`. -/
lemma isLocalization_nonZeroDivisors_pi_residueField
    {X : Scheme.{u}} [IsReduced X] {U : X.Opens} (hU : IsAffineOpen U)
    [Finite {η : genericPoints X // η.1 ∈ U}] :
    letI (η : {η : genericPoints X // η.1 ∈ U}) : Algebra Γ(X, U) (X.residueField η.1.1) :=
      (X.evaluation U η.1.1 η.2).hom.toAlgebra
    IsLocalization (nonZeroDivisors Γ(X, U))
      (∀ η : {η : genericPoints X // η.1 ∈ U}, X.residueField η.1.1) := by
  classical
  let I := {η : genericPoints X // η.1 ∈ U}
  let R := Γ(X, U)
  let S := Γ(Scheme.genericPointResidueSpectrum X,
    Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U)
  let : _root_.IsReduced R := IsReduced.component_reduced U
  let eI := genericPointsInOpenEquivMinimalPrimes hU
  let q : I → Ideal R := fun η => (eI η : Ideal R)
  let (η : I) : (q η).IsPrime := (eI η).property.left.left
  let (η : I) : Algebra R (X.residueField η.1.1) :=
    (X.evaluation U η.1.1 η.2).hom.toAlgebra
  let (η : I) : IsLocalization.AtPrime (X.residueField η.1.1) (q η) := by
    simpa only [q, eI, genericPointsInOpenEquivMinimalPrimes_asIdeal hU η] using
      residueField_isLocalizationAtPrime hU η
  let eL : (∀ η : I, X.residueField η.1.1) ≃ₐ[R]
      (∀ η : I, Localization.AtPrime (q η)) :=
    AlgEquiv.piCongrRight (fun η =>
      IsLocalization.algEquiv (q η).primeCompl (X.residueField η.1.1)
        (Localization.AtPrime (q η)))
  let : IsLocalization (nonZeroDivisors R)
      (∀ η : I, Localization.AtPrime (q η)) :=
    isLocalization_pi_localization_atPrime q
      (fun η => (eI η).property)
      (fun η ξ h => eI.injective (Subtype.ext h))
      (fun p hp ↦ (eI.surjective ⟨p, hp⟩).imp fun _ hη ↦ congrArg Subtype.val hη)
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R) eL.symm

/-- Let `X` be reduced and let the affine open `U` have finitely many generic points of `X`. The
sections of `genericPointResidueSpectrum X` over the preimage of `U` form the total ring of
fractions of `Γ(X, U)`. -/
noncomputable def genericPreimageSectionsAlgEquivFractionRing
    {X : Scheme.{u}} [IsReduced X] (U : X.Opens) (hU : IsAffineOpen U)
    [Finite {η : genericPoints X // η.1 ∈ U}] :
    letI := (Scheme.fromGenericPointResidueFields X).app U |>.hom.toAlgebra
    Γ(Scheme.genericPointResidueSpectrum X,
      Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
        FractionRing Γ(X, U) := by
  letI : Algebra Γ(X, U) Γ(Scheme.genericPointResidueSpectrum X,
      Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) :=
    (Scheme.fromGenericPointResidueFields X).app U |>.hom.toAlgebra
  letI (η : {η : genericPoints X // η.1 ∈ U}) : Algebra Γ(X, U) (X.residueField η.1.1) :=
    (X.evaluation U η.1.1 η.2).hom.toAlgebra
  haveI := isLocalization_nonZeroDivisors_pi_residueField hU
  let eS : Γ(Scheme.genericPointResidueSpectrum X,
      Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
        (∀ η : {η : genericPoints X // η.1 ∈ U}, X.residueField η.1.1) :=
    AlgEquiv.ofRingEquiv (f := genericPreimageSectionsRingEquiv X U) fun r ↦ funext fun η ↦
      congrArg (fun k : Γ(X, U) ⟶ X.residueField η.1.1 => k r)
        (genericPreimageSectionsRingEquiv_comp_app X U η)
  exact eS.trans (IsLocalization.algEquiv (nonZeroDivisors Γ(X, U)) _ (FractionRing Γ(X, U)))

/-- The integral closures in an algebra of two isomorphic base rings are isomorphic. -/
noncomputable def integralClosureRingEquivOfBaseRingEquiv
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A S] [Algebra R S] (e : A ≃+* R)
    (h : (algebraMap R S).comp e.toRingHom = algebraMap A S) :
    integralClosure R S ≃+* integralClosure A S :=
  { toFun := fun x => ⟨x.1, (RingEquiv.isIntegral_iff e h x.1).mpr x.2⟩
    invFun := fun x => ⟨x.1, (RingEquiv.isIntegral_iff e h x.1).mp x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

/-- An isomorphism `Spec A ≅ U` with an open `U` gives an isomorphism of `A` with the ring of `U`.
-/
noncomputable def affineOpenCoordinateRingEquiv
    {X : Scheme.{u}} {A : Type u} [CommRing A]
    (U : X.Opens) (e : Spec (.of A) ≅ U.toScheme) :
    A ≃+* Γ(X, U) := by
  haveI : IsIso e.inv.appTop := by
    change IsIso (e.inv.app ⊤)
    infer_instance
  exact ((Scheme.ΓSpecIso (.of A)).symm ≪≫ asIso e.inv.appTop ≪≫
    U.topIso).commRingCatIsoToRingEquiv

/-- The morphism of spectra given by `affineOpenCoordinateRingEquiv` is the given isomorphism, up to
the canonical one for `U`. -/
lemma affineOpenCoordinateRingEquiv_specMap
    {X : Scheme.{u}} {A : Type u} [CommRing A]
    (U : X.Opens) (hU : IsAffineOpen U)
    (e : Spec (.of A) ≅ U.toScheme) :
    Spec.map (CommRingCat.ofHom (affineOpenCoordinateRingEquiv U e).toRingHom) =
      hU.isoSpec.inv ≫ e.inv := by
  rw [← cancel_epi hU.isoSpec.hom]
  simp only [Iso.hom_inv_id_assoc]
  have heR : CommRingCat.ofHom (affineOpenCoordinateRingEquiv U e).toRingHom =
      (Scheme.ΓSpecIso (.of A)).inv ≫ e.inv.appTop ≫ U.topIso.hom := by
    rfl
  rw [heR]
  have : IsAffine U.toScheme := hU
  change (U.toScheme.isoSpec.hom ≫ Spec.map U.topIso.inv) ≫
    Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ e.inv.appTop ≫ U.topIso.hom) = e.inv
  simp only [Spec.map_comp, Category.assoc]
  simp only [← Spec.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Spec.map_comp]
  rw [← Category.assoc, Scheme.isoSpec_hom_naturality e.inv]
  simp [Scheme.isoSpec_Spec_hom]

/-- Let `X` be reduced and `Spec A ≅ U` an affine open with finitely many generic points of `X`. The
sections of `genericPointResidueSpectrum X` over the preimage of `U` form the total ring of
fractions of `A`. -/
noncomputable def genericPreimageSectionsRingEquivFractionRingAffine
    {X : Scheme.{u}} [IsReduced X] {A : Type u} [CommRing A]
    (U : X.Opens) (hU : IsAffineOpen U)
    (e : Spec (.of A) ≅ U.toScheme)
    [Finite {η : genericPoints X // η.1 ∈ U}] :
    Γ(Scheme.genericPointResidueSpectrum X,
      Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) ≃+* FractionRing A := by
  letI : Algebra Γ(X, U)
      Γ(Scheme.genericPointResidueSpectrum X,
        Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) :=
    (Scheme.fromGenericPointResidueFields X).app U |>.hom.toAlgebra
  let eR := affineOpenCoordinateRingEquiv U e
  let eS := genericPreimageSectionsAlgEquivFractionRing U hU
  let eQ : FractionRing Γ(X, U) ≃+* FractionRing A :=
    IsFractionRing.ringEquivOfRingEquiv eR.symm
  exact eS.toRingEquiv.trans eQ

/-- The isomorphism `genericPreimageSectionsRingEquivFractionRingAffine` is one of `A`-algebras. -/
lemma genericPreimageSectionsRingEquivFractionRingAffine_commutes
    {X : Scheme.{u}} [IsReduced X] {A : Type u} [CommRing A]
    (U : X.Opens) (hU : IsAffineOpen U)
    (e : Spec (.of A) ≅ U.toScheme)
    [Finite {η : genericPoints X // η.1 ∈ U}] (a : A) :
    (genericPreimageSectionsRingEquivFractionRingAffine U hU e)
        ((Scheme.fromGenericPointResidueFields X).app U
          ((affineOpenCoordinateRingEquiv U e) a)) =
      algebraMap A (FractionRing A) a := by
  let eR := affineOpenCoordinateRingEquiv U e
  let : Algebra Γ(X, U)
      Γ(Scheme.genericPointResidueSpectrum X,
        Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) :=
    (Scheme.fromGenericPointResidueFields X).app U |>.hom.toAlgebra
  let eS := genericPreimageSectionsAlgEquivFractionRing U hU
  let eQ : FractionRing Γ(X, U) ≃+* FractionRing A :=
    IsFractionRing.ringEquivOfRingEquiv eR.symm
  unfold genericPreimageSectionsRingEquivFractionRingAffine
  change eQ (eS ((Scheme.fromGenericPointResidueFields X).app U (eR a))) = _
  change eQ (eS (algebraMap Γ(X, U)
    Γ(Scheme.genericPointResidueSpectrum X,
      Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) (eR a))) = _
  rw [eS.commutes]
  simp [eQ]

/-- Over an affine open `U`, the relative normalization of a quasi-compact and quasi-separated
morphism `f : Y ⟶ X` is the spectrum of the integral closure of `Γ(X, U)` in `Γ(Y, f⁻¹(U))`. -/
noncomputable def relativeNormalizationPreimageIso
    {Y X : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f] [QuasiSeparated f]
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    (f.fromNormalization ⁻¹ᵁ U).toScheme ≅
      Spec (.of (integralClosure Γ(X, U) Γ(Y, f ⁻¹ᵁ U))) := by
  letI : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  exact (hU.preimage f.fromNormalization).isoSpec ≪≫
    Scheme.Spec.mapIso (f.normalizationObjIso hU).symm.op

/-- The isomorphism `relativeNormalizationPreimageIso` is compatible with the morphisms to `U`. -/
lemma relativeNormalizationPreimageIso_comp
    {Y X : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f] [QuasiSeparated f]
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    (relativeNormalizationPreimageIso f U hU).hom ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(X, U) (integralClosure Γ(X, U) Γ(Y, f ⁻¹ᵁ U)))) =
      (f.fromNormalization ∣_ U) ≫ hU.isoSpec.hom := by
  let : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  dsimp [relativeNormalizationPreimageIso]
  simp only [IsAffineOpen.isoSpec_hom]
  rw [← Scheme.Opens.toSpecΓ_naturality f.fromNormalization U, f.fromNormalization_app hU,
    Spec.map_comp]
  rfl

/-- An affine open of a scheme whose quasi-compact opens have finitely many irreducible components
contains finitely many generic points. -/
lemma finite_genericPoints_mem_of_isAffineOpen {X : Scheme.{u}}
    (hX : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    {U : X.Opens} (hU : IsAffineOpen U) : Finite {η : genericPoints X // η.1 ∈ U} :=
  have : Finite (genericPoints (U : Set X)) :=
    (genericPoints.finite (hX U hU.isCompact)).to_subtype
  Finite.of_injective (Scheme.genericPointsInOpenEquiv X U)
    (Scheme.genericPointsInOpenEquiv X U).injective

/-- Let `X` be reduced and `Spec A ≅ U` an affine open with finitely many generic points of `X`. The
integral closure of `Γ(X, U)` in the sections of `genericPointResidueSpectrum X` over the preimage
of `U` is isomorphic to the integral closure of `A` in its total ring of fractions. -/
noncomputable def integralClosureGenericPreimageSectionsEquiv
    {X : Scheme.{u}} [IsReduced X] {A : Type u} [CommRing A] (U : X.Opens) (hU : IsAffineOpen U)
    (e : Spec (.of A) ≅ U.toScheme) [Finite {η : genericPoints X // η.1 ∈ U}] :
    letI := ((Scheme.fromGenericPointResidueFields X).app U).hom.toAlgebra
    integralClosure Γ(X, U) Γ(Scheme.genericPointResidueSpectrum X,
      Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U) ≃+* integralClosure A (FractionRing A) := by
  let f := Scheme.fromGenericPointResidueFields X
  let R := Γ(X, U)
  let S := Γ(Scheme.genericPointResidueSpectrum X, f ⁻¹ᵁ U)
  let eR : A ≃+* R := affineOpenCoordinateRingEquiv U e
  letI : Algebra R S := (f.app U).hom.toAlgebra
  letI : Algebra A S := ((f.app U).hom.comp eR.toRingHom).toAlgebra
  let eBase : integralClosure R S ≃+* integralClosure A S :=
    integralClosureRingEquivOfBaseRingEquiv eR rfl
  let eS : S ≃+* FractionRing A :=
    genericPreimageSectionsRingEquivFractionRingAffine U hU e
  let eSA : S ≃ₐ[A] FractionRing A :=
    AlgEquiv.ofRingEquiv (f := eS)
      (genericPreimageSectionsRingEquivFractionRingAffine_commutes U hU e)
  exact eBase.trans eSA.mapIntegralClosure.toRingEquiv

/-- The isomorphism `integralClosureGenericPreimageSectionsEquiv` is compatible with the maps from
`A` and `Γ(X, U)`. -/
lemma integralClosureGenericPreimageSectionsEquiv_symm_comp_algebraMap
    {X : Scheme.{u}} [IsReduced X] {A : Type u} [CommRing A] (U : X.Opens) (hU : IsAffineOpen U)
    (e : Spec (.of A) ≅ U.toScheme) [Finite {η : genericPoints X // η.1 ∈ U}] :
    letI := ((Scheme.fromGenericPointResidueFields X).app U).hom.toAlgebra
    CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A))) ≫
        (integralClosureGenericPreimageSectionsEquiv U hU e).symm.toCommRingCatIso.hom =
      (affineOpenCoordinateRingEquiv U e).toCommRingCatIso.hom ≫
        CommRingCat.ofHom (algebraMap Γ(X, U) (integralClosure Γ(X, U)
          Γ(Scheme.genericPointResidueSpectrum X,
            Scheme.fromGenericPointResidueFields X ⁻¹ᵁ U))) := by
  let := ((Scheme.fromGenericPointResidueFields X).app U).hom.toAlgebra
  ext a
  have h : (integralClosureGenericPreimageSectionsEquiv U hU e).symm (algebraMap A _ a) =
      algebraMap Γ(X, U) _ (affineOpenCoordinateRingEquiv U e a) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext
      (genericPreimageSectionsRingEquivFractionRingAffine_commutes U hU e a).symm
  exact congrArg Subtype.val h

/-- Let `X` be a reduced scheme whose quasi-compact opens have finitely many irreducible components,
and `Spec A ≅ U` an affine open. The normalization of `X` over `U` is the spectrum of the integral
closure of `A` in its total ring of fractions. -/
noncomputable def preimageNormalizationIsoSpecIntegralClosure
    {X : Scheme.{u}} [IsReduced X]
    (hX : ∀ V : X.Opens,
      IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    {A : Type u} [CommRing A] (U : X.Opens)
    (e : Spec (.of A) ≅ U.toScheme) :
    (Scheme.normalization X hX ⁻¹ᵁ U).toScheme ≅
      Spec (.of (integralClosure A (FractionRing A))) := by
  letI : QuasiCompact (Scheme.fromGenericPointResidueFields X) :=
    Scheme.quasiCompactFromGenericPointResidueFields X hX
  letI : QuasiSeparated (Scheme.fromGenericPointResidueFields X) :=
    Scheme.quasiSeparatedFromGenericPointResidueFields X
  have hU : IsAffineOpen U := IsAffine.of_isIso e.inv
  haveI := finite_genericPoints_mem_of_isAffineOpen hX hU
  exact relativeNormalizationPreimageIso (Scheme.fromGenericPointResidueFields X) U hU ≪≫
    Scheme.Spec.mapIso
      (integralClosureGenericPreimageSectionsEquiv U hU e).toCommRingCatIso.symm.op

/-- **Stacks 035P.** The isomorphism of the normalization over an affine open `Spec A` with the
spectrum of the integral closure of `A` in its total ring of fractions is compatible with the
morphisms to `Spec A`. -/
@[stacks 035P "affine_normalization"]
theorem preimageNormalizationIsoSpecIntegralClosure_hom_comp
    {X : Scheme.{u}} [IsReduced X]
    (hX : ∀ V : X.Opens,
      IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    {A : Type u} [CommRing A] (U : X.Opens)
    (e : Spec (.of A) ≅ U.toScheme) :
    (preimageNormalizationIsoSpecIntegralClosure hX U e).hom ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap A (integralClosure A (FractionRing A)))) =
      (Scheme.normalization X hX ∣_ U) ≫ e.inv := by
  let f := Scheme.fromGenericPointResidueFields X
  let : QuasiCompact f := Scheme.quasiCompactFromGenericPointResidueFields X hX
  let : QuasiSeparated f := Scheme.quasiSeparatedFromGenericPointResidueFields X
  have hU : IsAffineOpen U := IsAffine.of_isIso e.inv
  have := finite_genericPoints_mem_of_isAffineOpen hX hU
  let : Algebra Γ(X, U) Γ(Scheme.genericPointResidueSpectrum X, f ⁻¹ᵁ U) :=
    (f.app U).hom.toAlgebra
  change ((relativeNormalizationPreimageIso f U hU).hom ≫
      Spec.map (integralClosureGenericPreimageSectionsEquiv U hU e).symm.toCommRingCatIso.hom) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap A (integralClosure A (FractionRing A)))) =
      (f.fromNormalization ∣_ U) ≫ e.inv
  rw [Category.assoc, ← Spec.map_comp,
    integralClosureGenericPreimageSectionsEquiv_symm_comp_algebraMap, Spec.map_comp,
    ← Category.assoc, relativeNormalizationPreimageIso_comp f U hU]
  change (f.fromNormalization ∣_ U ≫ hU.isoSpec.hom) ≫
    Spec.map (CommRingCat.ofHom (affineOpenCoordinateRingEquiv U e).toRingHom) =
      (f.fromNormalization ∣_ U) ≫ e.inv
  rw [affineOpenCoordinateRingEquiv_specMap U hU e]
  simp
end AlgebraicGeometry
