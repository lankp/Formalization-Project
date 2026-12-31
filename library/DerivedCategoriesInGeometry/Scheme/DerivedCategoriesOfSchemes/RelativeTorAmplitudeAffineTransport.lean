/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeAffineTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism

/-!
# Tor amplitude over the base and isomorphisms of schemes

Tor amplitude of an object of `D(𝒪_X)` relative to `f : X ⟶ Y` does not change when `f` is replaced
by an isomorphic morphism. In particular, for affine schemes one may take the morphism of the
spectra of the rings of global sections.

## Main definitions

* `AlgebraicGeometry.derivedPullbackSelfIso`

## Main results

* `AlgebraicGeometry.hasTorAmplitudeOver_derivedPullback_iff`
* `AlgebraicGeometry.hasTorAmplitudeOver_specMap_appTop_iff`
* `AlgebraicGeometry.hasTorAmplitudeOver_resLE_iff`

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open AlgebraicGeometry AlgebraicGeometry.BaseChangeTorAmplitude
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.TorAmplitude

/-- A complex has Tor amplitude in `[a, b]` if and only if its restriction of scalars along a ring
isomorphism has. -/
public theorem hasTorAmplitudeCanonicalLift_restrictScalars_ringEquiv_iff
    {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (N : CochainComplex (ModuleCat.{u} S) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj N)) a b ↔
      HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj N) a b := by
  have h {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) :
      HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj K) a b ↔
        HasTorAmplitudeCanonical R (DerivedCategory.Q.obj K) a b :=
    ⟨hasTorAmplitudeCanonical_of_moduleLift _ a b, hasTorAmplitudeCanonical_moduleLift _ a b⟩
  rw [h, h]
  exact AffineRelativeTorAmplitude.hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff e N a b

/-- Let `τ = σ ∘ ρ` with `ρ` an isomorphism. The restriction of a complex along `τ` has Tor
amplitude in `[a, b]` if and only if its restriction along `σ` has. -/
public theorem hasTorAmplitudeCanonicalLift_restrictScalars_comp_iff
    {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    (σ : S →+* A) (ρ : R →+* S) (τ : R →+* A) (e : R ≃+* S)
    (he : e.toRingHom = ρ) (hτ : τ = σ.comp ρ)
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars τ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) a b ↔
      HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
        a b := by
  subst he
  refine Iff.trans ?_ (hasTorAmplitudeCanonicalLift_restrictScalars_ringEquiv_iff e
    (((ModuleCat.restrictScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) a b)
  have hiso := (Functor.mapHomologicalComplexCompIso
    (ModuleCat.restrictScalarsComp'.{u} e.toRingHom σ τ hτ).symm (ComplexShape.up ℤ)).app M
  exact ⟨fun h ↦ hasTorAmplitudeCanonicalLift_of_iso (DerivedCategory.Q.mapIso hiso.symm) a b h,
    fun h ↦ hasTorAmplitudeCanonicalLift_of_iso (DerivedCategory.Q.mapIso hiso) a b h⟩

end DCAG.TorAmplitude

namespace AlgebraicGeometry

/-! ### Changing the base along an isomorphism -/

/-- Let `d` be an isomorphism. An object has Tor amplitude in `[a, b]` relative to `f ≫ d` if and
only if it has relative to `f`. -/
public theorem hasTorAmplitudeOver_comp_iff {X Y Z : Scheme.{u}} (f : X ⟶ Y) (d : Y ⟶ Z)
    [IsIso d] (E : DerivedCategory X.Modules) (a b : ℤ) :
    HasTorAmplitudeOver (f ≫ d) E a b ↔ HasTorAmplitudeOver f E a b := by
  have key : ∀ (K : CochainComplex X.Modules ℤ) (x : X),
      HasTorAmplitudeCanonicalLift.{u, u, u}
          (DerivedCategory.Q.obj (relativeStalkComplex (f ≫ d) K x)) a b ↔
        HasTorAmplitudeCanonicalLift.{u, u, u}
          (DerivedCategory.Q.obj (relativeStalkComplex f K x)) a b := fun K x ↦
    hasTorAmplitudeCanonicalLift_restrictScalars_comp_iff (f.stalkMap x).hom
      (d.stalkMap (f.base x)).hom ((f ≫ d).stalkMap x).hom
      (asIso (d.stalkMap (f.base x))).commRingCatIsoToRingEquiv rfl
      (DCAG.ModuleSkyscraper.stalkMap_hom_comp f d x) _ a b
  exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun x ↦ (key K x).1 (h x)⟩,
    fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun x ↦ (key K x).2 (h x)⟩⟩

/-! ### Changing the source along an isomorphism -/

/-- For an isomorphism `e` of schemes, the isomorphism `Le^*(L(e⁻¹)^*E) ≅ E`. -/
public def derivedPullbackSelfIso {X X' : Scheme.{u}} (e : X ≅ X')
    (E : DerivedCategory X.Modules) :
    (derivedPullback e.hom.toLRSHom.toShHom).obj
        ((derivedPullback e.inv.toLRSHom.toShHom).obj E) ≅ E :=
  (DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackInvHomIso
    ((Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso e)).app E

/-- Let `e : X ≅ X'`. An object `E` has Tor amplitude in `[a, b]` relative to `f : X ⟶ Y` if and
only if `L(e⁻¹)^*E` has relative to `e⁻¹ ≫ f`. -/
public theorem hasTorAmplitudeOver_derivedPullback_inv_comp_iff {X X' Y : Scheme.{u}}
    (e : X ≅ X') (f : X ⟶ Y) (E : DerivedCategory X.Modules) (a b : ℤ) :
    HasTorAmplitudeOver (e.inv ≫ f) ((derivedPullback e.inv.toLRSHom.toShHom).obj E) a b ↔
      HasTorAmplitudeOver f E a b := by
  refine ⟨fun h ↦ ?_, hasTorAmplitudeOver_derivedPullback_of_isOpenImmersion f e.inv E a b⟩
  have h' := hasTorAmplitudeOver_derivedPullback_of_isOpenImmersion (e.inv ≫ f) e.hom
    ((derivedPullback e.inv.toLRSHom.toShHom).obj E) a b h
  rw [show e.hom ≫ e.inv ≫ f = f by rw [← Category.assoc, e.hom_inv_id, Category.id_comp]] at h'
  exact hasTorAmplitudeOver_of_iso (derivedPullbackSelfIso e E) a b h'

/-! ### The transport -/

/-- Let `eX : X ≅ X'` and `eY : Y ≅ Y'` be isomorphisms from `f : X ⟶ Y` to `f' : X' ⟶ Y'`. An
object `E` has Tor amplitude in `[a, b]` relative to `f` if and only if `L(eX⁻¹)^*E` has relative to
`f'`. -/
public theorem hasTorAmplitudeOver_derivedPullback_iff {X X' Y Y' : Scheme.{u}}
    (eX : X ≅ X') (eY : Y ≅ Y') (f : X ⟶ Y) (f' : X' ⟶ Y') (w : f ≫ eY.hom = eX.hom ≫ f')
    (E : DerivedCategory X.Modules) (a b : ℤ) :
    HasTorAmplitudeOver f' ((derivedPullback eX.inv.toLRSHom.toShHom).obj E) a b ↔
      HasTorAmplitudeOver f E a b := by
  have hw : eX.inv ≫ f = f' ≫ eY.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact w
  refine Iff.trans ?_ (hasTorAmplitudeOver_derivedPullback_inv_comp_iff eX f E a b)
  rw [hw]
  exact (hasTorAmplitudeOver_comp_iff f' eY.inv _ a b).symm

/-- For `f : X ⟶ Y` with `X` and `Y` affine, `E` has Tor amplitude in `[a, b]` relative to `f` if
and only if its pullback to `Spec Γ(X)` has relative to `Spec Γ(X) ⟶ Spec Γ(Y)`. -/
public theorem hasTorAmplitudeOver_specMap_appTop_iff {X Y : Scheme.{u}} [IsAffine X]
    [IsAffine Y] (f : X ⟶ Y) (E : DerivedCategory X.Modules) (a b : ℤ) :
    HasTorAmplitudeOver (Spec.map f.appTop)
        ((derivedPullback X.isoSpec.inv.toLRSHom.toShHom).obj E) a b ↔
      HasTorAmplitudeOver f E a b :=
  hasTorAmplitudeOver_derivedPullback_iff X.isoSpec Y.isoSpec f (Spec.map f.appTop)
    (Scheme.isoSpec_hom_naturality f).symm E a b

/-- For affine opens `V ⊆ f⁻¹(U)`, an object on `V` has Tor amplitude in `[a, b]` relative to
`V ⟶ U` if and only if its pullback to `Spec Γ(X, V)` has relative to `Spec Γ(X, V) ⟶ Spec Γ(Y, U)`.
-/
public theorem hasTorAmplitudeOver_resLE_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (E : DerivedCategory V.toScheme.Modules) (a b : ℤ) :
    HasTorAmplitudeOver (Spec.map (f.appLE U V e))
        ((derivedPullback hV.isoSpec.inv.toLRSHom.toShHom).obj E) a b ↔
      HasTorAmplitudeOver (f.resLE U V e) E a b :=
  hasTorAmplitudeOver_derivedPullback_iff hV.isoSpec hU.isoSpec (f.resLE U V e)
    (Spec.map (f.appLE U V e)) (Scheme.Opens.toSpecΓ_SpecMap_appLE f U V e).symm E a b

end AlgebraicGeometry

end
