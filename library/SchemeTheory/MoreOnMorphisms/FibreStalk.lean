/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FibreStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk

/-!
# The local rings of the fibres of a morphism

Let `f : X ⟶ Y` be a morphism of schemes and `x` a point of `X`.  The local ring at `x` of the fibre
over `f x` is `𝒪_{X, x} / 𝔪_{f x} 𝒪_{X, x}`.

## Main definitions

* `AlgebraicGeometry.quotientStalkEquivFiberStalk`: this isomorphism.
* `AlgebraicGeometry.specMapFiberIsoSpecFiberRing`: the fibre of a morphism of spectra over a prime
  `p` is the spectrum of `κ(p) ⊗[R] S`.
* `AlgebraicGeometry.fiberIsoSpecMapFiberAppTop`: the fibre of a morphism of affine schemes is that
  of the morphism of spectra.

## Main results

* `AlgebraicGeometry.isLocallyNoetherian_fiber`: the fibres of a morphism with locally Noetherian
  source are locally Noetherian.
* `AlgebraicGeometry.quotientStalkEquivFiberStalk_mk`: the isomorphism is induced by the inclusion
  of the fibre.

## References

* [Stacks Project, Tag 0C0X](https://stacks.math.columbia.edu/tag/0C0X)
* [Stacks Project, Tag 0HA1](https://stacks.math.columbia.edu/tag/0HA1)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- A local ring `R` with a surjection to a local ring `S` that is a localization of `R` is
isomorphic to `S`. -/
private noncomputable def localizationEquivOfSurjective
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] (M : Submonoid R) [IsLocalization M S]
    (h : Function.Surjective (algebraMap R S)) : R ≃ₐ[R] S := by
  have : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ h
  have hM : M ≤ IsUnit.submonoid R := fun s hs ↦
    (isUnit_map_iff (algebraMap R S) s).mp (IsLocalization.map_units S ⟨s, hs⟩)
  letI : IsLocalization M R := IsLocalization.self hM
  exact IsLocalization.algEquiv M R S

/-- Let `R → A` be a local homomorphism of local rings and `B` a field that is a quotient of `R`.
Let `C` be a local ring that is a localization of `A ⊗[R] B` and a quotient of `A`.  Then
`C = A / 𝔪_R A`. -/
private lemma exists_quotient_equiv_of_isLocalization_tensorProduct {R A B C : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C] [IsLocalRing R] [IsLocalRing A]
    [IsLocalRing C] [Algebra R A] [Algebra R B] [IsLocalHom (algebraMap R A)] (hB : IsField B)
    (hR : Function.Surjective (algebraMap R B)) (φ : TensorProduct R A B →+* C)
    (hφ : Function.Surjective (φ.comp Algebra.TensorProduct.includeLeftRingHom))
    (M : Submonoid (TensorProduct R A B)) (hM : letI := φ.toAlgebra; IsLocalization M C) :
    ∃ e : (A ⧸ Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)) ≃+* C,
      ∀ a : A, e (Ideal.Quotient.mk _ a) =
        (φ.comp Algebra.TensorProduct.includeLeftRingHom) a := by
  let _ : Field B := hB.toField
  let I : Ideal A := Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)
  let eR : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[R] B :=
    (Ideal.quotientEquivAlgOfEq R (IsLocalRing.ker_eq_maximalIdeal (algebraMap R B) hR).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R B) hR)
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A := R) A
    (IsLocalRing.maximalIdeal R)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := A)) eR)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    ((IsLocalRing.map_maximalIdeal_le (algebraMap R A)).trans_lt
      (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  have : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := e.toRingEquiv.isLocalRing
  let _ : Algebra (TensorProduct R A B) C := φ.toAlgebra
  let eC := localizationEquivOfSurjective (S := C) M fun c ↦ (hφ c).imp' _ fun _ h ↦ h
  refine ⟨e.toRingEquiv.trans eC.toRingEquiv, fun a ↦ ?_⟩
  have he : e (Ideal.Quotient.mk I a) =
      Algebra.TensorProduct.includeLeft (R := R) (S := A) (A := A) (B := B) a := by
    simp [e, I, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change eC (e (Ideal.Quotient.mk I a)) = _
  rw [he]
  exact eC.commutes _

/-- The local ring of the fibre is the quotient of the local ring of `X` by the extension of the
maximal ideal, compatibly with the inclusion of the fibre.  Here `x` is written as the image of the
point of the fibre. -/
public theorem quotientStalk_bridge {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    ∃ e :
      ((X.presheaf.stalk (f.fiberι (f x) (f.asFiber x))) ⧸
        Ideal.map (f.stalkMap (f.fiberι (f x) (f.asFiber x))).hom
          (IsLocalRing.maximalIdeal
            (Y.presheaf.stalk (f (f.fiberι (f x) (f.asFiber x)))))) ≃+*
        ((f.fiber (f x)).presheaf.stalk (f.asFiber x)),
      ∀ b : X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)),
        e (Ideal.Quotient.mk
          (Ideal.map (f.stalkMap (f.fiberι (f x) (f.asFiber x))).hom
            (IsLocalRing.maximalIdeal
              (Y.presheaf.stalk (f (f.fiberι (f x) (f.asFiber x)))))) b) =
          ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom b := by
  let g := Y.fromSpecResidueField (f x)
  let z : (pullback f g).carrier := f.asFiber x
  let pX : pullback f g ⟶ X := pullback.fst f g
  let pY : pullback f g ⟶ Spec (Y.residueField (f x)) := pullback.snd f g
  let h : (pX ≫ f).base z = (pY ≫ g).base z :=
    congrArg (fun k : pullback f g ⟶ Y ↦ k.base z) pullback.condition
  let R := Y.presheaf.stalk ((pX ≫ f).base z)
  let A := X.presheaf.stalk (pX.base z)
  let B := (Spec (Y.residueField (f x))).presheaf.stalk (pY.base z)
  let _ : Algebra R A := (f.stalkMap (pX.base z)).hom.toAlgebra
  let ρ : R →+* B :=
    (((eqToHom (congrArg Y.presheaf.stalk h)) ≫ g.stalkMap (pY.base z)).hom)
  let _ : Algebra R B := ρ.toAlgebra
  have hρ : Function.Surjective ρ := by
    have h₁ := (ConcreteCategory.bijective_of_isIso (eqToHom (congrArg Y.presheaf.stalk h))).2
    exact (g.stalkMap_surjective (pY.base z)).comp h₁
  have hb : pY.base z = IsLocalRing.closedPoint (Y.residueField (f x)) := Subsingleton.elim _ _
  let eB : B ≃+* Y.residueField (f x) :=
    (((Spec (Y.residueField (f x))).presheaf.stalkCongr (.of_eq hb)) ≪≫
      stalkClosedPointIso (Y.residueField (f x))).commRingCatIsoToRingEquiv
  have : IsLocalHom (algebraMap R A) := f.toLRSHom.prop (pX.base z)
  obtain ⟨φ, hφ, _, M, hM⟩ := BaseChangeStalk.pullback_stalk_isLocalization f g z
  obtain ⟨e, he⟩ := exists_quotient_equiv_of_isLocalization_tensorProduct
    (eB.isField (Field.toIsField _)) hρ φ (hφ ▸ pX.stalkMap_surjective z) M hM
  exact ⟨e, fun b ↦ (he b).trans (DFunLike.congr_fun hφ b)⟩

/-- The fibre of `Spec S ⟶ Spec R` over a prime `p` is the spectrum of `κ(p) ⊗[R] S`. -/
public noncomputable def specMapFiberIsoSpecFiberRing {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p ≅
      Spec (CommRingCat.of (p.asIdeal.Fiber S)) :=
  asIso (Spec.fiberToSpecResidueFieldIso R S p).hom.left

/-- The fibre of a morphism `f` of affine schemes is the fibre of the morphism of spectra given by
the ring homomorphism on global sections. -/
public noncomputable def fiberIsoSpecMapFiberAppTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] (y : Y) :
    f.fiber y ≅ (Spec.map f.appTop).fiber (Y.isoSpec.hom y) := by
  let p : Spec Γ(Y, ⊤) := Y.isoSpec.hom y
  let q : Spec (Y.residueField y) ⟶ Spec ((Spec Γ(Y, ⊤)).residueField p) :=
    Spec.map (f := Y.isoSpec.hom.residueFieldMap y)
  have hq : IsIso q := inferInstanceAs (IsIso (Spec.map (Y.isoSpec.hom.residueFieldMap y)))
  have hright : Y.fromSpecResidueField y ≫ Y.isoSpec.hom =
      q ≫ (Spec Γ(Y, ⊤)).fromSpecResidueField p := by
    dsimp [q, p]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField
      (f := Y.isoSpec.hom) y).symm
  let m₀ : pullback f (Y.fromSpecResidueField y) ⟶
      pullback (f ≫ Y.isoSpec.hom) (Y.fromSpecResidueField y ≫ Y.isoSpec.hom) :=
    pullback.map f (Y.fromSpecResidueField y) (f ≫ Y.isoSpec.hom)
      (Y.fromSpecResidueField y ≫ Y.isoSpec.hom) (𝟙 X)
      (𝟙 (Spec (Y.residueField y))) Y.isoSpec.hom (by simp) (by simp)
  have hm₀ : IsIso m₀ := pullbackMap_of_comp_mono_isIso f
    (Y.fromSpecResidueField y) Y.isoSpec.hom
  let m₁ : pullback (f ≫ Y.isoSpec.hom)
      (Y.fromSpecResidueField y ≫ Y.isoSpec.hom) ⟶
      pullback (Spec.map f.appTop) ((Spec Γ(Y, ⊤)).fromSpecResidueField p) :=
    pullback.map (f ≫ Y.isoSpec.hom)
      (Y.fromSpecResidueField y ≫ Y.isoSpec.hom) (Spec.map f.appTop)
      ((Spec Γ(Y, ⊤)).fromSpecResidueField p) X.isoSpec.hom q (𝟙 (Spec Γ(Y, ⊤)))
      ((Category.comp_id _).trans (Scheme.isoSpec_hom_naturality f).symm)
      ((Category.comp_id _).trans hright)
  have hm₁ : IsIso m₁ := by
    dsimp [m₁]
    infer_instance
  let e₀ := asIso m₀
  let e₁ := asIso m₁
  exact e₀ ≪≫ e₁

/-- The fibres of a morphism from the spectrum of a Noetherian ring to a spectrum are locally
Noetherian. -/
private theorem isLocallyNoetherian_affine_fiber {R S : Type u}
    [CommRing R] [CommRing S] (φ : R →+* S) [IsNoetherianRing S]
    (p : PrimeSpectrum R) :
    IsLocallyNoetherian ((Spec.map (CommRingCat.ofHom φ)).fiber p) := by
  let _ : Algebra R S := φ.toAlgebra
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  have : IsNoetherianRing (p.asIdeal.Fiber S) := by
    let _ : Algebra S (p.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra
    let e := Ideal.Fiber.algEquivQuotient (R := R) (S := S) p.asIdeal
    exact isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  let W := p.asIdeal.Fiber S
  let i : (f.fiber p) ≅ Spec (.of W) := specMapFiberIsoSpecFiberRing (R := R) (S := S) p
  have : IsAffine (f.fiber p) := IsAffine.of_isIso i.hom
  have hΓ : IsNoetherianRing Γ(f.fiber p, ⊤) := isNoetherianRing_of_ringEquiv W
    ((Scheme.Γ.mapIso i.op).symm.trans (Scheme.ΓSpecIso (.of W))).commRingCatIsoToRingEquiv.symm
  apply isLocallyNoetherian_of_affine_cover (S := fun _ : Unit ↦
    ⟨⊤, isAffineOpen_top (f.fiber p)⟩)
  · simp
  · exact fun _ ↦ hΓ

/-- The fibres of a morphism from a locally Noetherian affine scheme to an affine scheme are locally
Noetherian. -/
private lemma isLocallyNoetherian_affineSource_affineTarget_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsAffine X] [IsAffine Y] [IsLocallyNoetherian X] (y : Y) :
    IsLocallyNoetherian (f.fiber y) := by
  let p : Spec Γ(Y, ⊤) := Y.isoSpec.hom y
  let e : f.fiber y ≅ (Spec.map f.appTop).fiber p := fiberIsoSpecMapFiberAppTop f y
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have : IsLocallyNoetherian ((Spec.map f.appTop).fiber p) :=
    isLocallyNoetherian_affine_fiber f.appTop.hom p
  exact isLocallyNoetherian_of_isOpenImmersion e.hom

/-- The fibres of a morphism from a locally Noetherian scheme to an affine scheme are locally
Noetherian. -/
private lemma isLocallyNoetherian_affineTarget_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsLocallyNoetherian X] [IsAffine Y] (y : Y) :
    IsLocallyNoetherian (f.fiber y) := by
  let 𝒰 := X.affineCover
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 f (Y.fromSpecResidueField y)
  apply (isLocallyNoetherian_iff_openCover 𝒱).2
  intro i
  have : IsAffine (𝒰.X i) := Scheme.isAffine_affineCover X i
  have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  have : IsLocallyNoetherian (𝒰.X i) :=
    isLocallyNoetherian_of_isOpenImmersion (𝒰.f i)
  exact isLocallyNoetherian_affineSource_affineTarget_fiber (𝒰.f i ≫ f) y

/-- The fibres of a morphism with locally Noetherian source are locally Noetherian. -/
public theorem isLocallyNoetherian_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsLocallyNoetherian X] (y : Y) :
    IsLocallyNoetherian (f.fiber y) := by
  let U := (Y.affineCover.f (Y.affineCover.idx y)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hy : y ∈ U := Y.affineCover.covers y
  let XU := (f ⁻¹ᵁ U).toScheme
  let fU : XU ⟶ U.toScheme := f ∣_ U
  let yU : U.toScheme := ⟨y, hy⟩
  have : IsAffine U.toScheme := hU
  have hUfiber : IsLocallyNoetherian (fU.fiber yU) :=
    isLocallyNoetherian_affineTarget_fiber fU yU
  let hPull := (isPullback_morphismRestrict f U).flip
  let hFib := isPullback_fiberToSpecResidueField_of_isPullback hPull yU
  let m := pullback.map fU (U.toScheme.fromSpecResidueField yU) f
    (Y.fromSpecResidueField (U.ι yU)) (f ⁻¹ᵁ U).ι
    (Spec.map ((U.ι).residueFieldMap yU)) U.ι hPull.w.symm (by simp)
  have hm : IsIso m := hFib.isIso_fst_of_isIso
  let e₀ := asIso m
  let e : fU.fiber yU ≅ f.fiber y := e₀
  exact isLocallyNoetherian_of_isOpenImmersion e.inv

/-- Every local ring of a Cohen–Macaulay scheme is Cohen–Macaulay. -/
@[ega "IV 5.7.1" "forward implication"]
public theorem isCohenMacaulayLocalRing_stalk (X : Scheme.{u})
    [IsLocallyNoetherian X] (hX : IsCohenMacaulay X) (x : X) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) := by
  obtain ⟨_, hx⟩ :=
    (((isCohenMacaulay_tfae_stalk X).out 1 2 rfl rfl).mp hX).2 x
  exact hx

/-- The local ring of the fibre at `x` is the quotient of the local ring of `X` by the extension of
the maximal ideal, compatibly with the inclusion of the fibre. -/
public lemma exists_quotientStalk_ringEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    ∃ e : ((X.presheaf.stalk x) ⧸ Ideal.map (f.stalkMap x).hom
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)))) ≃+*
        ((f.fiber (f x)).presheaf.stalk (f.asFiber x)),
      ∀ b : X.presheaf.stalk x, e (Ideal.Quotient.mk _ b) =
        ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
          ((X.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber x).symm)).hom b) := by
  have key : ∀ (a : X) (h : f.fiberι (f x) (f.asFiber x) = a),
      ∃ e : ((X.presheaf.stalk a) ⧸ Ideal.map (f.stalkMap a).hom
          (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f a)))) ≃+*
          ((f.fiber (f x)).presheaf.stalk (f.asFiber x)),
        ∀ b : X.presheaf.stalk a, e (Ideal.Quotient.mk _ b) =
          ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
            ((X.presheaf.stalkCongr (.of_eq h.symm)).hom b) := by
    rintro _ rfl
    obtain ⟨e, he⟩ := quotientStalk_bridge f x
    exact ⟨e, fun b ↦ (he b).trans (by simp [TopCat.Presheaf.stalkCongr])⟩
  exact key x (f.fiberι_asFiber x)

/-- The isomorphism `𝒪_{X, x} / 𝔪_{f x} 𝒪_{X, x} ≅ 𝒪_{X_{f x}, x}`, where `X_{f x}` is the fibre of
`f` over `f x`. -/
@[stacks 0HA1 "first isomorphism `𝒪_{X,x} ⧸ 𝔪_s 𝒪_{X,x} ≅ 𝒪_{X_s,x}`"]
public noncomputable def quotientStalkEquivFiberStalk {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    ((X.presheaf.stalk x) ⧸
      Ideal.map (f.stalkMap x).hom
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)))) ≃+*
      ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
  (exists_quotientStalk_ringEquiv f x).choose

/-- The isomorphism `quotientStalkEquivFiberStalk` is induced by the inclusion of the fibre. -/
public theorem quotientStalkEquivFiberStalk_mk {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (b : X.presheaf.stalk x) :
    quotientStalkEquivFiberStalk f x
      (Ideal.Quotient.mk
        (Ideal.map (f.stalkMap x).hom
          (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)))) b) =
        ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
          ((X.presheaf.stalkCongr
            (.of_eq (f.fiberι_asFiber x).symm)).hom b) :=
  (exists_quotientStalk_ringEquiv f x).choose_spec b

/-- The extension of the maximal ideal of `𝒪_{Z, g (f x)}` to `𝒪_{X, x}` along `f` and `g` is that
along `f ≫ g`. -/
public theorem map_map_stalkMap_maximalIdeal_eq
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    Ideal.map (f.stalkMap x).hom (Ideal.map (g.stalkMap (f x)).hom
      (IsLocalRing.maximalIdeal (Z.presheaf.stalk (g (f x))))) =
    Ideal.map ((f ≫ g).stalkMap x).hom
      (IsLocalRing.maximalIdeal (Z.presheaf.stalk (g (f x)))) := by
  rw [Scheme.Hom.stalkMap_comp]
  exact Ideal.map_map _ _

end AlgebraicGeometry
