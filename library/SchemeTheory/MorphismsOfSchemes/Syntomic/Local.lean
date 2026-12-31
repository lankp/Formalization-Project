/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Syntomic.RingHomProperty
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Smooth
import Preliminaries.CommutativeAlgebra.SyntomicLocus.Algebra
public import Mathlib.Data.List.TFAE

/-!
# Local characterizations of syntomic morphisms

* `AlgebraicGeometry.syntomicAt_tfae`: being syntomic at a point in terms of standard syntomic
  morphisms and of the local rings.

## References

* [Stacks Project, Tag 01UE](https://stacks.math.columbia.edu/tag/01UE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- A ring homomorphism that is a relative global complete intersection. -/
private def relativeGCIRingHom {R T : Type u} [CommRing R] [CommRing T]
    (φ : R →+* T) : Prop :=
  letI := φ.toAlgebra
  Algebra.IsRelativeGlobalCompleteIntersection R T

/-- The definition of `relativeGCIRingHom`. -/
private lemma relativeGCIRingHom_iff {R T : Type u} [CommRing R] [CommRing T]
    (φ : R →+* T) : relativeGCIRingHom φ ↔
      letI := φ.toAlgebra; Algebra.IsRelativeGlobalCompleteIntersection R T := Iff.rfl

/-- Being a relative global complete intersection is invariant under isomorphisms of rings. -/
private lemma relativeGCIRingHom_respectsIso :
    RingHom.RespectsIso (@relativeGCIRingHom.{u}) := by
  constructor
  · intro R S T _ _ _ φ e hφ
    let : Algebra R S := φ.toAlgebra
    let : Algebra R T := (e.toRingHom.comp φ).toAlgebra
    have : Algebra.IsRelativeGlobalCompleteIntersection R S :=
      (relativeGCIRingHom_iff φ).mp hφ
    have eAlg : S ≃ₐ[R] T := { e with commutes' := fun _ => rfl }
    exact (relativeGCIRingHom_iff _).mpr
      (Algebra.IsRelativeGlobalCompleteIntersection.of_algEquiv eAlg)
  · intro R S T _ _ _ φ e hφ
    let : Algebra R S := e.toRingHom.toAlgebra
    let : Algebra S R := e.symm.toRingHom.toAlgebra
    let : Algebra S T := φ.toAlgebra
    let : Algebra R T := (φ.comp e.toRingHom).toAlgebra
    have : IsScalarTower S R T := .of_algebraMap_eq fun s => by
      simp [RingHom.algebraMap_toAlgebra]
    have : IsScalarTower S T T := .of_algebraMap_eq fun _ => rfl
    have : IsIso (CommRingCat.ofHom (algebraMap S R)) := e.symm.toCommRingCatIso.isIso_hom
    have : IsIso (CommRingCat.ofHom (algebraMap T T)) :=
      inferInstanceAs (IsIso (𝟙 (CommRingCat.of T)))
    have : Algebra.IsPushout S T R T := CommRingCat.isPushout_iff_isPushout.mp
      (IsPushout.of_vert_isIso ⟨by
        ext s
        simp [RingHom.algebraMap_toAlgebra]⟩)
    have : Algebra.IsRelativeGlobalCompleteIntersection S T :=
      (relativeGCIRingHom_iff φ).mp hφ
    exact (relativeGCIRingHom_iff _).mpr
      (Algebra.IsRelativeGlobalCompleteIntersection.baseChange S T R T)

/-- Let `f` be syntomic at `x`, and `V` an affine open neighbourhood of `f x`. There is an affine
open neighbourhood `U` of `x` over `V` such that the ring map `Γ(S, V) → Γ(X, U)` is syntomic. -/
private theorem exists_affine_restrict_syntomic {X S : Scheme.{u}}
    (f : X ⟶ S) (x : X) (V : S.Opens) (hV : IsAffineOpen V) (hxV : f x ∈ V)
    (h : SyntomicAt f x) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (e : U.1 ≤ f ⁻¹ᵁ V),
      RingHom.Syntomic ((f.appLE V U.1 e).hom) := by
  obtain ⟨U₀, hxU₀, V₀, e₀, hsyn₀⟩ := h
  have hstable := RingHom.syntomic_stableUnderCompositionWithLocalizationAway
  obtain ⟨r, s, hx, e, hsyn⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_appLE_of_appLE_of_isAffine
      hstable.2 RingHom.syntomic_localizationAwayPreserves x ⟨V, hV⟩ V₀
      U₀ U₀ hxU₀ hxU₀ e₀
      ((RingHom.syntomic_iff _).mpr hsyn₀) hxV
  have := hV.isLocalization_basicOpen r
  have eV : X.basicOpen s ≤ f ⁻¹ᵁ V := e.trans (f.preimage_mono (S.basicOpen_le r))
  refine ⟨⟨X.basicOpen s, U₀.2.basicOpen s⟩, hx, eV, ?_⟩
  have h := hstable.1 (S := Γ(S, S.basicOpen r)) r (f.appLE (S.basicOpen r) (X.basicOpen s) e).hom
    hsyn
  rwa [← Scheme.Hom.map_appLE f e (homOfLE (S.basicOpen_le r)).op, CommRingCat.hom_comp]

/-- For a basic open `W = D(g)` of an affine open `U` of `X` over an affine open `V` of `S`, the
`Γ(S, V)`-algebra `Γ(X, W)` is the localization of `Γ(X, U)` away from `g`. -/
private theorem exists_basicOpen_algEquiv {X S : Scheme.{u}} (f : X ⟶ S) {x : X} {V : S.Opens}
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) (hxU : x ∈ U) (g : Γ(X, U))
    (hg : g ∉ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal) :
    ∃ eW : X.basicOpen g ≤ f ⁻¹ᵁ V, x ∈ X.basicOpen g ∧
      letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
      letI : Algebra Γ(S, V) Γ(X, X.basicOpen g) := (f.appLE V (X.basicOpen g) eW).hom.toAlgebra
      Nonempty (Localization.Away g ≃ₐ[Γ(S, V)] Γ(X, X.basicOpen g)) := by
  have hWU : X.basicOpen g ≤ U := Scheme.basicOpen_le X g
  have eW : X.basicOpen g ≤ f ⁻¹ᵁ V := hWU.trans e
  refine ⟨eW, ?_, ?_⟩
  · have hpre : hU.primeIdealOf ⟨x, hxU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := by
      rw [hU.fromSpec_preimage_basicOpen]
      exact hg
    have hx : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ X.basicOpen g := hpre
    simpa [hU.fromSpec_primeIdealOf] using hx
  · let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
    let : Algebra Γ(X, U) Γ(X, X.basicOpen g) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    let : Algebra Γ(S, V) Γ(X, X.basicOpen g) := (f.appLE V (X.basicOpen g) eW).hom.toAlgebra
    have : IsScalarTower Γ(S, V) Γ(X, U) Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (congrArg (fun ψ : Γ(S, V) ⟶ Γ(X, X.basicOpen g) ↦ ψ.hom a)
          (Scheme.Hom.appLE_map (f := f) (U := V) (V := U) e (homOfLE hWU).op)).symm
    exact ⟨(IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g)
      Γ(X, X.basicOpen g)).restrictScalars Γ(S, V)⟩

/-- Let `f` be syntomic at `x`, and `V` an affine open neighbourhood of `f x`. There is an affine
open neighbourhood `U` of `x` over `V` such that `U ⟶ V` is standard syntomic. -/
private theorem exists_affine_standardSyntomic_of_syntomicAt {X S : Scheme.{u}}
    (f : X ⟶ S) (x : X) (V : S.Opens) (hV : IsAffineOpen V) (hxV : f x ∈ V)
    (h : SyntomicAt f x) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (e : U.1 ≤ f ⁻¹ᵁ V),
      @IsStandardSyntomic U.1.toScheme V.toScheme U.2 hV (f.resLE V U.1 e) := by
  obtain ⟨U, hxU, e, hsyn⟩ := exists_affine_restrict_syntomic f x V hV hxV h
  let A := Γ(S, V)
  let B := Γ(X, U.1)
  let : Algebra A B := (f.appLE V U.1 e).hom.toAlgebra
  have : Algebra.Syntomic A B := (RingHom.syntomic_iff _).mp hsyn
  let Q : Ideal B := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have : Q.IsPrime := inferInstance
  obtain ⟨g, hg, hgci⟩ :=
    Algebra.Syntomic.exists_notMem_isRelativeGlobalCompleteIntersection (R := A) Q
  have hgc : Algebra.IsRelativeGlobalCompleteIntersection A (Localization.Away g) := hgci
  obtain ⟨eW, hxW, ⟨eLoc⟩⟩ := exists_basicOpen_algEquiv f U.2 e hxU g hg
  let : Algebra A Γ(X, X.basicOpen g) := (f.appLE V (X.basicOpen g) eW).hom.toAlgebra
  have hgcRing : relativeGCIRingHom ((f.appLE V (X.basicOpen g) eW).hom) :=
    (relativeGCIRingHom_iff _).mpr (hgc.of_algEquiv eLoc)
  have hgcTop : relativeGCIRingHom ((f.resLE V (X.basicOpen g) eW).appTop.hom) :=
    (relativeGCIRingHom_respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f V (X.basicOpen g) eW)).mpr hgcRing
  exact ⟨⟨X.basicOpen g, U.2.basicOpen g⟩, hxW, eW, hgcTop⟩

/-- A standard syntomic restriction of `f` to affine opens has a syntomic ring map. -/
private theorem syntomicAt_of_isStandardSyntomic {X S : Scheme.{u}} (f : X ⟶ S) {x : X}
    (V : S.affineOpens) (U : X.affineOpens) (hxU : x ∈ U.1) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (hstandard : IsStandardSyntomic (f.resLE V.1 U.1 hUV)) : SyntomicAt f x := by
  refine ⟨U, hxU, V, hUV, ?_⟩
  have hsyn : RingHom.Syntomic ((f.resLE V.1 U.1 hUV).appTop.hom) := by
    let : Algebra Γ(V.1.toScheme, ⊤) Γ(U.1.toScheme, ⊤) :=
      ((f.resLE V.1 U.1 hUV).appTop.hom).toAlgebra
    have : Algebra.IsRelativeGlobalCompleteIntersection
        Γ(V.1.toScheme, ⊤) Γ(U.1.toScheme, ⊤) := hstandard
    exact (RingHom.syntomic_iff _).mpr
      (Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection _ _)
  have hsyn' : RingHom.Syntomic ((f.appLE V.1 U.1 hUV).hom) :=
    (RingHom.syntomic_respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f V.1 U.1 hUV)).mp hsyn
  exact (RingHom.syntomic_iff _).mp hsyn'

section Stalk

variable {R T A B : Type u} [CommRing R] [CommRing T] [CommRing A] [CommRing B] [Algebra R T]
  (p : Ideal R) (q : Ideal T) [p.IsPrime] [q.IsPrime] [Algebra R A] [IsLocalization.AtPrime A p]
  [IsLocalRing A] [Algebra T B] [IsLocalization.AtPrime B q] [Algebra A B] [Algebra R B]
  [IsScalarTower R A B] [IsScalarTower R T B]

/-- Let `A` be the localization of `R` at `p` and `B` that of an `R`-algebra `T` at `q`, with `B` an
`A`-algebra. The fibre of `T_q` over `p` is isomorphic to the fibre of `B` over the closed point of
`A`, over an isomorphism of the residue fields. -/
private theorem exists_fiber_ringEquiv :
    ∃ (eK : p.ResidueField ≃+* IsLocalRing.ResidueField A)
      (e : p.Fiber (Localization.AtPrime q) ≃+* IsLocalRing.ResidueField A ⊗[A] B),
      ∀ a, e (algebraMap p.ResidueField (p.Fiber (Localization.AtPrime q)) a) =
        algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] B) (eK a) := by
  let k' := IsLocalRing.ResidueField A
  let eA : Localization.AtPrime p ≃ₐ[R] A :=
    IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) A
  let eK : p.ResidueField ≃ₐ[R] k' := AlgEquiv.ofBijective (IsLocalRing.ResidueField.mapAlgHom eA)
    (IsLocalRing.ResidueField.mapEquiv eA.toRingEquiv).bijective
  let eB : Localization.AtPrime q ≃ₐ[R] B :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B).restrictScalars R
  let eLid : A ⊗[R] B ≃ₐ[A] B := IsLocalization.algebraLid p.primeCompl A B
  let eCancel : k' ⊗[A] (A ⊗[R] B) ≃ₐ[k'] k' ⊗[R] B :=
    Algebra.TensorProduct.cancelBaseChange R A k' k' B
  let eLidTensor : k' ⊗[A] (A ⊗[R] B) ≃ₐ[A] k' ⊗[A] B :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := k')) eLid
  refine ⟨eK.toRingEquiv, (Algebra.TensorProduct.congr eK eB).toRingEquiv.trans
    (eCancel.toRingEquiv.symm.trans eLidTensor.toRingEquiv), fun a ↦ ?_⟩
  have heLidOne : eLid (1 ⊗ₜ[R] (1 : B)) = 1 := by
    rw [← Algebra.TensorProduct.one_def, map_one]
  simp [eCancel, eLidTensor, eLid, heLidOne]

/-- Let `A` be the localization of `R` at `p` and `B` that of an `R`-algebra `T` at `q`, with `B` an
`A`-algebra. The fibre of `T_q` over `p` is a complete intersection if and only if the fibre of `B`
over the closed point of `A` is one. -/
private theorem isCompleteIntersection_fiber_iff :
    IsCompleteIntersection p.ResidueField (p.Fiber (Localization.AtPrime q)) ↔
      IsCompleteIntersection (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] B) := by
  obtain ⟨eK, e, he⟩ := exists_fiber_ringEquiv (A := A) (B := B) p q
  refine ⟨DCAG.SyntomicLocus.IsCompleteIntersection.of_ringEquiv eK e he,
    DCAG.SyntomicLocus.IsCompleteIntersection.of_ringEquiv eK.symm e.symm fun c ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he, eK.apply_symm_apply]

end Stalk

/-- Let `x` be a point of an affine open `U` of `X` over an affine open `V` of `S`, with primes `q`
and `p`. The fibre of `Γ(X, U)_q` over `p` is a complete intersection if and only if the local ring
of the fibre of `f` at `x` is one. -/
private theorem isCompleteIntersection_fiber_primeIdealOf_iff {X S : Scheme.{u}} (f : X ⟶ S) {x : X}
    (V : S.affineOpens) (U : X.affineOpens) (hxU : x ∈ U.1) (hUV : U.1 ≤ f ⁻¹ᵁ V.1) :
    letI : Algebra Γ(S, V.1) Γ(X, U.1) := (f.appLE V.1 U.1 hUV).hom.toAlgebra
    letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    IsCompleteIntersection (V.2.primeIdealOf ⟨f x, hUV hxU⟩).asIdeal.ResidueField
        ((V.2.primeIdealOf ⟨f x, hUV hxU⟩).asIdeal.Fiber
          (Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal)) ↔
      IsCompleteIntersection (IsLocalRing.ResidueField (S.presheaf.stalk (f x)))
        (IsLocalRing.ResidueField (S.presheaf.stalk (f x)) ⊗[S.presheaf.stalk (f x)]
          X.presheaf.stalk x) := by
  let R := Γ(S, V.1)
  let T := Γ(X, U.1)
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let xV : V.1 := ⟨f x, hUV hxU⟩
  let xU : U.1 := ⟨x, hxU⟩
  let : Algebra R T := (f.appLE V.1 U.1 hUV).hom.toAlgebra
  let : Algebra R A := S.presheaf.algebra_section_stalk xV
  have : IsLocalization.AtPrime A (V.2.primeIdealOf xV).asIdeal := V.2.isLocalization_stalk xV
  let : Algebra T B := X.presheaf.algebra_section_stalk xU
  have : IsLocalization.AtPrime B (U.2.primeIdealOf xU).asIdeal := U.2.isLocalization_stalk xU
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R T B := by
    refine IsScalarTower.of_algebraMap_eq fun r ↦ ?_
    change f.stalkMap x (S.presheaf.germ V.1 (f x) (hUV hxU) r) = _
    rw [Scheme.Hom.germ_stalkMap_apply f V.1 x (hUV hxU) r]
    change X.presheaf.germ (f ⁻¹ᵁ V.1) x (hUV hxU) (f.app V.1 r) =
      X.presheaf.germ U.1 x hxU
        ((X.presheaf.map (homOfLE hUV).op).hom (f.app V.1 r))
    exact (X.presheaf.germ_res_apply (homOfLE hUV) x hxU (f.app V.1 r)).symm
  exact isCompleteIntersection_fiber_iff (V.2.primeIdealOf xV).asIdeal (U.2.primeIdealOf xU).asIdeal

/-- For affine opens `U` of `X` over `V` of `S`, the prime of a point `x` of `U` lies over that of
`f x`. -/
private theorem liesOver_primeIdealOf {X S : Scheme.{u}} (f : X ⟶ S) {x : X} (V : S.affineOpens)
    (U : X.affineOpens) (hxU : x ∈ U.1) (hUV : U.1 ≤ f ⁻¹ᵁ V.1) :
    letI : Algebra Γ(S, V.1) Γ(X, U.1) := (f.appLE V.1 U.1 hUV).hom.toAlgebra
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.LiesOver (V.2.primeIdealOf ⟨f x, hUV hxU⟩).asIdeal :=
  letI : Algebra Γ(S, V.1) Γ(X, U.1) := (f.appLE V.1 U.1 hUV).hom.toAlgebra
  ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE V.1 V.2 U.1 U.2 hUV hxU).1).symm⟩

/-- If `f` is standard syntomic near `x`, it is of finite presentation at `x`, its stalk map is
flat, and the local ring of the fibre is a complete intersection. -/
private theorem finitePresentationAt_and_flat_of_isStandardSyntomic {X S : Scheme.{u}} (f : X ⟶ S)
    {x : X} (V : S.affineOpens) (U : X.affineOpens) (hxU : x ∈ U.1) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (hstandard : IsStandardSyntomic (f.resLE V.1 U.1 hUV)) :
    letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    AlgebraicGeometry.FinitePresentationAt f x ∧ (f.stalkMap x).hom.Flat ∧
      IsCompleteIntersection (IsLocalRing.ResidueField (S.presheaf.stalk (f x)))
        (IsLocalRing.ResidueField (S.presheaf.stalk (f x)) ⊗[S.presheaf.stalk (f x)]
          X.presheaf.stalk x) := by
  let R := Γ(S, V.1)
  let T := Γ(X, U.1)
  let φ := (f.appLE V.1 U.1 hUV).hom
  let : Algebra R T := φ.toAlgebra
  have hgc : relativeGCIRingHom φ :=
    (relativeGCIRingHom_respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f V.1 U.1 hUV)).mp ((relativeGCIRingHom_iff _).mpr hstandard)
  have : Algebra.IsRelativeGlobalCompleteIntersection R T := (relativeGCIRingHom_iff φ).mp hgc
  have hsyn : Algebra.Syntomic R T :=
    Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection R T
  let p : Ideal R := (V.2.primeIdealOf ⟨f x, hUV hxU⟩).asIdeal
  let q : Ideal T := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hqp : q.LiesOver p := liesOver_primeIdealOf f V U hxU hUV
  refine ⟨⟨V, U, hxU, hUV, hsyn.finitePresentation⟩, ?_, ?_⟩
  · let _ := Localization.AtPrime.algebraOfLiesOver p q
    have hflat : Module.Flat R (Localization.AtPrime q) := by
      have : Module.Flat R T := hsyn.flat
      have : Module.Flat T (Localization.AtPrime q) :=
        IsLocalization.flat (Localization.AtPrime q) q.primeCompl
      exact Module.Flat.trans R T (Localization.AtPrime q)
    exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f V.1 V.2 U.1 U.2 hUV hxU)).mpr
        ((Localization.AtPrime.flat_localRingHom_iff p q).2 hflat)
  · exact (isCompleteIntersection_fiber_primeIdealOf_iff f V U hxU hUV).mp
      (IsCompleteIntersection.fiber_congr (q.over_def p).symm
        (Algebra.Syntomic.flat_localization_and_isCompleteIntersection_fiber (R := R) (S := T) q).2)

/-- If `f` is of finite presentation at `x`, its stalk map is flat, and the local ring of the fibre
is a complete intersection, then `f` is syntomic at `x`. -/
private theorem syntomicAt_of_flat_of_isCompleteIntersection {X S : Scheme.{u}} (f : X ⟶ S) {x : X}
    (hfp : AlgebraicGeometry.FinitePresentationAt f x) (hflatStalk : (f.stalkMap x).hom.Flat)
    (hciStalk :
      letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
      IsCompleteIntersection (IsLocalRing.ResidueField (S.presheaf.stalk (f x)))
        (IsLocalRing.ResidueField (S.presheaf.stalk (f x)) ⊗[S.presheaf.stalk (f x)]
          X.presheaf.stalk x)) : SyntomicAt f x := by
  obtain ⟨V, U, hxU, hUV, hfp⟩ := hfp
  let R := Γ(S, V.1)
  let T := Γ(X, U.1)
  let : Algebra R T := (f.appLE V.1 U.1 hUV).hom.toAlgebra
  have hfpRing : Algebra.FinitePresentation R T := hfp
  let p : Ideal R := (V.2.primeIdealOf ⟨f x, hUV hxU⟩).asIdeal
  let q : Ideal T := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hqp : q.LiesOver p := liesOver_primeIdealOf f V U hxU hUV
  have hflat : (Localization.localRingHom p q (algebraMap R T) hqp.over).Flat :=
    (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f V.1 V.2 U.1 U.2 hUV hxU)).mp hflatStalk
  have : IsLocalization.Away (1 : T) T :=
    IsLocalization.away_of_isUnit_of_bijective T isUnit_one Function.bijective_id
  have eT : Localization.Away (1 : T) ≃ₐ[T] T :=
    IsLocalization.algEquiv (Submonoid.powers (1 : T)) _ T
  have hloc := (Algebra.exists_notMem_syntomic_tfae p q).out 3 1
  obtain ⟨g, hg, hsyn⟩ := hloc.mp
    ⟨1, Ideal.one_notMem q, Algebra.FinitePresentation.equiv (eT.symm.restrictScalars R), hflat,
      (isCompleteIntersection_fiber_primeIdealOf_iff f V U hxU hUV).mpr hciStalk⟩
  obtain ⟨eW, hxW, ⟨eLoc⟩⟩ := exists_basicOpen_algEquiv f U.2 hUV hxU g hg
  exact ⟨⟨X.basicOpen g, U.2.basicOpen g⟩, hxW, V, eW,
    letI : Algebra R Γ(X, X.basicOpen g) := (f.appLE V.1 (X.basicOpen g) eW).hom.toAlgebra
    have := hsyn
    DCAG.SyntomicLocus.Algebra.Syntomic.of_algEquiv eLoc⟩

/-- **Stacks 01UE.** Let `f : X ⟶ S` be a morphism, `x` a point of `X` with image `s`, and `V` an
affine open neighbourhood of `s`. The following are equivalent:
1. `f` is syntomic at `x`;
2. there is an affine open neighbourhood `U` of `x` over `V` such that `U ⟶ V` is standard syntomic;
3. `f` is of finite presentation at `x`, the map `𝒪_{S,s} → 𝒪_{X,x}` is flat, and the local ring
`κ(s) ⊗ 𝒪_{X,x}` of the fibre is a complete intersection over `κ(s)`. -/
@[stacks 01UE]
theorem syntomicAt_tfae {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (V : S.affineOpens) (_hxV : f x ∈ V.1) :
    List.TFAE [
      SyntomicAt f x,
      ∃ (U : X.affineOpens) (_ : x ∈ U.1) (hUV : U.1 ≤ f ⁻¹ᵁ V.1),
        IsStandardSyntomic (f.resLE V.1 U.1 hUV),
      AlgebraicGeometry.FinitePresentationAt f x ∧
        (f.stalkMap x).hom.Flat ∧
        (let A := S.presheaf.stalk (f x)
         let B := X.presheaf.stalk x
         letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
         IsCompleteIntersection (IsLocalRing.ResidueField A)
           (IsLocalRing.ResidueField A ⊗[A] B))] := by
  tfae_have 2 → 1 := fun ⟨U, hxU, hUV, h⟩ ↦ syntomicAt_of_isStandardSyntomic f V U hxU hUV h
  tfae_have 1 → 2 := exists_affine_standardSyntomic_of_syntomicAt f x V.1 V.2 _hxV
  tfae_have 2 → 3 := fun ⟨U, hxU, hUV, h⟩ ↦
    finitePresentationAt_and_flat_of_isStandardSyntomic f V U hxU hUV h
  tfae_have 3 → 1 := fun ⟨h₁, h₂, h₃⟩ ↦ syntomicAt_of_flat_of_isCompleteIntersection f h₁ h₂ h₃
  tfae_finish

end AlgebraicGeometry
