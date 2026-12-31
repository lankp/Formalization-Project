/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/SideCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.SchemeReflect
public import Preliminaries.CohomologyOfSheaves.AffineCrossing

/-!
# Pseudo-coherence of the pushforward along a closed immersion of affine spaces

## Main definitions

* `AlgebraicGeometry.AffineSpace.isoSpecFin`: affine `n`-space over an affine scheme `S` as the
  spectrum of `Γ(S, ⊤)[x₁, …, xₙ]`.

## Main results

* `AlgebraicGeometry.AffineSpace.exists_algHom_specMap`: a closed immersion of affine spaces over an
  affine base is given by a surjection of polynomial algebras.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_of_forall`: an object that is `m`-pseudo-coherent
  for all `m` is pseudo-coherent.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherent_singleFunctor_pushforward_unit_affineSpace`:
  for a closed immersion `p` of affine spaces over an affine base, `p_* 𝒪` is pseudo-coherent.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_fin`: the pushforward of an
  object along one closed immersion into an affine space is `m`-pseudo-coherent if and only if those
  along all are.

## References

* [Stacks Project, Tag 09VC](https://stacks.math.columbia.edu/tag/09VC)
* [Stacks Project, Tag 09VA](https://stacks.math.columbia.edu/tag/09VA)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 065H](https://stacks.math.columbia.edu/tag/065H)
* [Stacks Project, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect MvPolynomial

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace AffineSpace

/-- The isomorphism of polynomial rings given by `Fin n ≃ ULift (Fin n)`. -/
public def mvPolynomialFinUliftIso (n : ℕ) (R : CommRingCat.{u}) :
    CommRingCat.of (MvPolynomial (Fin n) R) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) R) :=
  (MvPolynomial.renameEquiv (σ := Fin n) (τ := ULift.{u} (Fin n)) R
    Equiv.ulift.symm).toRingEquiv.toCommRingCatIso

/-- Affine `n`-space over an affine scheme `S` is the spectrum of `Γ(S, ⊤)[x₁, …, xₙ]`. -/
public def isoSpecFin (n : ℕ) (S : Scheme.{u}) [IsAffine S] :
    AffineSpace (ULift.{u} (Fin n)) S ≅
      Spec (CommRingCat.of (MvPolynomial (Fin n) Γ(S, ⊤))) :=
  isoOfIsAffine (ULift.{u} (Fin n)) S ≪≫
    { hom := Spec.map (mvPolynomialFinUliftIso n Γ(S, ⊤)).hom
      inv := Spec.map (mvPolynomialFinUliftIso n Γ(S, ⊤)).inv
      hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }

/-- The isomorphism `isoSpecFin` is compatible with the structure morphisms to `S`. -/
public theorem isoSpecFin_inv_over (n : ℕ) (S : Scheme.{u}) [IsAffine S] :
    (isoSpecFin n S).inv ≫ (AffineSpace.over (ULift.{u} (Fin n)) S).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := Γ(S, ⊤)))) ≫
        S.isoSpec.inv := by
  have hC : CommRingCat.ofHom (MvPolynomial.C (σ := ULift.{u} (Fin n)) (R := Γ(S, ⊤))) ≫
      (mvPolynomialFinUliftIso n Γ(S, ⊤)).inv =
      CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := Γ(S, ⊤))) := by
    ext r
    simp [mvPolynomialFinUliftIso]
  rw [isoSpecFin, Iso.trans_inv, Category.assoc, over_hom_eq, isoOfIsAffine_inv_over,
    ← Spec.map_comp_assoc, hC]

/-- A closed immersion `𝔸ᵃ_S ⟶ 𝔸ᵇ_S` over an affine scheme `S` is given by a surjection of `Γ(S,
⊤)`-algebras `Γ(S, ⊤)[x₁, …, x_b] → Γ(S, ⊤)[y₁, …, y_a]`. -/
public theorem exists_algHom_specMap {S : Scheme.{u}} [IsAffine S] {a b : ℕ}
    (p : AffineSpace (ULift.{u} (Fin a)) S ⟶ AffineSpace (ULift.{u} (Fin b)) S)
    [IsClosedImmersion p]
    (hp : p ≫ (AffineSpace.over (ULift.{u} (Fin b)) S).hom =
      (AffineSpace.over (ULift.{u} (Fin a)) S).hom) :
    ∃ α : MvPolynomial (Fin b) Γ(S, ⊤) →ₐ[Γ(S, ⊤)] MvPolynomial (Fin a) Γ(S, ⊤),
      Function.Surjective α ∧
        Spec.map (CommRingCat.ofHom α.toRingHom) =
          (isoSpecFin a S).inv ≫ p ≫ (isoSpecFin b S).hom := by
  generalize hq : (isoSpecFin a S).inv ≫ p ≫ (isoSpecFin b S).hom = q at *
  have hci : IsClosedImmersion q := hq ▸ inferInstance
  have hmap := Spec.map_preimage q
  have key : q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin b) (R := Γ(S, ⊤)))) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin a) (R := Γ(S, ⊤)))) := by
    rw [← cancel_mono S.isoSpec.inv, ← hq, Category.assoc, Category.assoc, Category.assoc,
      ← isoSpecFin_inv_over b S, ← isoSpecFin_inv_over a S, Iso.hom_inv_id_assoc, hp]
  have hcomm : CommRingCat.ofHom (MvPolynomial.C (σ := Fin b) (R := Γ(S, ⊤))) ≫
      Spec.preimage q = CommRingCat.ofHom (MvPolynomial.C (σ := Fin a) (R := Γ(S, ⊤))) := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, hmap]
    exact key
  have hsurj : Function.Surjective (CommRingCat.Hom.hom (Spec.preimage q)) := by
    have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage q)
    rw [hmap] at hnat
    have hq : Function.Surjective (CommRingCat.Hom.hom q.appTop) :=
      Scheme.Hom.app_surjective _ ⊤ (isAffineOpen_top _)
    have heq := congrArg (fun f ↦ (CommRingCat.Hom.hom f : _ → _)) hnat
    simp only [CommRingCat.hom_comp, RingHom.coe_comp] at heq
    have hcomp : Function.Surjective
        ((CommRingCat.Hom.hom (Spec.preimage q)) ∘
          (CommRingCat.Hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin b) Γ(S, ⊤)))).hom))) :=
      heq ▸ ((ConcreteCategory.bijective_of_isIso
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin a) Γ(S, ⊤)))).hom)).2.comp hq)
    exact hcomp.of_comp
  exact ⟨{ CommRingCat.Hom.hom (Spec.preimage q) with
      commutes' := fun r ↦ congrArg (fun f ↦ (CommRingCat.Hom.hom f) r) hcomm },
    hsurj, by rw [CommRingCat.ofHom_hom]; exact hmap⟩

end AffineSpace

namespace RingedSpace

/-- An object of the derived category of `𝒪_X`-modules that is `m`-pseudo-coherent for all `m` is
pseudo-coherent. -/
public theorem isPseudoCoherent_of_forall {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{u + 1} (StrictlyPerfect.OXMod.{u, u} X)]
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X))
    (h : ∀ m : ℤ, IsPseudoCoherentFrom E m) : IsPseudoCoherent E := by
  obtain ⟨K, -, ⟨e⟩⟩ := h 0
  exact ⟨K, fun m ↦ isPseudoCoherentComplexFrom_of_iso E m (h m) K e, ⟨e⟩⟩

end RingedSpace

namespace Scheme.Modules

/-- The pushforward of an object along an isomorphism is pseudo-coherent if and only if the object
is. -/
public theorem isPseudoCoherent_pushforward_isIso_iff {Y Z : Scheme.{u}} (k : Y ⟶ Z) [IsIso k]
    (A : DerivedCategory Y.Modules) :
    RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace)
        ((pushforward k).mapDerivedCategory.obj A) ↔
      RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) A :=
  ⟨fun h ↦ RingedSpace.isPseudoCoherent_of_forall.{u} _ fun m ↦
      (isPseudoCoherentFrom_pushforward_isIso_iff k A m).1 (h.isPseudoCoherentFrom m),
    fun h ↦ RingedSpace.isPseudoCoherent_of_forall.{u} _ fun m ↦
      (isPseudoCoherentFrom_pushforward_isIso_iff k A m).2 (h.isPseudoCoherentFrom m)⟩

/-- The pushforward of `𝒪` along `Spec φ`, for `φ : R ⟶ S`, is the sheaf of the `R`-module `S`. -/
public def pushforwardUnitTildeIso {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (pushforward (Spec.map φ)).obj (SheafOfModules.unit (Spec S).ringCatSheaf) ≅
      (tilde.functor R).obj ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)) :=
  (pushforward (Spec.map φ)).mapIso tildeSelf.symm ≪≫
    (pushforwardTildeIso R S φ).app (ModuleCat.of S S)

/-- If `S` is an `m`-pseudo-coherent `R`-module for all `m`, then the pushforward of `𝒪` along `Spec
S ⟶ Spec R` is pseudo-coherent. -/
public theorem isPseudoCoherent_singleFunctor_pushforward_unit_specMap {R S : CommRingCat.{u}}
    (φ : R ⟶ S)
    (h : ∀ m : ℤ, DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S))) m) :
    RingedSpace.IsPseudoCoherent (X := (Spec R).toRingedSpace)
      ((DerivedCategory.singleFunctor (Spec R).Modules 0).obj
        ((pushforward (Spec.map φ)).obj (SheafOfModules.unit (Spec S).ringCatSheaf))) :=
  RingedSpace.isPseudoCoherent_of_forall.{u} _ fun m ↦
    ((RingedSpace.isPseudoCoherentFrom_singleFunctor_tilde_iff _ m).2 (h m)).of_iso
      ((DerivedCategory.singleFunctor (Spec R).Modules 0).mapIso
        (pushforwardUnitTildeIso φ)).symm

/-- If `q` is `p` read through isomorphisms of the sources and of the targets, then `q_* 𝒪`
corresponds to `p_* 𝒪`. -/
public def pushforwardUnitCongrIso {Y Z Y' Z' : Scheme.{u}} (p : Y ⟶ Z) (q : Y' ⟶ Z')
    (u : Y ≅ Y') (v : Z ≅ Z') (h : u.inv ≫ p ≫ v.hom = q) :
    (pushforward v.inv).obj ((pushforward q).obj (SheafOfModules.unit Y'.ringCatSheaf)) ≅
      (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  (pushforwardComp q v.inv).app _ ≪≫
    (pushforwardCongr (show q ≫ v.inv = u.inv ≫ p by
      rw [← h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])).app _ ≪≫
    ((pushforwardComp u.inv p).app _).symm ≪≫
    (pushforward p).mapIso (pushforwardUnitIso u.inv)

/-- For a closed immersion `p : 𝔸ᵃ_S ⟶ 𝔸ᵇ_S` over an affine scheme `S`, the module `p_* 𝒪` is
pseudo-coherent. -/
public theorem isPseudoCoherent_singleFunctor_pushforward_unit_affineSpace {S : Scheme.{u}}
    [IsAffine S] {a b : ℕ}
    (p : AffineSpace (ULift.{u} (Fin a)) S ⟶ AffineSpace (ULift.{u} (Fin b)) S)
    [IsClosedImmersion p]
    (hp : p ≫ (AffineSpace.over (ULift.{u} (Fin b)) S).hom =
      (AffineSpace.over (ULift.{u} (Fin a)) S).hom) :
    RingedSpace.IsPseudoCoherent (X := (AffineSpace (ULift.{u} (Fin b)) S).toRingedSpace)
      ((DerivedCategory.singleFunctor (AffineSpace (ULift.{u} (Fin b)) S).Modules 0).obj
        ((pushforward p).obj
          (SheafOfModules.unit (AffineSpace (ULift.{u} (Fin a)) S).ringCatSheaf))) := by
  obtain ⟨α, hα, hspec⟩ := AffineSpace.exists_algHom_specMap p hp
  have hmod := fun m : ℤ ↦
    PseudoCoherence.isModulePseudoCoherentFrom_mvPolynomial_of_surjective α hα m
  have hside := isPseudoCoherent_singleFunctor_pushforward_unit_specMap
    (CommRingCat.ofHom α.toRingHom) hmod
  have e := (Functor.mapDerivedCategorySingleFunctor
        (pushforward (AffineSpace.isoSpecFin b S).inv) 0).app
      ((pushforward (Spec.map (CommRingCat.ofHom α.toRingHom))).obj
        (SheafOfModules.unit (Spec (CommRingCat.of (MvPolynomial (Fin a) Γ(S, ⊤)))).ringCatSheaf))
      ≪≫ (DerivedCategory.singleFunctor
        (AffineSpace (ULift.{u} (Fin b)) S).Modules 0).mapIso
      (pushforwardUnitCongrIso p (Spec.map (CommRingCat.ofHom α.toRingHom))
        (AffineSpace.isoSpecFin a S) (AffineSpace.isoSpecFin b S) hspec.symm)
  exact ((isPseudoCoherent_pushforward_isIso_iff (AffineSpace.isoSpecFin b S).inv _).mpr
    hside).of_iso e

/-- Let `X ⟶ S` be a morphism of affine schemes locally of finite type, and `E` in `D(𝒪_X)`.  The
derived pushforward of `E` along some closed immersion of `X` into an affine space over `S` is
`m`-pseudo-coherent if and only if those along all such closed immersions are. -/
@[stacks 09VC]
public theorem isPseudoCoherentFrom_some_iff_forall_fin {X S : Scheme.{u}} [IsAffine X]
    [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f] (E : DerivedCategory X.Modules) (m : ℤ) :
    (∃ (n : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin n)) S),
      IsClosedImmersion i ∧
        i ≫ (AffineSpace.over (ULift.{u} (Fin n)) S).hom = f ∧
          IsPseudoCoherentFromAfterPushforward i E m) ↔
      (∀ (n : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin n)) S),
        IsClosedImmersion i →
          i ≫ (AffineSpace.over (ULift.{u} (Fin n)) S).hom = f →
            IsPseudoCoherentFromAfterPushforward i E m) :=
  isPseudoCoherentFrom_some_iff_forall_of_transport_fin f E m fun p _ hp A ↦
    ⟨isPseudoCoherentFrom_pushforward_mapDerivedCategory p
        (isPseudoCoherent_singleFunctor_pushforward_unit_affineSpace p hp) m A,
      isPseudoCoherentFrom_of_pushforward_mapDerivedCategory p
        (isPseudoCoherent_singleFunctor_pushforward_unit_affineSpace p hp) m A⟩

end Scheme.Modules

end AlgebraicGeometry
