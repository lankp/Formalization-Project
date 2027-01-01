/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DimensionFunctionSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.HomLocalizationSurjective
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationAwayDualizing
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor

/-!
# The dimension function under a surjection

Let `f : A → B` be a surjection of Noetherian rings and `K` a dualizing complex over `A`.  Then
`RHom_A(B, K)` is a dualizing complex over `B`, and its dimension function is the restriction of
that of `K` to `Spec B`.

For a prime `q` of `B` with preimage `p` there is a natural isomorphism
`B_q ⊗_B Hom_A(B, -) ≅ Hom_{A_p}(B_q, A_p ⊗_A -)`, since `B` is finitely presented over `A`.  On a
complex of injectives it gives `RHom_A(B, K)_q ≅ RHom_{A_p}(B_q, K_p)`.

## Main definitions

* `Dualizing.extendCarrierEquiv`: `ModuleCat.extendScalars` is the base change `B ⊗_A M`.
* `Dualizing.uliftSelfIso`: a universe lift that does not change the universe is the identity on the
  derived category.

## Main results

* `Dualizing.dualizingDimension_derivedHom_of_surjective`: the dimension function of `RHom_A(B, K)`
  is the restriction of that of `K`, for a surjection `A → B` ([Stacks, Tag 0A7Y]).

## Implementation notes

The modules of `ModuleCat.extendScalars` and `ModuleCat.coextendScalars` carry the actions of their
definitions, which instance search does not find on the plain types.  The equivalences of the first
sections are identities that compare the two.

## References

* [Stacks Project, Tag 0A7Y](https://stacks.math.columbia.edu/tag/0A7Y)
* [Stacks Project, Tag 0A7W](https://stacks.math.columbia.edu/tag/0A7W)
* [Stacks Project, Tag 0A7N](https://stacks.math.columbia.edu/tag/0A7N)
* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

section Bridge

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- `B` as an `A`-module by restriction of scalars. -/
abbrev restrictSelf : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)

/-- The identity of `B` as an `A`-linear equivalence with its restriction of scalars. -/
private def restrictSelfEquiv : B ≃ₗ[A] ↑(restrictSelf A B) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change a • x = (algebraMap A B a) * x
    rw [Algebra.smul_def]

/-- The identity of `B` as a `B`-linear equivalence with its restriction of scalars. -/
def restrictSelfEquivTop : B ≃ₗ[B] ↑(restrictSelf A B) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {A B}

/-- Restriction of scalars along `A → B` is a tower over `B`. -/
instance isScalarTower_restrictScalars (Z : ModuleCat.{v} B) :
    IsScalarTower A B ↑((ModuleCat.restrictScalars (algebraMap A B)).obj Z) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end Bridge

section Carriers

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The base-ring module structure on an extension of scalars: `B ⊗_A M` is an `A`-module by
restricting its `B`-action along `A → B`. -/
instance moduleBaseExtendScalars (M : ModuleCat.{max v u} A) :
    Module A ↑((ModuleCat.extendScalars (algebraMap A B)).obj M) :=
  ((ModuleCat.restrictScalars (algebraMap A B)).obj
    ((ModuleCat.extendScalars (algebraMap A B)).obj M)).isModule

/-- The base-ring structure of `Dualizing.moduleBaseExtendScalars` is a tower: `A` acts on
`B ⊗_A M` through `B`. -/
instance isScalarTowerExtendScalars (M : ModuleCat.{max v u} A) :
    IsScalarTower A B ↑((ModuleCat.extendScalars (algebraMap A B)).obj M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- `ModuleCat.extendScalars` along `A → B` is the base change `B ⊗_A M`, as a `B`-module. -/
def extendCarrierEquiv (M : ModuleCat.{max v u} A) :
    TensorProduct A B ↑M ≃ₗ[B] ↑((ModuleCat.extendScalars (algebraMap A B)).obj M) :=
  TensorProduct.AlgebraTensorModule.congr (restrictSelfEquivTop A B) (LinearEquiv.refl A ↑M)

/-- On `B ⊗_A M`, the action of `A` on the left factor is the restriction of the action of `B`. -/
private def extendSmulEquiv (M : ModuleCat.{max v u} A) :
    TensorProduct A ↑(restrictSelf A B) ↑M ≃ₗ[A]
      ↑((ModuleCat.restrictScalars (algebraMap A B)).obj
        ((ModuleCat.extendScalars (algebraMap A B)).obj M)) where
  toFun t := t
  invFun t := t
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a t := by
    induction t using TensorProduct.inductionOn with
    | tmul x m => rfl
    | add x y hx hy =>
      have h1 : a • (x + y) = a • x + a • y := smul_add a x y
      have h2 : a • (x + y : ↑((ModuleCat.restrictScalars (algebraMap A B)).obj
            ((ModuleCat.extendScalars (algebraMap A B)).obj M)))
          = a • x + a • y := smul_add a x y
      exact h1.trans ((congrArg₂ (· + ·) hx hy).trans h2.symm)

/-- `ModuleCat.extendScalars` along `A → B` is the base change `B ⊗_A M`, as an `A`-module. -/
private def extendCarrierEquivBase (M : ModuleCat.{max v u} A) :
    TensorProduct A B ↑M ≃ₗ[A]
      ↑((ModuleCat.restrictScalars (algebraMap A B)).obj
        ((ModuleCat.extendScalars (algebraMap A B)).obj M)) :=
  TensorProduct.congr (restrictSelfEquiv A B) (LinearEquiv.refl A ↑M) ≪≫ₗ extendSmulEquiv M

end Carriers

section Coextend

variable {R P T : Type u} [CommRing R] [CommRing P] [CommRing T]
  [Algebra R P] [Algebra P T] [Algebra R T] [IsScalarTower R P T]

/-- On `Hom_P(T, N)`, for `R → P → T` and `R → P → N`, the action of `r : R` through `T` is the
action on the target. -/
private theorem coextend_smul_eq {N : Type max v u} [AddCommGroup N] [Module P N] [Module R N]
    [IsScalarTower R P N] (h : ↑(restrictSelf P T) →ₗ[P] N) (r : R) :
    (algebraMap R T r) • h = r • h := by
  refine LinearMap.ext fun x ↦ ?_
  have h2 : (algebraMap R T r) • x = (algebraMap R P r) • x := by
    rw [IsScalarTower.algebraMap_apply R P T]
    exact rfl
  refine Eq.trans (congrArg (⇑h) (@mul_comm T _ x (algebraMap R T r))) ?_
  refine Eq.trans (congrArg (⇑h) h2) ?_
  refine (h.map_smul (algebraMap R P r) x).trans ?_
  exact IsScalarTower.algebraMap_smul P r (h x)

/-- `ModuleCat.coextendScalars` along `P → T`, restricted to `R`, is `Hom_P(T, N)` with the action
of `R` on the target. -/
private def coextendRestrictEquiv (N : ModuleCat.{max v u} P) [Module R ↑N] [IsScalarTower R P ↑N] :
    ↑((ModuleCat.restrictScalars (algebraMap R T)).obj
        ((ModuleCat.coextendScalars (algebraMap P T)).obj N)) ≃ₗ[R]
      (↑(restrictSelf P T) →ₗ[P] ↑N) where
  toFun φ := ModuleCat.CoextendScalars.equiv (algebraMap P T) N φ
  invFun ψ := (ModuleCat.CoextendScalars.equiv (algebraMap P T) N).symm ψ
  left_inv φ := (ModuleCat.CoextendScalars.equiv (algebraMap P T) N).symm_apply_apply φ
  right_inv ψ := (ModuleCat.CoextendScalars.equiv (algebraMap P T) N).apply_symm_apply ψ
  map_add' φ₁ φ₂ := map_add (ModuleCat.CoextendScalars.equiv (algebraMap P T) N) φ₁ φ₂
  map_smul' r φ :=
    (map_smul (ModuleCat.CoextendScalars.equiv (algebraMap P T) N) (algebraMap R T r) φ).trans
      (coextend_smul_eq _ r)

end Coextend

section Carriers2

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- `ModuleCat.coextendScalars` along `A → B`, restricted to `A`, is `Hom_A(B, M)`. -/
private def coextendCarrierEquiv (M : ModuleCat.{max v u} A) :
    ↑((ModuleCat.restrictScalars (algebraMap A B)).obj
        ((ModuleCat.coextendScalars (algebraMap A B)).obj M)) ≃ₗ[A] (B →ₗ[A] ↑M) :=
  coextendRestrictEquiv M ≪≫ₗ
    (LinearEquiv.arrowCongr (restrictSelfEquiv A B) (LinearEquiv.refl A ↑M)).symm

end Carriers2

section ZSide

variable {A Ap Bq : Type u} [CommRing A] [CommRing Ap] [CommRing Bq]
  [Algebra A Ap] [Algebra Ap Bq] [Algebra A Bq] [IsScalarTower A Ap Bq]

/-- `Hom_{Ap}(Bq, Ap ⊗_A M)` is the coextension along `Ap → Bq` of the extension of `M` along `A →
Ap`, as an `A`-module. -/
private def coextendExtendEquiv (M : ModuleCat.{max v u} A) :
    (Bq →ₗ[Ap] TensorProduct A Ap ↑M) ≃ₗ[A]
      ↑((ModuleCat.restrictScalars (algebraMap A Bq)).obj
        ((ModuleCat.coextendScalars (algebraMap Ap Bq)).obj
          ((ModuleCat.extendScalars (algebraMap A Ap)).obj M))) :=
  (LinearEquiv.restrictScalars A
      (LinearEquiv.arrowCongr (restrictSelfEquiv Ap Bq) (extendCarrierEquiv M))) ≪≫ₗ
    (coextendRestrictEquiv ((ModuleCat.extendScalars (algebraMap A Ap)).obj M)).symm

end ZSide

section Comparison

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
  (Ap Bq : Type u) [CommRing Ap] [CommRing Bq] [Algebra A Ap] [Algebra B Bq] [Algebra A Bq]
  [Algebra Ap Bq] [IsScalarTower A B Bq] [IsScalarTower A Ap Bq]
  (hf : Function.Surjective (algebraMap A B)) (q : PrimeSpectrum B)
  [IsLocalization (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl Ap]
  [IsLocalization q.asIdeal.primeCompl Bq]

/-- A choice of the isomorphism `Ap ⊗_A Hom_A(B, M) ≅ Hom_{Ap}(Bq, Ap ⊗_A M)` of
`Dualizing.exists_linearEquiv_hom_localization_of_surjective`. -/
private def homLocalizationEquiv (M : ModuleCat.{max v u} A) :
    TensorProduct A Ap (B →ₗ[A] ↑M) ≃ₗ[A] (Bq →ₗ[Ap] TensorProduct A Ap ↑M) :=
  (exists_linearEquiv_hom_localization_of_surjective hf q Ap Bq ↑M).choose

/-- The map `Hom_A(B, M) → Hom_{Ap}(Bq, Ap ⊗_A M)`; it takes `φ` to the `Ap`-linear map with `b ↦ 1
⊗ φ b`. -/
private def homComparison (M : ModuleCat.{max v u} A) :
    (B →ₗ[A] ↑M) →ₗ[A] (Bq →ₗ[Ap] TensorProduct A Ap ↑M) :=
  (homLocalizationEquiv Ap Bq hf q M).toLinearMap ∘ₗ TensorProduct.mk A Ap (B →ₗ[A] ↑M) 1

/-- The value of `homComparison φ` at the image of `b` is `1 ⊗ φ b`. -/
private theorem homComparison_apply (M : ModuleCat.{max v u} A) (φ : B →ₗ[A] ↑M) (b : B) :
    homComparison Ap Bq hf q M φ (algebraMap B Bq b) = (1 : Ap) ⊗ₜ[A] φ b :=
  (exists_linearEquiv_hom_localization_of_surjective hf q Ap Bq ↑M).choose_spec φ b

/-- `Hom_{Ap}(Bq, Ap ⊗_A M)` is the localization of `Hom_A(B, M)` at the preimage of `q`. -/
private theorem isLocalizedModule_homComparison (M : ModuleCat.{max v u} A) :
    IsLocalizedModule (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
      (homComparison Ap Bq hf q M) :=
  IsLocalizedModule.of_linearEquiv _ (TensorProduct.mk A Ap (B →ₗ[A] ↑M) 1)
    (homLocalizationEquiv Ap Bq hf q M)

end Comparison

section BqLinear

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (Bq : Type u) [CommRing Bq] [Algebra B Bq] [Algebra A Bq] [IsScalarTower A B Bq]

/-- The localization map `B → Bq`, read as a map of `A`-modules. -/
private def localizationLinearMap : B →ₗ[A] Bq := (Algebra.linearMap B Bq).restrictScalars A

/-- For a surjection `A → B`, the ring `Bq` is the localization of the `A`-module `B` at the
preimage of `q`. -/
private theorem isLocalizedModule_localizationLinearMap (hf : Function.Surjective (algebraMap A B))
    (q : PrimeSpectrum B) [IsLocalization q.asIdeal.primeCompl Bq] :
    IsLocalizedModule (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
      (localizationLinearMap (A := A) (B := B) Bq) := by
  have hS := isLocalization_algebraMapSubmonoid_primeCompl hf q Bq
  exact IsLocalizedModule.restrictScalars _ (Algebra.linearMap B Bq)

end BqLinear

section Pointwise

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (Ap Bq : Type u) [CommRing Ap] [CommRing Bq] [Algebra A Ap] [Algebra B Bq] [Algebra A Bq]
  [Algebra Ap Bq] [IsScalarTower A B Bq] [IsScalarTower A Ap Bq]

/-- Two elements of `Hom_{Ap}(Bq, Ap ⊗_A M)` that agree on the image of `B` are equal. -/
private theorem coextendExtendEquiv_symm_ext
    (hf : Function.Surjective (algebraMap A B)) (q : PrimeSpectrum B)
    [IsLocalization (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl Ap]
    [IsLocalization q.asIdeal.primeCompl Bq] (M : ModuleCat.{max v u} A)
    {χ₁ χ₂ : ↑((ModuleCat.restrictScalars (algebraMap A Bq)).obj
      ((ModuleCat.coextendScalars (algebraMap Ap Bq)).obj
        ((ModuleCat.extendScalars (algebraMap A Ap)).obj M)))}
    (h : ∀ b : B, (coextendExtendEquiv M).symm χ₁ (algebraMap B Bq b)
      = (coextendExtendEquiv M).symm χ₂ (algebraMap B Bq b)) :
    χ₁ = χ₂ := by
  have hL := isLocalizedModule_localizationLinearMap (A := A) (B := B) Bq hf q
  refine (coextendExtendEquiv M).symm.injective (LinearMap.restrictScalars_injective A ?_)
  exact IsLocalizedModule.ext (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
    (localizationLinearMap (A := A) (B := B) Bq)
    (fun x ↦ IsLocalizedModule.map_units (TensorProduct.mk A Ap ↑M 1) x) (LinearMap.ext h)

/-- The value of `c • χ` at `y` is the value of `χ` at `y * c`. -/
private theorem coextendExtendEquiv_symm_smul (M : ModuleCat.{max v u} A)
    (χ : ↑((ModuleCat.restrictScalars (algebraMap A Bq)).obj
      ((ModuleCat.coextendScalars (algebraMap Ap Bq)).obj
        ((ModuleCat.extendScalars (algebraMap A Ap)).obj M)))) (c y : Bq) :
    (coextendExtendEquiv M).symm (c • χ) y = (coextendExtendEquiv M).symm χ (y * c) := rfl

/-- The value of `b • φ` at `b'` is the value of `φ` at `b' * b`. -/
private theorem coextendCarrierEquiv_smul (M : ModuleCat.{max v u} A)
    (φ : ↑((ModuleCat.coextendScalars (algebraMap A B)).obj M)) (b b' : B) :
    coextendCarrierEquiv M (b • φ) b' = coextendCarrierEquiv M φ (b' * b) := rfl

/-- `ModuleCat.coextendScalars` of a map `ξ` is composition with `ξ`. -/
private theorem coextendCarrierEquiv_map {M M' : ModuleCat.{max v u} A} (ξ : M ⟶ M')
    (φ : ↑((ModuleCat.coextendScalars (algebraMap A B)).obj M)) (b : B) :
    coextendCarrierEquiv M' ((ModuleCat.coextendScalars (algebraMap A B)).map ξ φ) b
      = ξ.hom (coextendCarrierEquiv M φ b) := rfl

/-- `ModuleCat.extendScalars` of a map is its base change. -/
private theorem extendCarrierEquiv_baseChange {M M' : ModuleCat.{max v u} A} (ξ : M ⟶ M')
    (s : TensorProduct A Ap ↑M) :
    (ModuleCat.extendScalars (algebraMap A Ap)).map ξ (extendCarrierEquiv M s)
      = extendCarrierEquiv M' (LinearMap.baseChange Ap ξ.hom s) := by
  induction s using TensorProduct.inductionOn with
  | tmul p m => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The coextension of the extension of a map `ξ` is composition with the base change of `ξ`. -/
private theorem coextendExtendEquiv_symm_coextendMap {M M' : ModuleCat.{max v u} A} (ξ : M ⟶ M')
    (χ : ↑((ModuleCat.restrictScalars (algebraMap A Bq)).obj
      ((ModuleCat.coextendScalars (algebraMap Ap Bq)).obj
        ((ModuleCat.extendScalars (algebraMap A Ap)).obj M)))) (y : Bq) :
    (coextendExtendEquiv M').symm ((ModuleCat.coextendScalars (algebraMap Ap Bq)).map
        ((ModuleCat.extendScalars (algebraMap A Ap)).map ξ) χ) y
      = LinearMap.baseChange Ap ξ.hom ((coextendExtendEquiv M).symm χ y) := by
  have hkey := extendCarrierEquiv_baseChange Ap ξ ((extendCarrierEquiv M).symm
    (ModuleCat.CoextendScalars.equiv (algebraMap Ap Bq)
      ((ModuleCat.extendScalars (algebraMap A Ap)).obj M) χ (restrictSelfEquiv Ap Bq y)))
  rw [LinearEquiv.apply_symm_apply] at hkey
  change (extendCarrierEquiv M').symm ((ModuleCat.extendScalars (algebraMap A Ap)).map ξ
    (ModuleCat.CoextendScalars.equiv (algebraMap Ap Bq) _ χ (restrictSelfEquiv Ap Bq y))) = _
  rw [hkey, LinearEquiv.symm_apply_apply]
  exact rfl

end Pointwise

section UnitBase

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (Bq : Type u) [CommRing Bq] [Algebra B Bq] [Algebra A Bq] [IsScalarTower A B Bq]
  (hf : Function.Surjective (algebraMap A B)) (q : PrimeSpectrum B)
  [IsLocalization q.asIdeal.primeCompl Bq]

/-- The localization map `Hom_A(B, M) → Bq ⊗_B Hom_A(B, M)`, as a map of `A`-modules. -/
private def extendUnitBase (M : ModuleCat.{max v u} A) :
    (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A B)).obj
        ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M) ⟶
      (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A Bq)).obj
        ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq)).obj
          ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)) :=
  (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A B)).map
      ((ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} (algebraMap B Bq)).unit.app
        ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)) ≫
    (ModuleCat.restrictScalarsComp'App (algebraMap A B) (algebraMap B Bq) (algebraMap A Bq)
      (IsScalarTower.algebraMap_eq A B Bq) _).inv

include hf in
/-- `Bq ⊗_B Hom_A(B, M)` is the localization of the `A`-module `Hom_A(B, M)` at the preimage of
`q`. -/
private theorem isLocalizedModule_extendUnitBase (M : ModuleCat.{max v u} A) :
    IsLocalizedModule (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
      (extendUnitBase (B := B) Bq M).hom := by
  have hS := isLocalization_algebraMapSubmonoid_primeCompl hf q Bq
  let uAsc : ↑((ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A B)).obj
        ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)) →ₗ[B]
      ↑((ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A B)).obj
        ((ModuleCat.restrictScalars.{max v u, u, u} (algebraMap B Bq)).obj
          ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq)).obj
            ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)))) :=
    ((ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} (algebraMap B Bq)).unit.app
      ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)).hom
  have heq : (extendCarrierEquivBase (A := B) (B := Bq)
        ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)).toLinearMap ∘ₗ
      TensorProduct.mk B Bq
        ↑((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M) 1
      = uAsc :=
    LinearMap.ext fun _ ↦ rfl
  have h1 : IsLocalizedModule (Algebra.algebraMapSubmonoid B
      (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl) uAsc := by
    have hmk : IsLocalizedModule (Algebra.algebraMapSubmonoid B
        (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl)
        (TensorProduct.mk B Bq
          ↑((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M) 1) :=
      IsLocalization.tensorProduct_isLocalizedModule _ Bq
    rw [← heq]
    exact IsLocalizedModule.of_linearEquiv _ _ _ (hf := hmk)
  exact IsLocalizedModule.of_linearEquiv _ (uAsc.restrictScalars A)
    ((ModuleCat.restrictScalarsComp'App (algebraMap A B) (algebraMap B Bq) (algebraMap A Bq)
      (IsScalarTower.algebraMap_eq A B Bq)
      ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq)).obj
        ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M))).symm.toLinearEquiv)
    (hf := IsLocalizedModule.restrictScalars _ uAsc)

end UnitBase

section Theta

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
  (Ap Bq : Type u) [CommRing Ap] [CommRing Bq] [Algebra A Ap] [Algebra B Bq] [Algebra A Bq]
  [Algebra Ap Bq] [IsScalarTower A B Bq] [IsScalarTower A Ap Bq]
  (hf : Function.Surjective (algebraMap A B)) (q : PrimeSpectrum B)
  [IsLocalization (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl Ap]
  [IsLocalization q.asIdeal.primeCompl Bq]

/-- `homComparison` as a map between the modules of the two functors, `A`-linear. -/
private def coextendComparisonBase (M : ModuleCat.{max v u} A) :
    ↑((ModuleCat.restrictScalars (algebraMap A B)).obj
        ((ModuleCat.coextendScalars (algebraMap A B)).obj M)) →ₗ[A]
      ↑((ModuleCat.restrictScalars (algebraMap A Bq)).obj
        ((ModuleCat.coextendScalars (algebraMap Ap Bq)).obj
          ((ModuleCat.extendScalars (algebraMap A Ap)).obj M))) :=
  (coextendExtendEquiv M).toLinearMap ∘ₗ homComparison Ap Bq hf q M ∘ₗ
    (coextendCarrierEquiv M).toLinearMap

/-- The value of `coextendComparisonBase φ` at the image of `b` is `1 ⊗ φ b`. -/
private theorem coextendComparisonBase_apply (M : ModuleCat.{max v u} A)
    (φ : ↑((ModuleCat.coextendScalars (algebraMap A B)).obj M)) (b : B) :
    (coextendExtendEquiv M).symm (coextendComparisonBase Ap Bq hf q M φ) (algebraMap B Bq b)
      = (1 : Ap) ⊗ₜ[A] coextendCarrierEquiv M φ b := by
  have hz : (coextendExtendEquiv M).symm (coextendComparisonBase Ap Bq hf q M φ)
      = homComparison Ap Bq hf q M (coextendCarrierEquiv M φ) :=
    (coextendExtendEquiv M).symm_apply_apply _
  rw [hz, homComparison_apply]

/-- `coextendComparisonBase` is a localization map at the preimage of `q`. -/
private theorem isLocalizedModule_coextendComparisonBase (M : ModuleCat.{max v u} A) :
    IsLocalizedModule (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
      (coextendComparisonBase Ap Bq hf q M) := by
  have h1 := isLocalizedModule_homComparison Ap Bq hf q M
  have h2 : IsLocalizedModule (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
      (homComparison Ap Bq hf q M ∘ₗ (coextendCarrierEquiv M).toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right _ _ (coextendCarrierEquiv M)
  exact IsLocalizedModule.of_linearEquiv _ _ (coextendExtendEquiv M)

/-- `coextendComparisonBase` as a map of `B`-modules. -/
private def coextendComparisonApp (M : ModuleCat.{max v u} A) :
    (ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M ⟶
      (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap B Bq)).obj
        ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq)).obj
          ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap)).obj M)) :=
  ModuleCat.ofHom
    (X := (ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)
    (Y := (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap B Bq)).obj
      ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq)).obj
        ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap)).obj M)))
    { toFun := fun φ ↦ coextendComparisonBase Ap Bq hf q M φ
      map_add' := fun φ₁ φ₂ ↦ map_add (coextendComparisonBase Ap Bq hf q M) φ₁ φ₂
      map_smul' := fun b φ ↦ by
        refine coextendExtendEquiv_symm_ext Ap Bq hf q M fun b' ↦ ?_
        have e1 := coextendComparisonBase_apply Ap Bq hf q M (b • φ) b'
        have e2 := coextendCarrierEquiv_smul M φ b b'
        have e3 := coextendComparisonBase_apply Ap Bq hf q M φ (b' * b)
        have e4 := coextendExtendEquiv_symm_smul Ap Bq M (coextendComparisonBase Ap Bq hf q M φ)
          (algebraMap B Bq b) (algebraMap B Bq b')
        exact e1.trans ((congrArg (fun t ↦ (1 : Ap) ⊗ₜ[A] t) e2).trans
          (e3.symm.trans ((congrArg
            (fun y ↦ (coextendExtendEquiv M).symm (coextendComparisonBase Ap Bq hf q M φ) y)
            (map_mul (algebraMap B Bq) b' b)).trans e4.symm))) }

/-- The maps `coextendComparisonApp` form a natural transformation. -/
private def coextendComparison :
    ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B) ⟶
      (ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap) ⋙
          ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq)) ⋙
        ModuleCat.restrictScalars.{max v u, u, u} (algebraMap B Bq) where
  app M := coextendComparisonApp Ap Bq hf q M
  naturality M M' ξ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    refine coextendExtendEquiv_symm_ext Ap Bq hf q M' fun b ↦ ?_
    have e1 := coextendComparisonBase_apply Ap Bq hf q M'
      ((ModuleCat.coextendScalars (algebraMap A B)).map ξ φ) b
    have e2 := coextendCarrierEquiv_map ξ φ b
    have e3 := coextendComparisonBase_apply Ap Bq hf q M φ b
    have e4 := coextendExtendEquiv_symm_coextendMap Ap Bq ξ
      (coextendComparisonBase Ap Bq hf q M φ) (algebraMap B Bq b)
    have e5 := LinearMap.baseChange_tmul (ModuleCat.Hom.hom ξ) (1 : Ap)
      (coextendCarrierEquiv M φ b)
    exact e1.trans ((congrArg (fun t ↦ (1 : Ap) ⊗ₜ[A] t) e2).trans
      (e5.symm.trans ((congrArg (fun t ↦ LinearMap.baseChange Ap (ModuleCat.Hom.hom ξ) t)
        e3.symm).trans e4.symm)))

/-- The natural transformation `Bq ⊗_B Hom_A(B, -) ⟶ Hom_{Ap}(Bq, Ap ⊗_A -)` adjoint to
`coextendComparison`. -/
private def extendCoextendComparison :
    ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B) ⋙
        ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq) ⟶
      ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap) ⋙
        ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq) :=
  Functor.whiskerRight (coextendComparison Ap Bq hf q)
      (ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq)) ≫
    Functor.whiskerLeft (ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap) ⋙
        ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq))
      (ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} (algebraMap B Bq)).counit

/-- The component of `extendCoextendComparison` is the extension of `coextendComparisonApp`
followed by the counit. -/
private theorem extendCoextendComparison_app_eq (M : ModuleCat.{max v u} A) :
    (extendCoextendComparison Ap Bq hf q).app M
      = (ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq)).map
          (coextendComparisonApp Ap Bq hf q M) ≫
        (ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} (algebraMap B Bq)).counit.app
          ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq)).obj
            ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap)).obj M)) :=
  rfl

/-- The unit of the adjunction followed by `extendCoextendComparison` is `coextendComparisonApp`.
-/
private theorem unit_comp_extendCoextendComparison (M : ModuleCat.{max v u} A) :
    (ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} (algebraMap B Bq)).unit.app
        ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M) ≫
      (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap B Bq)).map
        ((extendCoextendComparison Ap Bq hf q).app M)
      = coextendComparisonApp Ap Bq hf q M := by
  have h1 := ((ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} (algebraMap B Bq)).homEquiv
    ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B)).obj M)
    ((ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq)).obj
      ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap)).obj M))).apply_symm_apply
        (coextendComparisonApp Ap Bq hf q M)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at h1
  rw [extendCoextendComparison_app_eq]
  exact h1

/-- The localization map followed by `extendCoextendComparison` is `coextendComparisonBase`. -/
private theorem extendUnitBase_comp (M : ModuleCat.{max v u} A) :
    (extendUnitBase (B := B) Bq M ≫
        (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A Bq)).map
          ((extendCoextendComparison Ap Bq hf q).app M)).hom =
      coextendComparisonBase Ap Bq hf q M := by
  refine LinearMap.ext fun φ ↦ ?_
  have h2 := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (unit_comp_extendCoextendComparison Ap Bq hf q M)) φ
  exact h2

/-- Every component of `extendCoextendComparison` is an isomorphism, a map between two
localizations of `Hom_A(B, M)`. -/
private theorem isIso_extendCoextendComparison_app (M : ModuleCat.{max v u} A) :
    IsIso ((extendCoextendComparison Ap Bq hf q).app M) := by
  have h1 : IsLocalizedModule (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
      ((extendUnitBase (B := B) Bq M ≫
        (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A Bq)).map
        ((extendCoextendComparison Ap Bq hf q).app M)).hom) := by
    rw [extendUnitBase_comp]
    exact isLocalizedModule_coextendComparisonBase Ap Bq hf q M
  have h2 : IsIso ((ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A Bq)).map
      ((extendCoextendComparison Ap Bq hf q).app M)) :=
    ModuleCat.isIso_of_isLocalizedModule_comp
      (isLocalizedModule_extendUnitBase (B := B) Bq hf q M) h1
  exact isIso_of_reflects_iso _ (ModuleCat.restrictScalars.{max v u, u, u} (algebraMap A Bq))

/-- **Coextension of scalars along a surjection commutes with localization.**  For a surjection `A
→ B` with `A` Noetherian, a prime `q` of `B` with preimage `p`, and localizations `Ap`, `Bq`, there
is a natural isomorphism `Bq ⊗_B Hom_A(B, -) ≅ Hom_{Ap}(Bq, Ap ⊗_A -)`. -/
private def coextendExtendScalarsIso :
    ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B) ⋙
        ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq) ≅
      ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap) ⋙
        ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq) := by
  have h : ∀ M, IsIso ((extendCoextendComparison Ap Bq hf q).app M) :=
    fun M ↦ isIso_extendCoextendComparison_app Ap Bq hf q M
  have : IsIso (extendCoextendComparison Ap Bq hf q) := NatIso.isIso_of_isIso_app _
  exact asIso (extendCoextendComparison Ap Bq hf q)

end Theta

section Model

open CategoryTheory.Limits

/-- A universe lift of modules that does not change the universe is the identity on the derived
category. -/
noncomputable def uliftSelfIso (R : Type u) [CommRing R] :
    (ModuleCat.uliftFunctor.{u, max v u} R).mapDerivedCategory ≅
      𝟭 (DerivedCategory (ModuleCat.{max v u} R)) := by
  let U := ModuleCat.uliftFunctor.{u, max v u} R
  let Uc := U.mapHomologicalComplex (ComplexShape.up ℤ)
  let ηc : Uc ≅ 𝟭 (CochainComplex (ModuleCat.{max v u} R) ℤ) :=
    NatIso.ofComponents (fun K ↦
      HomologicalComplex.Hom.isoOfComponents
        (fun _ ↦ ULift.moduleEquiv.toModuleIso)
        (by intro i j hij; rfl)) (by
      intro K L f
      ext i x
      rfl)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ U.mapDerivedCategory) (DerivedCategory.Q ⋙ 𝟭 _)
    U.mapDerivedCategory (𝟭 _)
    (U.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight ηc DerivedCategory.Q ≪≫ Functor.leftUnitor _)

section Localized

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (S : Submonoid A)
  [IsLocalization S B]

include S in
/-- For a localization `A → B`, derived extension of scalars is extension of scalars in each
degree. -/
private theorem comparison_isIso_of_isLocalization
    (J : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, max v u}
      (algebraMap A B)).comparison.app J) := by
  have hflat : (algebraMap A B).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S)
  let F := CochainComplex.DerivedTensor.extensionScalars.{u, u, max v u} (algebraMap A B)
  have : F.PreservesHomology :=
    CochainComplex.DerivedTensor.extensionScalars_preservesHomology.{u, u, max v u}
      (algebraMap A B) hflat
  have : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, max v u}
    (algebraMap A B)
  have : IsIso D.comparison := by
    apply Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison
      (W := HomologicalComplex.quasiIso (ModuleCat.{max v u} A) (ComplexShape.up ℤ))
    intro X Y g hg
    have : QuasiIso g := hg
    change IsIso (DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g))
    infer_instance
  infer_instance

include S in
/-- For a localization `A → B`, derived extension of scalars of a complex `J` is the extension of
scalars of `J` in each degree. -/
private noncomputable def derivedExtensionScalarsModelIso
    (J : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    (DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj
        ((DerivedCategory.Q (C := ModuleCat.{max v u} A)).obj J) ≅
      (DerivedCategory.Q (C := ModuleCat.{max v u} B)).obj
        (((ModuleCat.extendScalars.{u, u, max v u} (algebraMap A B)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj J) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, max v u}
    (algebraMap A B)
  have : IsIso (D.comparison.app J) := comparison_isIso_of_isLocalization S J
  let e := asIso (D.comparison.app J)
  exact D.functor.mapIso
      ((uliftSelfIso.{u, v} A).app ((DerivedCategory.Q (C := ModuleCat.{max v u} A)).obj J)) ≪≫ e

include S in
/-- The localization of an injective module over a Noetherian ring is injective. -/
theorem injective_extendScalars [IsNoetherianRing A] (M : ModuleCat.{max v u} A)
    [Injective M] :
    Injective ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap A B)).obj M) := by
  have hMinj : Module.Injective A ↑M :=
    (Module.injective_iff_injective_object A ↑M).mpr inferInstance
  have hloc : IsLocalizedModule S (TensorProduct.mk A B ↑M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule S B
  have hT : Module.Injective B (TensorProduct A B ↑M) :=
    Module.injective_of_isLocalizedModule S (TensorProduct.mk A B ↑M 1)
  have hobj : Injective (ModuleCat.of B (TensorProduct A B ↑M)) :=
    (Module.injective_iff_injective_object B (TensorProduct A B ↑M)).mp hT
  exact Injective.of_iso (extendCarrierEquiv M).toModuleIso hobj

end Localized

end Model

section Localized

open CategoryTheory.Limits

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
  (Ap Bq : Type u) [CommRing Ap] [CommRing Bq] [Algebra A Ap] [Algebra B Bq] [Algebra A Bq]
  [Algebra Ap Bq] [IsScalarTower A B Bq] [IsScalarTower A Ap Bq]
  (hf : Function.Surjective (algebraMap A B)) (q : PrimeSpectrum B)
  [IsLocalization (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl Ap]
  [IsLocalization q.asIdeal.primeCompl Bq]

/-- The isomorphism `Bq ⊗_B Hom_A(B, I) ≅ Hom_{Ap}(Bq, Ap ⊗_A I)` for a complex `I`. -/
private def coextendExtendComplexIso (I : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((coextendComplex.{u, u, v} (algebraMap A B)).obj I) ≅
      (coextendComplex.{u, u, v} (algebraMap Ap Bq)).obj
        (((ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) :=
  (Functor.mapHomologicalComplexCompIso
      (Iso.refl (ModuleCat.coextendScalars.{u, u, max v u} (algebraMap A B) ⋙
        ModuleCat.extendScalars.{u, u, max v u} (algebraMap B Bq)))
      (ComplexShape.up ℤ)).app I ≪≫
    (NatIso.mapHomologicalComplex (coextendExtendScalarsIso.{u, v} Ap Bq hf q)
      (ComplexShape.up ℤ)).app I ≪≫
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap) ⋙
        ModuleCat.coextendScalars.{u, u, max v u} (algebraMap Ap Bq)))
      (ComplexShape.up ℤ)).app I).symm

include hf q in
/-- **Derived Hom along a surjection commutes with localization**: `RHom_A(B, K)_q` is
`RHom_{Ap}(Bq, K_p)`. -/
private theorem nonempty_derivedExtensionScalars_derivedHom_iso
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K) :
    Nonempty ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap B Bq)).obj
        ((derivedHom.{u, v} (algebraMap A B)).obj K) ≅
      (derivedHom.{u, v} (algebraMap Ap Bq)).obj
        ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A Ap)).obj K)) := by
  let S := (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
  obtain ⟨a, b, I, hGE, -, hInj, ⟨e⟩⟩ := hK.finiteInjectiveDimension
  have : I.IsStrictlyGE a := hGE
  have : ∀ n, Injective (I.X n) := hInj
  let F := ModuleCat.extendScalars.{u, u, max v u} (algebraMap A Ap)
  let J : CochainComplex _ ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have : J.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff J a).2 fun i hi ↦
    F.map_isZero ((CochainComplex.isStrictlyGE_iff I a).1 hGE i hi)
  have : ∀ n, Injective (J.X n) := fun n ↦ injective_extendScalars (B := Ap) S (I.X n)
  exact ⟨(DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap B Bq)).mapIso
      ((derivedHom.{u, v} (algebraMap A B)).mapIso e ≪≫
        derivedHomObjIsoCoextend.{u, v} (algebraMap A B) I
          (CochainComplex.isKInjective_of_injective I a)) ≪≫
    derivedExtensionScalarsModelIso (B := Bq) q.asIdeal.primeCompl
      ((coextendComplex.{u, u, v} (algebraMap A B)).obj I) ≪≫
    DerivedCategory.Q.mapIso (coextendExtendComplexIso Ap Bq hf q I) ≪≫
    (derivedHomObjIsoCoextend.{u, v} (algebraMap Ap Bq) J
      (CochainComplex.isKInjective_of_injective J a)).symm ≪≫
    (derivedHom.{u, v} (algebraMap Ap Bq)).mapIso
      ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A Ap)).mapIso e ≪≫
        derivedExtensionScalarsModelIso (B := Ap) S I).symm⟩

end Localized

section Main

/-- If `RHom_A(B, K)_q` is `RHom_{A_p}(B_q, K_p)`, the dimension functions of `RHom_A(B, K)` at `q`
and of `K` at the preimage `p` agree. -/
private theorem dualizingDimension_derivedHom_of_localizationComparison
    {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (q : PrimeSpectrum B)
    (g : Localization.AtPrime (PrimeSpectrum.comap f q).asIdeal →+*
      Localization.AtPrime q.asIdeal)
    (hg : Function.Surjective g)
    (hcomparison : Nonempty
      (((DCAG.PseudoCoherence.derivedExtensionScalars
            (algebraMap B (Localization.AtPrime q.asIdeal))).obj
          ((derivedHom.{u, v} f).obj K)) ≅
        (derivedHom.{u, v} g).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars
            (algebraMap A
              (Localization.AtPrime (PrimeSpectrum.comap f q).asIdeal))).obj K))) :
    dualizingDimension.{u, v} ((derivedHom.{u, v} f).obj K) q =
      dualizingDimension.{u, v} K (PrimeSpectrum.comap f q) := by
  have : IsLocalHom g := IsLocalHom.of_surjective g hg
  let p := PrimeSpectrum.comap f q
  let D := (derivedHom.{u, v} f).obj K
  let F := derivedHom.{u, v} g
  let Kp := (DCAG.PseudoCoherence.derivedExtensionScalars
    (algebraMap A (Localization.AtPrime p.asIdeal))).obj K
  let m := dualizingDimension.{u, v} K p
  have hD : IsDualizingComplex D :=
    isDualizingComplex_derivedHom_of_finite.{u, v} f (RingHom.Finite.of_surjective f hf) K hK
  have hKp : IsNormalizedDualizingComplex.{u, v} (Kp⟦-m⟧) :=
    dualizingDimension_spec.{u, v} K hK p
  have hFKp : IsNormalizedDualizingComplex.{u, v} (F.obj (Kp⟦-m⟧)) :=
    isNormalizedDualizingComplex_derivedHom.{u, v} g
      (RingHom.Finite.of_surjective g hg) (Kp⟦-m⟧) hKp
  have : F.CommShift ℤ := by
    dsimp only [F, derivedHom]
    infer_instance
  obtain ⟨e⟩ := hcomparison
  have hn : IsNormalizedDualizingComplex.{u, v}
      (((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap B (Localization.AtPrime q.asIdeal))).obj D)⟦-m⟧) :=
    (isNormalizedDualizingComplex_congr.{u, v}
      ((shiftFunctor _ (-m)).mapIso e ≪≫ ((F.commShiftIso (-m)).app Kp).symm)).mpr hFKp
  exact ((dualizingDimension_eq_iff.{u, v} D hD q m).mp hn).symm

/-- **Stacks Project, Tag 0A7Y.** For a surjection `f : A → B` of Noetherian rings and a dualizing
complex `K` over `A`, the dimension function of the dualizing complex `RHom_A(B, K)` over `B` is the
restriction of the dimension function of `K` along `Spec B → Spec A`. -/
@[stacks 0A7Y]
theorem dualizingDimension_derivedHom_of_surjective
    {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (q : PrimeSpectrum B) :
    dualizingDimension.{u, v} ((derivedHom.{u, v} f).obj K) q
      = dualizingDimension.{u, v} K (PrimeSpectrum.comap f q) := by
  let _ : Algebra A B := f.toAlgebra
  let S := (PrimeSpectrum.comap f q).asIdeal.primeCompl
  let Ap := Localization.AtPrime (PrimeSpectrum.comap f q).asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  have : IsLocalization (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl Ap :=
    Localization.isLocalization
  have : IsLocalization (S.map f) Bq := by
    rw [show S.map f = q.asIdeal.primeCompl from
      Ideal.map_primeCompl_comap_of_surjective f hf q.asIdeal]
    infer_instance
  let g : Ap →+* Bq := IsLocalization.map Bq f (M := S) (T := S.map f) (Submonoid.le_comap_map _)
  have hg : Function.Surjective g := IsLocalization.map_surjective_of_surjective _ _ _ hf
  let _ : Algebra Ap Bq := g.toAlgebra
  have : IsScalarTower A Ap Bq := IsScalarTower.of_algebraMap_eq fun x ↦
    (RingHom.congr_fun (IsLocalization.map_comp (M := S) (S := Ap) (Q := Bq) (T := S.map f)
      (Submonoid.le_comap_map _)) x).symm
  exact dualizingDimension_derivedHom_of_localizationComparison.{u, v} f hf K hK q g hg
    (nonempty_derivedExtensionScalars_derivedHom_iso.{u, v} Ap Bq hf q K hK)

end Main

end Dualizing
