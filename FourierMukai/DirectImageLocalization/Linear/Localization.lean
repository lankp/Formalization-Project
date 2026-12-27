/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Linear.HomBaseChange
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of groups of morphisms

Let `f : Y ⟶ Spec R` be a morphism from a Noetherian algebraic space, `M ⊆ R` a multiplicative
subset and `q` the projection to `Y` from the fibre product with `Spec M⁻¹R`.  For
`A ∈ D^-_coh(Y)` and a bounded below object `C` of `D_qc(Y)`, the pullback along `q` exhibits
`Hom(Lq^*A, Lq^*C)` as the localization `M⁻¹Hom(A, C)`.  If `M` consists of the powers of `s`, then
`q` is the inclusion of the open subspace of `Y` over `D(s)`.

## Main results

* `FourierMukai.DirectImageLocalization.exists_isLocalizedModule_pull`: the localization.
* `FourierMukai.DirectImageLocalization.exists_smul_eq_pull_map`: a morphism between the pullbacks
  is the pullback of a morphism, up to an element of `M`.
* `FourierMukai.DirectImageLocalization.exists_smul_eq_zero_of_pull_map_eq_zero`: a morphism with
  zero pullback is annihilated by an element of `M`.
* `FourierMukai.DirectImageLocalization.isOpenImmersion_and_range_of_isLocalizationAway`: the
  localization at the powers of one element is an open subspace.

## References

* [Lan26m] P. Lank, Lemma 2.15.

## Tags

localization, open subspace, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.BaseChange
open TensorProduct

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U U' : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')]
  {Y Y' : AlgebraicSpaces B S hS} {g : U' ⟶ U} {f : Y ⟶ Affine.space U} {f' : Y' ⟶ Affine.space U'}
  {q : Y' ⟶ Y}

/-- An additive map `N → P` from an `R`-module to a `T`-module that is a base change along the
localization `R → T` at `M` is a localization at `M`. -/
private theorem exists_isLocalizedModule {R T N P : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (M : Submonoid R) [IsLocalization M T] [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module T P] {p : N → P} (e : T ⊗[R] N ≃ₗ[T] P) (he : ∀ t n, e (t ⊗ₜ n) = t • p n) :
    letI := Module.compHom P (algebraMap R T)
    ∃ ℓ : N →ₗ[R] P, (∀ n, ℓ n = p n) ∧ IsLocalizedModule M ℓ := by
  let := Module.compHom P (algebraMap R T)
  have : IsScalarTower R T P := ⟨fun r t x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let ℓ : N →ₗ[R] P := (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R T N 1)
  have h (n) : ℓ n = p n := (he 1 n).trans (one_smul T _)
  exact ⟨ℓ, h, (isLocalizedModule_iff_isBaseChange M T ℓ).2 (.of_equiv e fun _ ↦ rfl)⟩

/-- **Lemma 2.15** (`lem:limits-hom`): let `f : Y ⟶ Spec R` be a morphism from a Noetherian
algebraic space, `M ⊆ R` a multiplicative subset and `q : Y' ⟶ Y` the projection from the fibre
product with `Spec M⁻¹R`.  For `A ∈ D^-_coh(Y)` and a bounded below object `C` of `D_qc(Y)`, the map
`φ ↦ Lq^*φ` from `Hom(A, C)` to `Hom(Lq^*A, Lq^*C)` is a localization at `M`.

Source statement: Let $B$ and $D$ be as in \eqref{lem:limits-flat}, $S \subseteq R$ a multiplicative
subset, and $q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(S^{-1}R) \to Y$ the
projection. Then the pullback along $q$ induces an isomorphism
$S^{-1}\operatorname{Hom}_{D(Y)}(B,D) \cong
\operatorname{Hom}(\mathbf{L}q^\ast B, \mathbf{L}q^\ast D)$. [...]

Mathlib's `IsLocalizedModule` says that the induced map from the localized module is bijective.  The
ring `M⁻¹R` is any localization of `R` at `M`.  The other claims of this part are
`exists_smul_eq_pull_map`, `exists_smul_eq_zero_of_pull_map_eq_zero` and
`isOpenImmersion_and_range_of_isLocalizationAway`. -/
@[paper Lan26m "lem:limits-hom"]
theorem exists_isLocalizedModule_pull (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) :
    letI := linear f
    letI := linear f'
    letI := Module.compHom ((pull q).obj A ⟶ (pull q).obj C)
      (representedAffineCommRingCatHom B S hS g).hom
    ∃ ℓ : (A ⟶ C) →ₗ[Γ((toScheme B S hS).obj U, ⊤)] ((pull q).obj A ⟶ (pull q).obj C),
      (∀ φ, ℓ φ = (pull q).map φ) ∧ IsLocalizedModule M ℓ := by
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  let := linear f
  let := linear f'
  obtain ⟨e, he⟩ := exists_linearEquiv_tensor_hom_pull g f f' q hY
    (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ M)) sq hA hC hC'
  exact exists_isLocalizedModule M e he

/-- **Lemma 2.15** (`lem:limits-hom`), (surjectivity): for every morphism `ψ : Lq^*A ⟶ Lq^*C` there
are `u ∈ M` and `φ : A ⟶ C` with `u • ψ = Lq^*φ`.

Source statement: Let $B$ and $D$ be as in \eqref{lem:limits-flat}, $S \subseteq R$ a multiplicative
subset, and $q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(S^{-1}R) \to Y$ the
projection. [...] In particular, for every morphism
$\psi\colon \mathbf{L}q^\ast B \to \mathbf{L}q^\ast D$, there exist $u \in S$ and
$\varphi\colon B \to D$ with $u \cdot \psi = \mathbf{L}q^\ast\varphi$. -/
@[paper Lan26m "lem:limits-hom" "(surjectivity)"]
theorem exists_smul_eq_pull_map (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C)
    (ψ : (pull q).obj A ⟶ (pull q).obj C) :
    letI := linear f'
    ∃ u ∈ M, ∃ φ : A ⟶ C,
      (representedAffineCommRingCatHom B S hS g).hom u • ψ = (pull q).map φ := by
  let := linear f
  let := linear f'
  let := Module.compHom ((pull q).obj A ⟶ (pull q).obj C)
    (representedAffineCommRingCatHom B S hS g).hom
  obtain ⟨ℓ, hℓ, h⟩ := exists_isLocalizedModule_pull hY M hM sq hA hC hC'
  obtain ⟨⟨φ, u⟩, hu⟩ := IsLocalizedModule.surj M ℓ ψ
  exact ⟨u, u.2, φ, hu.trans (hℓ φ)⟩

/-- **Lemma 2.15** (`lem:limits-hom`), (injectivity): if `φ : A ⟶ C` satisfies `Lq^*φ = 0`, then
`s • φ = 0` for some `s ∈ M`.

Source statement: Let $B$ and $D$ be as in \eqref{lem:limits-flat}, $S \subseteq R$ a multiplicative
subset, and $q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(S^{-1}R) \to Y$ the
projection. [...] Moreover, if $\varphi\colon B \to D$ satisfies
$\mathbf{L}q^\ast\varphi = 0$, then $s \cdot \varphi = 0$ for some $s \in S$. -/
@[paper Lan26m "lem:limits-hom" "(injectivity)"]
theorem exists_smul_eq_zero_of_pull_map_eq_zero (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) {φ : A ⟶ C}
    (hφ : (pull q).map φ = 0) :
    letI := linear f
    ∃ s ∈ M, s • φ = 0 := by
  let := linear f
  let := linear f'
  let := Module.compHom ((pull q).obj A ⟶ (pull q).obj C)
    (representedAffineCommRingCatHom B S hS g).hom
  obtain ⟨ℓ, hℓ, h⟩ := exists_isLocalizedModule_pull hY M hM sq hA hC hC'
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff M ℓ).1 ((hℓ φ).trans hφ)
  exact ⟨s, s.2, hs⟩

/-- **Lemma 2.15** (`lem:limits-hom`), (open subspace): if `R'` is the localization of `R` at the
powers of `s`, then the projection `q : Y' ⟶ Y` is an open immersion with image `|f|⁻¹(D(s))`, where
`D(s)` is the complement of `V(s)`.

Source statement: [...] If $S = \{ s^n : n \geq 0 \}$ for some $s \in R$, then $q$ is the inclusion
of the open subspace $Y \times_{\operatorname{Spec}(R)} D(s)$ of $Y$. In this case,
$\mathbf{L}q^\ast$ is the restriction to it. The underlying set of this open subspace is
$|f|^{-1}(D(s))$.

The restriction to an open subspace is by definition the derived pullback along its inclusion. -/
@[paper Lan26m "lem:limits-hom" "(open subspace)"]
theorem isOpenImmersion_and_range_of_isLocalizationAway (s : Γ((toScheme B S hS).obj U, ⊤))
    (h : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization.Away s Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) :
    IsOpenImmersion B S hS q.hom ∧
      Set.range (ptsMap q) = ptsMap f ⁻¹' (Affine.zeroLocusPoints U (Ideal.span {s}))ᶜ := by
  have hg : AlgebraicGeometry.IsOpenImmersion ((toScheme B S hS).map g) := by
    let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
    rw [MorphismProperty.arrow_mk_iso_iff @AlgebraicGeometry.IsOpenImmersion
      (arrowIsoSpecΓOfIsAffine _)]
    exact .of_isLocalization s
  have sq' := AlgebraicSpaces.isPullback_hom B S hS sq
  have hg' : IsOpenImmersion B S hS (representedSpaceMap B S hS g).hom :=
    isOpenImmersion_yoneda_map B S hS g hg
  refine ⟨isOpenImmersion_of_isPullback B S hS sq.flip hg', ?_⟩
  have h₁ := preimage_image_pointsMap_of_isPullback B S hS sq'.flip Set.univ
  rw [Set.image_univ, Set.preimage_univ, Set.image_univ] at h₁
  rw [← Affine.range_ptsMap_schemeSpaceMap_of_isLocalizationAway g s h]
  exact h₁.symm

end FourierMukai.DirectImageLocalization
