/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.NonVacuity
public import FourierMukai.AlgebraicSpace.Smooth
public import FourierMukai.CategoricalPreliminaries.Basic
public import FourierMukai.Openness.Basic
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypePermanence
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.Support.SelfProduct
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiSeparatedDiagonal

/-!
# Identities, representatives and the base space

General facts on identity functors and identity morphisms, on representatives of points and on the
base space of an affine scheme.

## Main results

* `isEquivalenceOn_id`: the identity functor is an equivalence on every full subcategory.
* `Representative.exists_represents`: every point of `|X|` has a representative.
* `isQuasiAffineHom_id`, `isProperHom_id`: an identity morphism is quasi-affine, and proper (from
  AxiomMath's `isProper_of_isIso`); that it is flat is `AlgebraicSpace.isFlatHom_id`.
* `FMLocus_subset_fmLocus`: the locus of equivalence lies in the locus of full faithfulness.
* `isNoetherianSpace_baseSpace`: the base space of an affine, locally Noetherian scheme `S` is a
  Noetherian algebraic space, by AxiomMath's `isQuasiCompactSpace_yoneda_of_isAffine`,
  `hasEtaleLocalProperty_of_representable` and `isAbsolutelyQuasiSeparated_of_isAffineSpace`.

With `S' = Y₁ = Y₂ = T` this base space, `f₁ = f₂ = t = 𝟙` and `K = 0`, all hypotheses of the
statements listed in `FourierMukai/Statements.lean` hold together
(`FourierMukai.Examples.setup_hypotheses_satisfiable`).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BS, 03EA.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

open FourierMukai.CategoricalPreliminaries FourierMukai.Openness FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-! ### Restriction of functors -/

section Categorical

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- **Non-vacuity of `IsEquivalenceOn`**: the identity functor restricts to an equivalence on
every full subcategory (the induced functor is the identity of `P.FullSubcategory`). -/
theorem _root_.FourierMukai.CategoricalPreliminaries.isEquivalenceOn_id
    (P : ObjectProperty C) : IsEquivalenceOn P P (𝟭 C) :=
  isEquivalenceOn_iff_exists.2 ⟨fun _ h ↦ h, (inferInstance : (𝟭 P.FullSubcategory).IsEquivalence)⟩

end Categorical

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Points, quasi-affine morphisms, zero kernels -/

/-- Every point of `|X|` has a representative `Spec k ⟶ X` (`|X|` is a quotient of the
representatives). -/
theorem Representative.exists_represents {X : AlgebraicSpaces B S hS} (p : Pts X) :
    ∃ x : Representative X, x.Represents p :=
  Quot.exists_rep p

/-- **Non-vacuity of `IsQuasiAffineHom`**: an identity morphism is quasi-affine (each base
change to an affine scheme `Z` is `Z` itself, which is affine, hence quasi-affine). -/
theorem isQuasiAffineHom_id (X : AlgebraicSpaces B S hS) : IsQuasiAffineHom (𝟙 X) := by
  intro Z g
  have hZ : IsAffine
      ((BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj Z)) :=
    Z.property
  have : IsIso (𝟙 X : X ⟶ X).hom := by
    rw [ObjectProperty.FullSubcategory.id_hom]
    infer_instance
  exact ⟨_, inferInstance, ⟨(asIso (pullback.fst g (𝟙 X : X ⟶ X).hom)).symm⟩⟩

/-- The identity of an algebraic space is **proper** (AxiomMath's
`AlgebraicGeometry.Space.isProper_of_isIso`). -/
theorem isProperHom_id (X : AlgebraicSpaces B S hS) : IsProperHom (𝟙 X) :=
  Space.isProper_of_isIso B S hS (𝟙 X.1)

/-- `FM(K) ⊆ fm(K)`: a point where `Φ_K` is an equivalence is one where it is fully faithful. -/
theorem _root_.FourierMukai.Openness.FMLocus_subset_fmLocus {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (K : D B S hS (pullback f₁ f₂)) :
    FMLocus f₁ f₂ K ⊆ fmLocus f₁ f₂ K :=
  fun _ hp ↦
    let ⟨x, hx, h⟩ := mem_FMLocus_iff.1 hp
    mem_fmLocus_iff.2 ⟨x, hx, h.fullyFaithfulOn⟩

/-! ### Proper, flat, Noetherian -/

section BaseSpace

variable (B S hS)

/-- For an affine, locally Noetherian base scheme `S`, the base `S` is a **Noetherian algebraic
space** (Stacks 03EA); it is quasi-separated by AxiomMath's
`isAbsolutelyQuasiSeparated_of_isAffineSpace` (Stacks 03BS (3)). -/
theorem isNoetherianSpace_baseSpace [IsAffine S]
    [IsLocallyNoetherian S] : IsNoetherianSpace (baseSpace B S hS) :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (inferInstanceAs (IsAffine S)),
    isAbsolutelyQuasiSeparated_of_isAffineSpace B S hS B.contains_terminal
      ⟨_, inferInstanceAs (IsAffine S), ⟨Iso.refl _⟩⟩,
    hasEtaleLocalProperty_of_representable B S hS _
      (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) _ (Iso.refl _)
      (inferInstanceAs (IsLocallyNoetherian S))⟩

end BaseSpace

end FourierMukai.AlgebraicSpace
