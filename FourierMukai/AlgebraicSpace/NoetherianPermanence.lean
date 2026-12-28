/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.BaseSpace.Defs
public import FourierMukai.AlgebraicSpace.Defs
import StacksFrontier.AlgebraicGeometry.Spaces.AbsolutelyQuasiSeparatedAffine
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GenericFibreResidueFieldSquare
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
import StacksFrontier.AlgebraicGeometry.Spaces.SurfaceTransfer.DominatingNormalizationReduction

/-!
# Noetherian algebraic spaces under proper morphisms

The base space of a scheme is Noetherian; the Noetherian property under proper morphisms and closed
immersions, and the base change of proper morphisms.

## Main results

* `AlgebraicSpace.isNoetherianSpace_baseSpace`: for an affine, locally Noetherian base scheme `S`,
  the base `S` is a Noetherian algebraic space (Stacks 03EA).
* `BaseChange.isProperHom_snd`: the second projection `Y₁ ×_S Y₂ ⟶ Y₂` is proper when `f₁` is
  (Stacks 04WP).
* `BaseChange.isNoetherianSpace_of_isProperHom`: an algebraic space proper over a Noetherian
  algebraic space is Noetherian.
* `BaseChange.isClosedMap_ptsMap_of_isProperHom`: a proper morphism of algebraic spaces is closed on
  points.
* `BaseChange.isNoetherianSpace_space`: the spectrum of a field is a Noetherian algebraic space.
* `Perfectness.isNoetherianSpace_of_isClosedImmersion`: a closed subspace of a Noetherian algebraic
  space is Noetherian.

## References

* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

section

open CategoryTheory.Limits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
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

end

end FourierMukai.AlgebraicSpace

namespace FourierMukai.BaseChange

section

open CategoryTheory.Limits CategoryTheory.Pretriangulated FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- The second projection `Y₁ ×_S Y₂ ⟶ Y₂` is proper when `f₁` is (Stacks 04WP). -/
theorem isProperHom_snd (hf₁ : IsProperHom f₁) : IsProperHom (pullback.snd f₁ f₂) :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f₁ f₂) hf₁

/-- An algebraic space proper over a Noetherian algebraic space is Noetherian. -/
theorem isNoetherianSpace_of_isProperHom
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) : IsNoetherianSpace Y :=
  AlgebraicGeometry.Space.isNoetherian_of_isProper B.contains_terminal Y.2 X.2 hX f.hom hf

/-- A proper morphism of algebraic spaces is closed on points (it is universally closed;
AxiomMath's `isClosedMap_pointsMap_of_pullback_fst_id`). -/
theorem isClosedMap_ptsMap_of_isProperHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) : IsClosedMap (ptsMap f) :=
  isClosedMap_pointsMap_of_pullback_fst_id B S hS f.hom (hf.2.2 X.1 X.2 (𝟙 X.1))

end

section

open CategoryTheory.Limits FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The spectrum of a field is a Noetherian algebraic space (affine, hence quasi-compact and
quasi-separated, `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`; locally
Noetherian). -/
theorem isNoetherianSpace_space
    {X : AlgebraicSpaces B S hS} (x : Representative X) :
    IsNoetherianSpace x.space :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _
      (isAffine_toScheme_obj_siteObject B S hS x),
    (AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS)
      B.contains_terminal _
      (isAffine_toScheme_obj_siteObject B S hS x),
    hasEtaleLocalProperty_of_representable B S hS _
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) _ (Iso.refl _)
      (inferInstanceAs (IsLocallyNoetherian (Spec (.of x.carrier))))⟩

end

end FourierMukai.BaseChange

namespace FourierMukai.Perfectness

open CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty
    TopologicalSpace FourierMukai.AlgebraicSpace FourierMukai.BaseChange

open scoped ZeroObject

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A closed subspace of a Noetherian algebraic space is Noetherian. -/
theorem isNoetherianSpace_of_isClosedImmersion
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) : IsNoetherianSpace Z :=
  isNoetherianSpace_of_isProperHom i hX (isProper_of_isClosedImmersion B S hS Z.2 X.2 i.hom hi)

end FourierMukai.Perfectness
