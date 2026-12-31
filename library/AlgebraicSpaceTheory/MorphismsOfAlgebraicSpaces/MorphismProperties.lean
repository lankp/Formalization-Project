/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineArtinian
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineComposition
import Preliminaries.Tags.Attribute

/-!
# Properties of morphisms of algebraic spaces

Quasi-compact, quasi-separated, affine, quasi-affine and flat morphisms of algebraic spaces: base
change, isomorphisms, and what follows from one property for another.

## Main results

* `IntegralTransform.isQuasiCompact_hom_of_isPullback`: quasi-compactness is stable under base
  change in `AlgebraicSpaces B S hS`: in a cartesian square, `snd` is quasi-compact if `a` is
  (AxiomMath's `isQuasiCompact_of_isPullback`, with `AlgebraicSpaces.isPullback_hom`, Stacks 02X2).
* `IntegralTransform.isQuasiSeparated_hom_of_isPullback`: quasi-separatedness is stable under base
  change (Stacks 03HF, AxiomMath's `isQuasiSeparated_of_isPullback`).
* `IntegralTransform.isQuasiCompact_of_isProper`: a proper morphism is quasi-compact (finite type
  includes quasi-compact, Stacks 03XF).
* `IntegralTransform.isQuasiSeparated_of_isProper`: a proper morphism is quasi-separated: its
  diagonal is a closed immersion (separated), hence quasi-compact (Stacks 04CG, AxiomMath's
  `isQuasiCompact_of_isClosedImmersion'`).
* `Perfectness.isAffineHom_representative`: a representative `Spec k ⟶ X` of a point of a
  quasi-separated algebraic space is affine (Stacks 09TF).
* `AlgebraicSpace.isQuasiAffineHom_id`: non-vacuity of `IsQuasiAffineHom`: an identity morphism is
  quasi-affine (each base change to an affine scheme `Z` is `Z` itself, which is affine, hence
  quasi-affine).
* `AlgebraicSpace.isQuasiAffineHom_of_comp_of_diagonal`: Lemma 2.18
  (`lem:quasi-affine_via_diagonal`): given `g : Z ⟶ Y`, `f : Y ⟶ X` and `h : Z ⟶ X` of algebraic
  spaces with `g ≫ f = h`, if `h` and `Δ_f : Y ⟶ Y ×_X Y` are quasi-affine then `g` is quasi-affine.
* `Openness.isFlatHom_of_iso`: an isomorphism of algebraic spaces is flat.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* [Stacks Project](https://stacks.math.columbia.edu)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.IntegralTransform

section

open scoped CategoryTheory.Prod

variable {P X' Y' Z' : AlgebraicSpaces B S hS} {fst : P ⟶ X'} {snd : P ⟶ Y'} {a : X' ⟶ Z'}
    {b : Y' ⟶ Z'}

/-- Quasi-compactness is stable under base change in `AlgebraicSpaces B S hS`: in a cartesian
square, `snd` is quasi-compact if `a` is (AxiomMath's `isQuasiCompact_of_isPullback`, with
`AlgebraicSpaces.isPullback_hom`, Stacks 02X2). -/
theorem isQuasiCompact_hom_of_isPullback (sq : IsPullback fst snd a b)
    (ha : IsQuasiCompact B S hS a.hom) : IsQuasiCompact B S hS snd.hom :=
  isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq) ha

/-- Quasi-separatedness is stable under base change (Stacks 03HF, AxiomMath's
`isQuasiSeparated_of_isPullback`). -/
theorem isQuasiSeparated_hom_of_isPullback (sq : IsPullback fst snd a b)
    (ha : IsQuasiSeparated B S hS a.hom) : IsQuasiSeparated B S hS snd.hom :=
  isQuasiSeparated_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sq) ha

end

section

open DCAG.AlgebraicSpace

open scoped CategoryTheory.Prod

variable {X Y : AlgebraicSpaces B S hS}

/-- A proper morphism is quasi-compact (finite type includes quasi-compact, Stacks 03XF). -/
theorem isQuasiCompact_of_isProper {f : X ⟶ Y} (hf : IsProperHom f) :
    IsQuasiCompact B S hS f.hom :=
  hf.2.1.2

/-- A proper morphism is quasi-separated: its diagonal is a closed immersion (separated), hence
quasi-compact (Stacks 04CG, AxiomMath's `isQuasiCompact_of_isClosedImmersion'`). -/
theorem isQuasiSeparated_of_isProper {f : X ⟶ Y} (hf : IsProperHom f) :
    IsQuasiSeparated B S hS f.hom :=
  isQuasiCompact_of_isClosedImmersion' B S hS hf.1

end

end DCAG.IntegralTransform

namespace DCAG.Perfectness

section

open CategoryTheory.Pretriangulated DCAG.AlgebraicSpace

variable {X : AlgebraicSpaces B S hS}

/-- **A representative `Spec k ⟶ X` of a point of a quasi-separated algebraic space is
affine** (Stacks 09TF, AxiomMath's `isAffineHom_of_isArtinianRing`; GL26 uses it in the proofs of
Lemmas 3.1, 3.3 and 3.6). -/
theorem isAffineHom_representative
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) :
    Space.IsAffineHom B S hS x.hom.hom :=
  isAffineHom_of_isArtinianRing B S hS X.1 X.2 hXqs (CommRingCat.of x.carrier)
    x.contained
    ⟨x.toBase⟩ (yonedaEquiv.symm x.value)

end

end DCAG.Perfectness

namespace DCAG.AlgebraicSpace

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

/-- **Lemma 2.18** (`lem:quasi-affine_via_diagonal`): given `g : Z ⟶ Y`, `f : Y ⟶ X` and
`h : Z ⟶ X` of algebraic spaces with `g ≫ f = h`, if `h` and `Δ_f : Y ⟶ Y ×_X Y` are
quasi-affine then `g` is quasi-affine.

Source statement: Consider a commutative diagram of algebraic spaces \begin{displaymath}
\begin{tikzcd} {Z} & {Y} \\ & {X.} \arrow["g", from=1-1, to=1-2] \arrow["h"', from=1-1, to=2-2]
\arrow["f", from=1-2, to=2-2] \end{tikzcd} \end{displaymath} If both $h$ and $\Delta_f$ are
quasi-affine, then $g$ is quasi-affine. -/
@[paper GL26 "lem:quasi-affine_via_diagonal"]
theorem isQuasiAffineHom_of_comp_of_diagonal {X Y Z : AlgebraicSpaces B S hS}
    (g : Z ⟶ Y) (h : Z ⟶ X) (f : Y ⟶ X) (w : g ≫ f = h)
    (hh : IsQuasiAffineHom h)
    (hΔ : IsQuasiAffineHom (pullback.diagonal f)) :
    IsQuasiAffineHom g := by
  subst w
  -- `p₂ : Z ×_X Y ⟶ Y` is the base change of `h = g ≫ f` along `f`.
  have hp₂ : Space.IsQuasiAffineHom B S hS (pullback.snd (g ≫ f) f).hom :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback (g ≫ f) f)) hh
  -- the graph `(1, g)` is the base change of `Δ_f`.
  have hγ : Space.IsQuasiAffineHom B S hS
      (pullback.lift (𝟙 Z) g (by simp) : Z ⟶ pullback (g ≫ f) f).hom :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (pullback_lift_diagonal_isPullback g f)) hΔ
  have e : g = (pullback.lift (𝟙 Z) g (by simp) : Z ⟶ pullback (g ≫ f) f) ≫
      pullback.snd (g ≫ f) f := by simp
  rw [e]
  exact AlgebraicGeometry.Space.IsQuasiAffineHom.comp Z.2 (pullback (g ≫ f) f).2 Y.2 hγ hp₂

end DCAG.AlgebraicSpace

namespace DCAG.Openness

open CategoryTheory.Functor DCAG.AlgebraicSpace

variable {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y)

/-- An isomorphism of algebraic spaces is flat. -/
theorem isFlatHom_of_iso : IsFlatHom e.hom :=
  have : IsIso e.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map e.hom))
  isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom.hom)

end DCAG.Openness
