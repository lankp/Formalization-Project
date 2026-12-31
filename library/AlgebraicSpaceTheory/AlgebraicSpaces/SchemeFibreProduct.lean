/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpaceYoneda

/-!
# Fibre products of schemes of the big fppf site

For schemes `T₁`, `T₂` of the big fppf site over a third one `P`, the fibre product `T₁ ×_P T₂` is
in the site, and the algebraic space it represents is the fibre product of the represented spaces.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.fibreProduct`: the fibre product `T₁ ×_P T₂`, as an object of the
  site.
* `AlgebraicGeometry.BigFppfOver.fibreProductFst`,
  `AlgebraicGeometry.BigFppfOver.fibreProductSnd`: its projections.

## Main results

* `AlgebraicGeometry.BigFppfOver.isPullback_fibreProduct`: it is a fibre product in the site.
* `AlgebraicGeometry.BigFppfOver.isPullback_schemeSpaceMap_fibreProduct`: it represents the fibre
  product of the represented spaces.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.BigFppfOver

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T₁ T₂ P : BigFppfOver B S hS} (f : T₁ ⟶ P) (g : T₂ ⟶ P)

/-- The fibre product `T₁ ×_P T₂` of schemes of the big fppf site, as an object of the site; its
underlying scheme is Mathlib's fibre product of schemes. -/
def fibreProduct : BigFppfOver B S hS :=
  siteObject B S hS
    (Scheme.size_pullback_lt ((toScheme B S hS).map f) ((toScheme B S hS).map g)
      T₁.left.property T₂.left.property)
    (pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g) ≫ B.inclusion.map T₁.hom)

/-- The scheme underlying `fibreProduct f g` is the fibre product of schemes. -/
theorem toScheme_obj_fibreProduct : (toScheme B S hS).obj (fibreProduct f g) =
    pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g) :=
  rfl

/-- The first projection `T₁ ×_P T₂ ⟶ T₁`. -/
def fibreProductFst : fibreProduct f g ⟶ T₁ :=
  Over.homMk (ObjectProperty.homMk
    (pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g))) rfl

/-- The second projection `T₁ ×_P T₂ ⟶ T₂`. -/
def fibreProductSnd : fibreProduct f g ⟶ T₂ :=
  Over.homMk (ObjectProperty.homMk
    (pullback.snd ((toScheme B S hS).map f) ((toScheme B S hS).map g))) <|
    B.inclusion.map_injective <| by
      have hf : (toScheme B S hS).map f ≫ B.inclusion.map P.hom = B.inclusion.map T₁.hom :=
        congrArg B.inclusion.map (Over.w f)
      have hg : (toScheme B S hS).map g ≫ B.inclusion.map P.hom = B.inclusion.map T₂.hom :=
        congrArg B.inclusion.map (Over.w g)
      change pullback.snd ((toScheme B S hS).map f) ((toScheme B S hS).map g) ≫
          B.inclusion.map T₂.hom =
        pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g) ≫ B.inclusion.map T₁.hom
      rw [← hf, ← hg, pullback.condition_assoc]

/-- The first projection is that of the fibre product of schemes. -/
theorem toScheme_map_fibreProductFst : (toScheme B S hS).map (fibreProductFst f g) =
    pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g) := rfl

/-- The second projection is that of the fibre product of schemes. -/
theorem toScheme_map_fibreProductSnd : (toScheme B S hS).map (fibreProductSnd f g) =
    pullback.snd ((toScheme B S hS).map f) ((toScheme B S hS).map g) := rfl

/-- `T₁ ×_P T₂` is the fibre product in the site. -/
theorem isPullback_fibreProduct :
    IsPullback (fibreProductFst f g) (fibreProductSnd f g) f g :=
  IsPullback.of_map (toScheme B S hS)
    ((toScheme B S hS).map_injective (by
      rw [Functor.map_comp, Functor.map_comp]
      exact pullback.condition))
    (IsPullback.of_hasPullback ((toScheme B S hS).map f) ((toScheme B S hS).map g))

/-- **The algebraic space represented by `T₁ ×_P T₂` is the fibre product of the represented
spaces** (AxiomMath's `AlgebraicGeometry.isPullback_schemeSpaceMap_iff`). -/
theorem isPullback_schemeSpaceMap_fibreProduct :
    IsPullback (schemeSpaceMap (fibreProductFst f g)) (schemeSpaceMap (fibreProductSnd f g))
      (schemeSpaceMap f) (schemeSpaceMap g) :=
  isPullback_schemeSpaceMap_iff.2 (isPullback_fibreProduct f g)

end AlgebraicGeometry.BigFppfOver
