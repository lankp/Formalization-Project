/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineSpaceSiteObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import SchemeTheory.TopologiesOnSchemes.Size.UniversallyClosedCutoff

/-!
# Affine space over an object of a big fppf site

## Main definitions

* `AlgebraicGeometry.BigFppfOver.affineSpace`: affine `n`-space over an object `T` of the big fppf
  site over `S`, as an object of the site
* `AlgebraicGeometry.BigFppfOver.affineSpaceProj`: its projection to `T`

## Main results

* `AlgebraicGeometry.BigFppfOver.isAffine_affineSpace`: it is affine if `T` is

## References

* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
* [Stacks Project, Tag 04T7](https://stacks.math.columbia.edu/tag/04T7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Affine `n`-space over an object `T` of the big fppf site over `S`, as an object of the site. -/
noncomputable def BigFppfOver.affineSpace (n : ℕ) (T : BigFppfOver B S hS) :
    BigFppfOver B S hS :=
  siteObject B S hS (B.contains_affineSpace T.left.2 n)
    ((𝔸(ULift.{u} (Fin n); (BigFppfOver.toScheme B S hS).obj T) ↘
      (BigFppfOver.toScheme B S hS).obj T) ≫ B.inclusion.map T.hom)

/-- Affine space over an affine object of the site is affine. -/
theorem BigFppfOver.isAffine_affineSpace (n : ℕ) (T : BigFppfOver B S hS)
    (hTaff : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj
      (BigFppfOver.affineSpace B S hS n T)) :=
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := hTaff
  inferInstanceAs (IsAffine 𝔸(ULift.{u} (Fin n); (BigFppfOver.toScheme B S hS).obj T))

/-- The projection to `T` of affine space over an object `T` of the site. -/
noncomputable def BigFppfOver.affineSpaceProj (n : ℕ) (T : BigFppfOver B S hS) :
    BigFppfOver.affineSpace B S hS n T ⟶ T :=
  Over.homMk (ObjectProperty.homMk
      (𝔸(ULift.{u} (Fin n); (BigFppfOver.toScheme B S hS).obj T) ↘
        (BigFppfOver.toScheme B S hS).obj T))
    (by apply ObjectProperty.hom_ext; rfl)

/-- The morphism of schemes underlying `affineSpaceProj` is the structure morphism of affine space.
-/
theorem BigFppfOver.toScheme_map_affineSpaceProj (n : ℕ) (T : BigFppfOver B S hS) :
    (BigFppfOver.toScheme B S hS).map (BigFppfOver.affineSpaceProj B S hS n T) =
      (𝔸(ULift.{u} (Fin n); (BigFppfOver.toScheme B S hS).obj T) ↘
        (BigFppfOver.toScheme B S hS).obj T) :=
  rfl

end AlgebraicGeometry
