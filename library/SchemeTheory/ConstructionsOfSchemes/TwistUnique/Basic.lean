/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistUnique/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart

/-!
# Uniqueness of a compatible isomorphism of glued twist algebras

Two isomorphisms of the glued graded algebras of two twist data on a relative projective spectrum
which both commute with the homogeneous-section maps are equal. Consequently
`DCAG.AlgebraicGeometry.RelativeProjTwists.IsUniqueTwistData` holds as soon as, for every two
twist data, one such isomorphism exists.

## Main results

* `DCAG.AlgebraicGeometry.TwistUnique.image_preimage_eq_self`: an open inside the image of an
  open immersion is the image of its own preimage.

## Implementation notes

The sections of the restriction of a module along an open immersion `f` over `V` are
definitionally the sections over `f ''ᵁ V`, but the two components live in `ModuleCat` over
`𝒪_X(V)` and over `𝒪_Y(f ''ᵁ V)`, which are different rings. So
`app_eq_of_restrictFunctor_map_eq` is stated on a section rather than on the component, and the
equation is moved from `f ''ᵁ (f ⁻¹ᵁ W)` to `W` by `app_eq_congr_open`.

The instance `DCAG.AlgebraicGeometry.RelativeProjTwistGlue.isOpenImmersion_chart` applies to
`(relativeProj A).chart U hU` with the two arguments separate, not to `chart i.1 i.2` for
`i : S.affineOpens`, so the covering is indexed through
`DCAG.AlgebraicGeometry.RelativeProjTwistGlue.iSup_toBase_preimage_eq_top`, whose statement
mentions no chart.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.TwistUnique

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### Locality of morphisms of sheaves of modules on a scheme -/

section Generic

variable {X Y : Scheme.{u}}

/-- An open inside the image of an open immersion is the image of its own preimage. -/
public theorem image_preimage_eq_self (f : X ⟶ Y) [IsOpenImmersion f] {W : Y.Opens}
    (hW : W ≤ f ''ᵁ ⊤) : f ''ᵁ (f ⁻¹ᵁ W) = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.image_top_eq_opensRange]
  exact inf_eq_right.mpr hW

end Generic

end DCAG.AlgebraicGeometry.TwistUnique

end
