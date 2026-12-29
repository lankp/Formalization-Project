/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealPushforwardAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import Preliminaries.Tags.StacksAttribute

/-!
# Projecting an ideal through an affine morphism of algebraic spaces

Let `f : Y ⟶ X` be an affine morphism of algebraic spaces over a scheme `S` contained in a big
fppf site `B`, let `F` be an `𝒪_Y`-module on the small étale site of `Y` and let `I ⊆ 𝒪_X` be a
sheaf of ideals on the small étale site of `X`.  Multiplying the direct image `f_*F` by `I`
agrees with pushing forward the product of `F` by the inverse-image ideal `f⁻¹I`:

`I · f_*F = f_*((f⁻¹I) · F)`.

## Main definitions

* `AlgebraicGeometry.Space.chartSectionsRing` is the ring of regular functions on an étale
  chart, and `AlgebraicGeometry.Space.chartSectionsIdeal` the sections of a sheaf of ideals over
  one.
* `AlgebraicGeometry.Space.chartIdealPullbackHom` is the pullback of regular functions
  `𝒪_X(Q) ⟶ 𝒪_Y(Q ×_X Y)` along `f` over an étale chart `Q` of `X`, that is, the structure map
  of Stacks 03G8 for a representable morphism read on sections over one chart.
* `AlgebraicGeometry.Space.pushforwardIdealMultipleSections` is the ideal multiple `I · f_*F`
  of the direct image, on sections over an étale chart of `X`.
* `AlgebraicGeometry.Space.pullbackIdealMultipleSections` is the multiple of `F` by the
  inverse-image ideal, on sections over the base-changed chart of `Y`.

## Main results

* `AlgebraicGeometry.Space.ideal_smul_pushforward_sections_eq` identifies the two submodules
  sectionwise over every étale chart of `X`.  This is the chart-sections form of the identity
  of Stacks 0GF8.
* `AlgebraicGeometry.Space.relativelyRepresentable_hom_of_isAffineHom`: an affine morphism of
  algebraic spaces is representable.

## References

* [Stacks Project, Tag 0GF8](https://stacks.math.columbia.edu/tag/0GF8)
* [Stacks Project, Tag 01YP](https://stacks.math.columbia.edu/tag/01YP)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe m u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : AlgebraicSpaces B S hS}

/-- An affine morphism of algebraic spaces is representable. -/
theorem relativelyRepresentable_hom_of_isAffineHom (f : Y ⟶ X)
    (hf : IsAffineHom B S hS f.hom) : yoneda.relativelyRepresentable f.hom :=
  (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS Y.2 X.2 hf).1

/-- The ring `𝒪_Z(Q)` of regular functions on an étale chart `Q` of an algebraic space `Z`, as
the sections over `Q` of `AlgebraicGeometry.Space.smallEtaleRingSheaf`. -/
abbrev chartSectionsRing (Z : AlgebraicSpaces B S hS) (Q : SmallEtale B S hS Z.1) : Type u :=
  (smallEtaleRingSheaf B S hS Z.1 Z.2).obj.obj (op Q)

/-- Regular functions on an étale chart form a *commutative* ring, extending the ring structure
of `AlgebraicGeometry.Space.chartSectionsRing`. -/
instance chartSectionsRing_commRing (Z : AlgebraicSpaces B S hS) (Q : SmallEtale B S hS Z.1) :
    CommRing (chartSectionsRing B S hS Z Q) :=
  letI r : Ring (chartSectionsRing B S hS Z Q) := inferInstance
  { r with
    mul_comm := by
      change ∀ a b : (structureSheaf B S hS Z.1 Z.2).obj.obj (op Q), a * b = b * a
      exact fun a b => mul_comm a b }

/-- The sections over an étale chart `Q` of a sheaf of ideals `I ⊆ 𝒪_Z`, as an ideal of
`AlgebraicGeometry.Space.chartSectionsRing`. -/
abbrev chartSectionsIdeal (Z : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (smallEtaleRingSheaf B S hS Z.1 Z.2)).Submodule)
    (Q : SmallEtale B S hS Z.1) : Ideal (chartSectionsRing B S hS Z Q) :=
  I.obj (op Q)

end AlgebraicGeometry.Space

end

end
