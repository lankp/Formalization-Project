/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricPointOfSpecHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingFieldSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Preliminaries.Tags.StacksAttribute

/-!
# Geometric points of a representable algebraic space from morphisms of schemes

A geometric point of the algebraic space represented by an object `U` of the big fppf site is
nothing but a morphism of schemes `Spec Ω ⟶ U` over `S`, for an algebraically closed field `Ω`
whose spectrum the site contains: the section of `yoneda.obj U` it needs *is* that morphism.
The point of the identity chart it lies over is the image of the closed point of `Spec Ω`.

## Main definitions

* `AlgebraicGeometry.Space.geometricPointOfSpecHom` is the geometric point of `yoneda.obj U`
  attached to a morphism `Spec Ω ⟶ U` of schemes.

## Implementation notes

The structure morphism to the base is a parameter, with the factorisation of `σ` through it as
a hypothesis, rather than the composite `Spec Ω ⟶ U ⟶ S`, so that all three results hold by
`rfl`. Defining it as the composite would leave the image of a geometric point and the geometric
point of the composite differing by `CategoryTheory.Over.w g`, in the type of the section.

## References

* [Stacks Project, Tag 0486](https://stacks.math.columbia.edu/tag/0486)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an object `U` of the big fppf site over `S`, an algebraically closed field `Ω` whose
spectrum the site contains, a morphism `tb : Spec Ω ⟶ S` and a morphism of schemes
`σ : Spec Ω ⟶ U` over `tb`, the geometric point of `yoneda.obj U` whose field is `Ω`, whose
structure morphism to `S` is `tb` and whose section is `σ`. -/
@[stacks 0486 "part (1): a geometric point of a representable algebraic space"]
def geometricPointOfSpecHom (U : BigFppfOver B S hS) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (hΩ : B.Contains (Spec (.of Ω))) (tb : Spec (.of Ω) ⟶ S)
    (σ : Spec (.of Ω) ⟶ (BigFppfOver.toScheme B S hS).obj U)
    (hσ : σ ≫ B.inclusion.map U.hom = tb) :
    GeometricPoint B S hS (yoneda.obj U) :=
  ⟨{ carrier := Ω
     contained := hΩ
     toBase := tb
     value := Over.homMk (ObjectProperty.homMk σ) (ObjectProperty.hom_ext _ hσ) }, inferInstance⟩

end AlgebraicGeometry.Space

end
