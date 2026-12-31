/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ThickeningAffineOverAffineBase/FiniteOrderStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability

/-!
# Closed subschemes as objects of the big fppf site

## Main definitions

* `AlgebraicGeometry.Space.closedSubschemeOverObj`: the closed subscheme of an ideal sheaf on the
  scheme of an object `T` of the site, as an object of the site.
* `AlgebraicGeometry.Space.closedSubschemeOverι`: its inclusion into `T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The closed subscheme of the scheme underlying an object `T` of the site cut out by an ideal
sheaf `J`, as an object of the site over `S`. -/
def closedSubschemeOverObj (T : BigFppfOver B S hS)
    (J : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) : BigFppfOver B S hS :=
  siteObject B S hS (Scheme.size_lt_of_isClosedImmersion J.subschemeι T.left.property)
    (J.subschemeι ≫ B.inclusion.map T.hom)

/-- The inclusion of the closed subscheme cut out by `J` into `T`, as a morphism of the site. -/
def closedSubschemeOverι (T : BigFppfOver B S hS)
    (J : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) :
    closedSubschemeOverObj B S hS T J ⟶ T :=
  Over.homMk (ObjectProperty.homMk J.subschemeι) rfl

/-- The underlying morphism of schemes of `closedSubschemeOverι B S hS T J` is the closed immersion
`J.subschemeι`. -/
lemma toScheme_map_closedSubschemeOverι (T : BigFppfOver B S hS)
    (J : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) :
    (BigFppfOver.toScheme B S hS).map (closedSubschemeOverι B S hS T J) = J.subschemeι :=
  rfl

end AlgebraicGeometry.Space
