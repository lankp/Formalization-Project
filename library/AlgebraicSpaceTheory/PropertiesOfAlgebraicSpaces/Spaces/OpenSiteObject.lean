/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSiteObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Open subschemes of an object of the big fppf site

## Main definitions

* `AlgebraicGeometry.Space.openSiteObject`: an open subscheme of an object `T` of the big fppf site
  over `S`, as an object of the site.
* `AlgebraicGeometry.Space.openSiteObjectHom`: the inclusion of an open subscheme in `T`.

## Main results

* `AlgebraicGeometry.Space.toScheme_obj_openSiteObject`: the scheme of `openSiteObject T V` is `V`.
* `AlgebraicGeometry.Space.map_openSiteObjectHom`: the morphism of schemes of `openSiteObjectHom` is
  the inclusion.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS) (V : ((BigFppfOver.toScheme B S hS).obj T).Opens)

/-- An open subscheme of an object `T` of the big fppf site over `S`, as an object of the site. -/
def openSiteObject : BigFppfOver B S hS :=
  Over.mk (Y := ⟨V.toScheme, lt_of_le_of_lt (Scheme.size_coe_opens_le _ V) T.left.property⟩)
    (ObjectProperty.homMk V.ι ≫ T.hom)

/-- The inclusion of an open subscheme in `T`. -/
def openSiteObjectHom : openSiteObject B S hS T V ⟶ T :=
  Over.homMk (ObjectProperty.homMk V.ι) rfl

/-- The scheme of `openSiteObject T V` is `V`. -/
theorem toScheme_obj_openSiteObject :
    (BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS T V) = V.toScheme := rfl

/-- The morphism of schemes of `openSiteObjectHom` is the inclusion. -/
theorem map_openSiteObjectHom :
    (BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS T V) = V.ι := rfl

end AlgebraicGeometry.Space

end
