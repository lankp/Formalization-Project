/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemePointsAffineHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability

/-!
# Morphisms of the site from morphisms of schemes

## Main definitions

* `AlgebraicGeometry.BigFppfOver.homOfCompEq`: a morphism of schemes over `S` between two objects of
  the site, as a morphism of the site.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of the schemes of two objects of the big fppf category over `S` that commutes with
the morphisms to `S`, as a morphism of the category. -/
def BigFppfOver.homOfCompEq {T W : BigFppfOver B S hS}
    (v : (BigFppfOver.toScheme B S hS).obj T ⟶ (BigFppfOver.toScheme B S hS).obj W)
    (hv : v ≫ B.inclusion.map W.hom = B.inclusion.map T.hom) : T ⟶ W :=
  Over.homMk (ObjectProperty.homMk v) (ObjectProperty.hom_ext _ hv)

/-- The morphism of schemes of `homOfCompEq v hv` is `v`. -/
@[simp]
theorem BigFppfOver.toScheme_map_homOfCompEq {T W : BigFppfOver B S hS}
    (v : (BigFppfOver.toScheme B S hS).obj T ⟶ (BigFppfOver.toScheme B S hS).obj W)
    (hv : v ≫ B.inclusion.map W.hom = B.inclusion.map T.hom) :
    (BigFppfOver.toScheme B S hS).map (BigFppfOver.homOfCompEq B S hS v hv) = v :=
  rfl

end AlgebraicGeometry

end
