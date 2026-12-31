/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SiteObjectOfFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Objects of the big fppf site over an object

## Main definitions

* `AlgebraicGeometry.BigFppfOver.siteObjectOver`: a scheme in the site with a morphism to the scheme
  of an object, as an object of the big fppf site over `S`.
* `AlgebraicGeometry.BigFppfOver.siteMapOver`: its morphism to the object.

## References

* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A scheme in the site with a morphism to the scheme of an object `U`, as an object of the big
fppf site over `S`. -/
def siteObjectOver (U : BigFppfOver B S hS) {Z : Scheme.{u}} (hZ : B.Contains Z)
    (φ : Z ⟶ (toScheme B S hS).obj U) : BigFppfOver B S hS :=
  Over.mk (⟨φ ≫ U.hom.hom⟩ : B.obj hZ ⟶ B.obj hS)

/-- The morphism from `siteObjectOver` to `U`. -/
def siteMapOver (U : BigFppfOver B S hS) {Z : Scheme.{u}} (hZ : B.Contains Z)
    (φ : Z ⟶ (toScheme B S hS).obj U) : siteObjectOver B S hS U hZ φ ⟶ U :=
  Over.homMk (⟨φ⟩ : B.obj hZ ⟶ U.left) (by ext; rfl)

/-- The scheme of `siteObjectOver` is the given scheme. -/
@[simp]
theorem toScheme_obj_siteObjectOver (U : BigFppfOver B S hS) {Z : Scheme.{u}}
    (hZ : B.Contains Z) (φ : Z ⟶ (toScheme B S hS).obj U) :
    (toScheme B S hS).obj (siteObjectOver B S hS U hZ φ) = Z :=
  rfl

/-- The morphism of schemes of `siteMapOver` is the given morphism. -/
@[simp]
theorem toScheme_map_siteMapOver (U : BigFppfOver B S hS) {Z : Scheme.{u}}
    (hZ : B.Contains Z) (φ : Z ⟶ (toScheme B S hS).obj U) :
    (toScheme B S hS).map (siteMapOver B S hS U hZ φ) = φ :=
  rfl

end BigFppfOver

end AlgebraicGeometry
