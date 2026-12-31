/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/SpecStalkAffineNhdsSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Morphisms of the site as morphisms of schemes

The morphisms between objects of the big fppf site of `S` are the morphisms over `S` of the
underlying schemes.

## Main definitions

* `AlgebraicGeometry.Space.siteHomMk`: the morphism of the site given by a morphism of schemes over
  `S`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism of the big fppf site of `S` given by a morphism over `S` of the underlying
schemes. -/
def siteHomMk {T₁ T₂ : BigFppfOver B S hS}
    (h : (BigFppfOver.toScheme B S hS).obj T₁ ⟶ (BigFppfOver.toScheme B S hS).obj T₂)
    (w : h ≫ B.inclusion.map T₂.hom = B.inclusion.map T₁.hom) : T₁ ⟶ T₂ :=
  Over.homMk (ObjectProperty.homMk h) (by apply ObjectProperty.hom_ext; exact w)

/-- The morphism of schemes that underlies `siteHomMk h w` is `h`. -/
theorem toScheme_map_siteHomMk {T₁ T₂ : BigFppfOver B S hS}
    (h : (BigFppfOver.toScheme B S hS).obj T₁ ⟶ (BigFppfOver.toScheme B S hS).obj T₂)
    (w : h ≫ B.inclusion.map T₂.hom = B.inclusion.map T₁.hom) :
    (BigFppfOver.toScheme B S hS).map (siteHomMk B S hS h w) = h := rfl

end Space

end AlgebraicGeometry

end
