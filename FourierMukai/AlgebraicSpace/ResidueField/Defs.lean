/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Localization.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange

/-!
# The spectrum of a residue field over an algebraic space

For an object `T` of the big fppf site over `S` and a point `p` of its scheme, the spectrum of the
residue field `κ(p)` is again an object of the site, with its canonical morphism to `Spec 𝒪_{T,p}`.

## Main definitions

* `FourierMukai.AlgebraicSpace.residueFieldObject`: the object `Spec κ(p)` of the site over `S`.
* `FourierMukai.AlgebraicSpace.residueFieldObjectHom`: the canonical morphism
  `Spec κ(p) ⟶ Spec 𝒪_{T,p}`.
* `FourierMukai.AlgebraicSpace.residueFieldHom`: the morphism `Spec κ(p) ⟶ T`, as a morphism of
  algebraic spaces.

## References

* [Lan26g, Example 1.2, Corollary 8.3]
* [GL26b, Lemma 5.6]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The spectrum of the residue field at a point `p` of the scheme of an object `T` of the site, as
an object of the site over `S`.  An abbreviation, so that its scheme is this spectrum. -/
abbrev residueFieldObject (T : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T) :
    BigFppfOver B S hS :=
  Over.mk (⟨((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField p ≫ T.hom.hom⟩ :
    B.obj (B.residueField_spec_contains T.left.property p) ⟶ B.obj hS)

/-- The canonical morphism `g_p : Spec κ(p) ⟶ Spec 𝒪_{T,p}` of the site.  An abbreviation, so that
it is this morphism of schemes. -/
abbrev residueFieldObjectHom (T : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T) :
    residueFieldObject T p ⟶ stalkObject T p :=
  Over.homMk ⟨Spec.map (((BigFppfOver.toScheme B S hS).obj T).residue p)⟩
    (InducedCategory.hom_ext (Category.assoc _ _ _).symm)

/-- The morphism `Spec κ(p) ⟶ T` of a point `p` of a scheme `T`, as a morphism of algebraic
spaces. -/
def residueFieldHom (T : BigFppfOver B S hS) (p : (BigFppfOver.toScheme B S hS).obj T) :
    Space.yonedaSpace B S hS (residueFieldObject T p) ⟶ Space.yonedaSpace B S hS T :=
  representedSpaceMap B S hS
    (Over.homMk ⟨((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField p⟩ rfl)

end FourierMukai.AlgebraicSpace
