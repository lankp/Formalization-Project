/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffinePushforwardQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedPushforwardQuasicoherent
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffinePushforward

/-!
# Quasi-coherence of the direct image along an affine morphism of schemes

Let `g : T' ⟶ T` be a morphism of the big fppf site over `S` whose morphism of schemes is affine.
The direct image of modules along the morphism of algebraic spaces represented by `g` preserves
quasi-coherence.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_representedSpaceMap`

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {T' T : BigFppfOver B S hS} (g : T' ⟶ T)

/-- The morphism of schemes attached to `g` in the big étale site associated with the big fppf site
is the one underlying `g`. -/
theorem schemeHom_associatedBigEtaleSite :
    _root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left =
      (BigFppfOver.toScheme B S hS).map g :=
  rfl

/-- The direct image of a quasi-coherent module along a morphism of represented algebraic spaces is
quasi-coherent if the morphism of schemes is affine. -/
theorem isQuasicoherentOnSite_modulePushforward_representedSpaceMap
    [_root_.AlgebraicGeometry.IsAffineHom (_root_.AlgebraicGeometry.SmallEtale.schemeHom
      (associatedBigEtaleSite B) g.left)]
    (F : Modules.{u, u} B S hS (yoneda.obj T')
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))
    (hF : F.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS (representedSpaceMap B S hS g)).obj F).IsQuasicoherentOnSite := by
  rw [isQuasicoherentOnSite_modulePushforward_representedSpaceMap_iff B S hS g F]
  exact _root_.AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pushforward
    (associatedBigEtaleSite B) g.left _
    ((isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS T' _).1
      (SheafOfModules.IsQuasicoherentOnSite.of_iso
        ((representedSmallEtaleModuleEquivalence B S hS T').counitIso.app F).symm hF))

end AlgebraicGeometry.Space

end
