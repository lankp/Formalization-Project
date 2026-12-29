/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SpacesEtaleBaseChangeUnitors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# The unit coherences of spaces-étale base change, over all algebraic spaces

Stacks 03G2 attaches to a morphism `f : X ⟶ Y` of algebraic spaces over `S` a base-change
functor on the spaces-étale sites (part (1)) together with a composition isomorphism for it
(part (2)). This file supplies the identity datum and the two unit coherences relating it to the
composition isomorphism, on the sites and on the direct images of sheaves, and assembles them,
with the associativity coherence of
`StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleBaseChangeCoherence`, into a
pseudofunctor on the category of all algebraic spaces over `S`.

On the sites, base change along an identity is identified with the identity functor through
`CategoryTheory.Over.pullbackId`, and the two coherences are the restrictions of
`CategoryTheory.Over.pullbackComp_id_comp` and `CategoryTheory.Over.pullbackComp_comp_id` to the
objects étale over the base.

## Main definitions

* `AlgebraicGeometry.Space.spacesBaseChange_id`: base change along an identity morphism of
  algebraic spaces is the identity functor of the spaces-étale site;

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Base change of spaces-étale charts along `𝟙 X` is the identity functor of the spaces-étale
site of `X`. -/
noncomputable def spacesBaseChange_id (X : AlgebraicSpaces B S hS) :
    (spacesBaseChange B S hS (𝟙 X)).functor ≅ 𝟭 (SpacesEtale B S hS X) := by
  refine NatIso.ofComponents (fun V ↦ (IsEtaleOver B S hS X).isoMk
    (Over.pullbackId.app ((SpacesEtale.inclusion B S hS X).obj V))) ?_
  intro V W k
  apply ObjectProperty.hom_ext
  simp [spacesBaseChange, SpacesEtale.toSpaces, SpacesEtale.inclusion, ObjectProperty.lift]

end AlgebraicGeometry.Space

end
