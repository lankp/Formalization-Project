/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleTwoIsoAtlasReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism

/-!
# Reducing the faithfulness of Stacks 04M6 to a scheme source

Stacks 04M6 says that two morphisms `a, b : X ⟶ Y` of algebraic spaces over a scheme `S` whose
morphisms of small étale ringed topoi are 2-isomorphic are equal.  This file reduces that
statement to the case in which the *source* is the algebraic space of a scheme.

Two things make the reduction work.  First, the construction of the morphism of small étale
ringed topoi is functorial: `AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso` is the
2-isomorphism between the composite of the two morphisms of ringed topoi and the morphism of the
composite, and whiskering a 2-isomorphism `t : a_{small} ≅ b_{small}` by it gives a
2-isomorphism `(p ≫ a)_{small} ≅ (p ≫ b)_{small}` for any `p : W ⟶ X`.  Second, an étale scheme
atlas of `X` is an epimorphism of fppf sheaves, so two morphisms out of `X` that agree after
composing with it are equal.

## Main results

* `AlgebraicGeometry.Space.smallEtaleRingedToposHom_compTwoIso`: the composition law of
  Stacks 03G8 read as a 2-isomorphism of morphisms of ringed topoi.

## Implementation notes

The composition 2-isomorphism is assembled from the two halves that are already proved: its
underlying isomorphism of direct images is
`AlgebraicGeometry.Space.smallToposMorphismTypeU_comp` (Stacks 03G2 part (3) at the universe of
the structure rings), and its compatibility with the structure maps is
`AlgebraicGeometry.Space.smallEtaleRingedToposHom_comp_fSharp` with the ring operations
forgotten, which is where
`AlgebraicGeometry.Space.underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom`
identifies the forgetful image of the comparison of direct images of sheaves of commutative
rings with the isomorphism of direct images of sheaves of sets it was built from.

The atlas cancellation is `AlgebraicGeometry.Space.hom_ext_of_etale_atlas`, which rests on the
descent of morphisms along an étale scheme atlas: the atlas is an epimorphism of fppf sheaves,
and morphisms of algebraic spaces are morphisms of fppf sheaves.

What the reduction does *not* do is prove the case it reduces to.  A morphism out of the
algebraic space of a scheme is automatically representable — the diagonal of an algebraic space
is representable — so the remaining case is covered by the chart comparison of
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleTwoIsoChartComparison.lean` together with the
compatibility of the chart isomorphism with the two chart projections, which is proved in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleTwoIsoAffineCover.lean`.  Stacks 04M6 itself is
`AlgebraicGeometry.Space.eq_of_smallEtaleRingedToposHom_twoIso` there.

## References

* [Stacks Project, Tag 04M6](https://stacks.math.columbia.edu/tag/04M6)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The composition law as a 2-isomorphism -/

/-- **Stacks 03G8, the composition law as a 2-isomorphism.** The composite of the morphisms of
small étale ringed topoi of `f : X ⟶ Y` and `g : Y ⟶ Z` is 2-isomorphic to the morphism of
small étale ringed topoi of `f ≫ g`. -/
noncomputable def smallEtaleRingedToposHom_compTwoIso {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    RingedToposHom.TwoIso.{u, u + 1, u, u, u + 1, u}
      (RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
        (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))
      (smallEtaleRingedToposHom B S hS (f ≫ g)) where
  e := smallToposMorphismTypeU_comp B S hS f g
  commutes := by
    have h := congrArg (fun m ↦ (smallEtaleRingedTopos B S hS Z).forgetRing.map m)
      (smallEtaleRingedToposHom_comp_fSharp B S hS f g)
    have h2 : (smallEtaleRingedTopos B S hS Z).forgetRing.map
        ((smallEtaleRingedToposHom_compRingIso B S hS f g).hom.app
          (smallEtaleRingedTopos B S hS X).O) =
        (smallToposMorphismTypeU_comp B S hS f g).hom.app (structureSetSheaf B S hS X) :=
      underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom
        (SmallEtale.topology B S hS Z.1) _ (smallToposMorphismTypeU_comp B S hS f g)
    simp only [CategoryTheory.Functor.map_comp, h2] at h
    exact h

end AlgebraicGeometry.Space

end
