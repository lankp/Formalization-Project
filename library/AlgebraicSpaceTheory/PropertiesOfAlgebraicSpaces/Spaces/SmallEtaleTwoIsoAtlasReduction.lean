/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleTwoIsoAtlasReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism

/-!
# The composition of morphisms of small étale ringed topoi

For morphisms $f : X → Y$ and $g : Y → Z$ of algebraic spaces over $S$, the composite of the
morphisms of small étale ringed topoi of $f$ and of $g$ is $2$-isomorphic to that of $g ∘ f$.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedToposHomCompTwoIso`: the $2$-isomorphism.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 04M6](https://stacks.math.columbia.edu/tag/04M6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The composite of the morphisms of small étale ringed topoi of $f$ and of $g$ is $2$-isomorphic
to the morphism of small étale ringed topoi of $g ∘ f$. -/
noncomputable def smallEtaleRingedToposHomCompTwoIso {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    RingedToposHom.TwoIso.{u, u + 1, u, u, u + 1, u}
      (RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
        (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))
      (smallEtaleRingedToposHom B S hS (f ≫ g)) where
  e := smallToposMorphismTypeUComp B S hS f g
  commutes := by
    have h := congrArg (fun m ↦ (smallEtaleRingedTopos B S hS Z).forgetRing.map m)
      (smallEtaleRingedToposHom_comp_fSharp B S hS f g)
    have h2 : (smallEtaleRingedTopos B S hS Z).forgetRing.map
        ((smallEtaleRingedToposHomCompRingIso B S hS f g).hom.app
          (smallEtaleRingedTopos B S hS X).O) =
        (smallToposMorphismTypeUComp B S hS f g).hom.app (structureSetSheaf B S hS X) :=
      underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom
        (SmallEtale.topology B S hS Z.1) _ (smallToposMorphismTypeUComp B S hS f g)
    simp only [CategoryTheory.Functor.map_comp, h2] at h
    exact h

end AlgebraicGeometry.Space

end
