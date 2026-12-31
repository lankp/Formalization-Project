/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleToposMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# The morphism of small étale topoi of a morphism of algebraic spaces

A morphism `f : X ⟶ Y` of algebraic spaces over `S` induces a morphism of the small étale topoi.  It
is the morphism of the spaces-étale topoi given by base change, transported along the equivalences
between the two topoi of a space.  The sheaves are sheaves of sets in the universe `u + 1` of the
sites.

## Main definitions

* `MorphismOfTopoi.transport`: the transport of a morphism of topoi along equivalences.
* `AlgebraicGeometry.Space.smallEtaleToposEquiv`: the equivalence between the spaces-étale topos and
  the small étale topos.
* `AlgebraicGeometry.Space.smallToposMorphism`: the morphism of small étale topoi.
* `AlgebraicGeometry.Space.smallToposMorphismComparison`: the comparison of its direct image with
  that of the morphism of spaces-étale topoi.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

namespace MorphismOfTopoi

variable {E : Type u₁} [Category.{v₁} E] {F : Type u₂} [Category.{v₂} F]
  {G : Type u₃} [Category.{v₃} G] {E' : Type u₄} [Category.{v₄} E']
  {F' : Type u₅} [Category.{v₅} F'] {G' : Type u₆} [Category.{v₆} G']

/-- The transport of a morphism of topoi `φ : E → F` along equivalences `E ≌ E'` and `F ≌ F'`. -/
noncomputable def transport (φ : MorphismOfTopoi E F) (eE : E ≌ E') (eF : F ≌ F') :
    MorphismOfTopoi E' F' where
  pushforward := eE.inverse ⋙ φ.pushforward ⋙ eF.functor
  inverseImage := eF.inverse ⋙ φ.inverseImage ⋙ eE.functor
  adj := (eF.symm.toAdjunction.comp φ.adj).comp eE.toAdjunction
  preservesFiniteLimits :=
    have := φ.preservesFiniteLimits
    haveI : PreservesFiniteLimits (φ.inverseImage ⋙ eE.functor) :=
      comp_preservesFiniteLimits _ _
    comp_preservesFiniteLimits _ _

/-- The direct image of `φ.transport eE eF` corresponds to that of `φ` under the equivalences. -/
noncomputable def transportPushforwardComparison (φ : MorphismOfTopoi E F) (eE : E ≌ E')
    (eF : F ≌ F') :
    eE.functor ⋙ (φ.transport eE eF).pushforward ≅ φ.pushforward ⋙ eF.functor :=
  Functor.isoWhiskerRight eE.unitIso.symm (φ.pushforward ⋙ eF.functor) ≪≫
    Functor.leftUnitor _

/-- Transport is compatible with composition on direct images. -/
noncomputable def transportCompPushforward (φ : MorphismOfTopoi E F)
    (ψ : MorphismOfTopoi F G) (eE : E ≌ E') (eF : F ≌ F') (eG : G ≌ G') :
    (MorphismOfTopoi.comp (ψ.transport eF eG) (φ.transport eE eF)).pushforward ≅
      ((MorphismOfTopoi.comp ψ φ).transport eE eG).pushforward :=
  Functor.isoWhiskerLeft (eE.inverse ⋙ φ.pushforward)
    (Functor.isoWhiskerRight eF.unitIso.symm (ψ.pushforward ⋙ eG.functor))

end MorphismOfTopoi

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The equivalence between the spaces-étale topos and the small étale topos of an algebraic space,
given by restriction to étale charts. -/
noncomputable def smallEtaleToposEquiv (X : AlgebraicSpaces B S hS) :
    Sheaf (SpacesEtale.topology B S hS X) (Type (u + 1)) ≌
      Sheaf (SmallEtale.topology B S hS X.1) (Type (u + 1)) :=
  ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type (u + 1))
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).asEquivalence

/-- The morphism of small étale topoi induced by a morphism of algebraic spaces. -/
@[stacks 03G2 "part (3), morphism of small étale topoi"]
noncomputable def smallToposMorphism {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    MorphismOfTopoi
      (Sheaf (SmallEtale.topology B S hS X.1) (Type (u + 1)))
      (Sheaf (SmallEtale.topology B S hS Y.1) (Type (u + 1))) :=
  ((spacesBaseChange_isMorphismOfSites B S hS f).morphismOfTopoi).transport
    (smallEtaleToposEquiv B S hS X) (smallEtaleToposEquiv B S hS Y)

/-- The direct image of `smallToposMorphism f` corresponds to that of the morphism of spaces-étale
topoi. -/
@[stacks 03G2 "part (3), comparison with the spaces-étale topoi"]
noncomputable def smallToposMorphismComparison {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type (u + 1))
          (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)) ⋙
        (smallToposMorphism B S hS f).pushforward ≅
      ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type (u + 1))
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
        (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type (u + 1))
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  MorphismOfTopoi.transportPushforwardComparison _ _ _

end AlgebraicGeometry.Space

end
