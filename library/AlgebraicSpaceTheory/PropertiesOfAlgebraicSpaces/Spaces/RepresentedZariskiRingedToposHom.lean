/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiRingedToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor

/-!
# The morphism from the small étale topos of a representable algebraic space to the Zariski topos

Let $U$ be an object of the big fppf site, with scheme $X_0$ and algebraic space $X = h_U$. The
small étale topos of $X$ is that of $X_0$ ([Stacks, Tag 04M0]). This gives a morphism of ringed
topoi $\varepsilon \colon (X_{\text{étale}}, \mathcal O_X) \to (X_{0, \text{Zar}}, \mathcal
O_{X_0})$.

## Main definitions

* `AlgebraicGeometry.Space.representedSmallEtaleRingedToposHom`: the equivalence of the small étale
  ringed topoi.
* `AlgebraicGeometry.Space.representedZariskiRingedToposHom`: the morphism $\varepsilon$.
* `AlgebraicGeometry.Space.representedSchemeOpensToSmallEtale`: the functor from the opens of $X_0$
  to the étale charts of $X$.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The scheme of an object $U$ of the big fppf site over $S$. -/
abbrev representedScheme : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj U

/-- The equivalence from the small étale site of $X$ to that of $X_0$ is continuous. -/
instance
    isContinuous_representedSmallEtaleEquivalence_symm_functor :
    (representedSmallEtaleEquivalence B S hS U).symm.functor.IsContinuous
      (representedSchemeSmallEtaleTopology B S hS U)
      (SmallEtale.topology B S hS (yoneda.obj U)) :=
  isContinuous_representedSmallEtaleEquivalence_inverse B S hS U

/-- The equivalence from the small étale site of $X_0$ to that of $X$ is continuous. -/
instance
    isContinuous_representedSmallEtaleEquivalence_symm_inverse :
    (representedSmallEtaleEquivalence B S hS U).symm.inverse.IsContinuous
      (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSchemeSmallEtaleTopology B S hS U) :=
  isContinuous_representedSmallEtaleEquivalence_functor B S hS U

/-- The equivalence from the small étale site of $X_0$ to that of $X$ is a dense subsite. -/
instance
    isDenseSubsite_representedSmallEtaleEquivalence_symm_inverse :
    (representedSmallEtaleEquivalence B S hS U).symm.inverse.IsDenseSubsite
      (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSchemeSmallEtaleTopology B S hS U) :=
  isDenseSubsite_representedSmallEtaleEquivalence_functor B S hS U

/-- The equivalence of the small étale topoi of $X$ and $X_0$ as a morphism of topoi ([Stacks, Tag
04M0]). -/
def representedSmallEtaleToposMorphism :
    MorphismOfTopoi (Sheaf (SmallEtale.topology B S hS (yoneda.obj U)) (Type u))
      (Sheaf (representedSchemeSmallEtaleTopology B S hS U) (Type u)) where
  inverseImage := (representedSmallEtaleEquivalence B S hS U).functor.sheafPushforwardContinuous
    (Type u) (SmallEtale.topology B S hS (yoneda.obj U))
    (representedSchemeSmallEtaleTopology B S hS U)
  pushforward := (representedSmallEtaleEquivalence B S hS U).inverse.sheafPushforwardContinuous
    (Type u) (representedSchemeSmallEtaleTopology B S hS U)
    (SmallEtale.topology B S hS (yoneda.obj U))
  adj := (Equivalence.sheafCongr (representedSchemeSmallEtaleTopology B S hS U)
    (SmallEtale.topology B S hS (yoneda.obj U))
    (representedSmallEtaleEquivalence B S hS U).symm (Type u)).toAdjunction
  preservesFiniteLimits := Functor.preservesFiniteLimits_sheafPushforwardContinuous
    (SmallEtale.topology B S hS (yoneda.obj U)) (representedSchemeSmallEtaleTopology B S hS U)
    (representedSmallEtaleEquivalence B S hS U).functor (Type u)

/-- The structure sheaf of the small étale site of $X_0$ is the restriction of that of $X$. -/
def representedCommRingStructureMap :
    (representedSchemeRingedTopos B S hS U).O ⟶
      ((representedSmallEtaleEquivalence B S hS U).inverse.sheafPushforwardContinuous
          CommRingCat.{u} (representedSchemeSmallEtaleTopology B S hS U)
          (SmallEtale.topology B S hS (yoneda.obj U))).obj
        (smallEtaleRingedTopos B S hS (representedSpace U)).O where
  hom := 𝟙 _

/-- The equivalence of the small étale topoi of $X$ and $X_0$ as a morphism of ringed topoi. -/
def representedSmallEtaleRingedToposHom :
    RingedToposHom (smallEtaleRingedTopos B S hS (representedSpace U))
      (representedSchemeRingedTopos B S hS U) where
  toToposHom := representedSmallEtaleToposMorphism B S hS U
  fSharp := representedCommRingStructureMap B S hS U ≫
    (restrictionCommRingIso (representedSchemeSmallEtaleTopology B S hS U)
      (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U).inverse
      (smallEtaleRingedTopos B S hS (representedSpace U)).O).inv

/-- The morphism of ringed topoi $\varepsilon$ from the small étale topos of $X$ to the Zariski
topos of $X_0$. -/
@[sga "4 VII 4.2.2"]
abbrev representedZariskiRingedToposHom :
    RingedToposHom (smallEtaleRingedTopos B S hS (representedSpace U))
      (representedScheme B S hS U).zariskiRingedTopos :=
  RingedToposHom.comp (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := representedSchemeRingedTopos B S hS U)
    (Z := (representedScheme B S hS U).zariskiRingedTopos)
    (_root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom (associatedBigEtaleSite B)
      (representedScheme B S hS U) U.left.property)
    (representedSmallEtaleRingedToposHom B S hS U)

/-- The functor which sends an open $V$ of $X_0$ to the étale chart $V$ of $X$. -/
abbrev representedSchemeOpensToSmallEtale :
    (representedScheme B S hS U).Opens ⥤
      SmallEtale B S hS (yoneda.obj U) :=
  _root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
      (representedScheme B S hS U) U.left.property ⋙
    (representedSmallEtaleEquivalence B S hS U).inverse

end AlgebraicGeometry.Space
