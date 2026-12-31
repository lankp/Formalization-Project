/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiPullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChangeEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModuleAdjunction

/-!
# The pullback from the Zariski site commutes with pullbacks along morphisms of schemes

Let $g \colon T' \to T$ be a morphism of schemes of the big fppf site, and let $\varepsilon$ and
$\varepsilon'$ be the morphisms from the small étale topoi of $h_T$ and $h_{T'}$ to the Zariski
topoi.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiModulePullbackCompIso`: the isomorphism
  $g^*\varepsilon^* \cong \varepsilon'^*g^*$.

## References

* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The two descriptions of the functor from the modules on the small étale site of $U$ to those on
$h_U$ agree. -/
def representedModulePushforwardIsoSmallEtaleModuleEquivalenceFunctor (U : BigFppfOver B S hS) :
    representedModulePushforward B S hS U ≅
      (representedSmallEtaleModuleEquivalence B S hS U).functor :=
  Iso.refl _

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)

/-- For a morphism $g \colon T' \to T$ of schemes, $g^*\varepsilon^* \cong \varepsilon'^*g^*$ as
functors from the modules on $T$ to those on $h_{T'}$. -/
def representedZariskiModulePullbackCompIso :
    representedZariskiModulePullback B S hS T ⋙
        modulePullback B S hS (representedSpaceMap B S hS g) ≅
      Scheme.Modules.pullback (B.inclusion.map g.left) ⋙
        representedZariskiModulePullback B S hS T' :=
  Functor.isoWhiskerRight
      (representedZariskiModulePullbackAssociatedModuleIso
        B S hS T) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
        (representedModulePushforwardIsoSmallEtaleModuleEquivalenceFunctor B S hS T) _ ≪≫
      representedSmallEtaleModuleEquivalencePullbackIso B S hS g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (_root_.AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso
      (associatedBigEtaleSite B) g.left).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        (representedModulePushforwardIsoSmallEtaleModuleEquivalenceFunctor B S hS T').symm ≪≫
      (representedZariskiModulePullbackAssociatedModuleIso
        B S hS T').symm)

end AlgebraicGeometry.Space
