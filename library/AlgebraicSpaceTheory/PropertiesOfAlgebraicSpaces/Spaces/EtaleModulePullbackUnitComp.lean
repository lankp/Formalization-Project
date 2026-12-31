/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackUnitComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence

/-!
# Étale restriction along identities and composites

Étale restriction of modules along an identity morphism is the identity functor, and along a
composite it is the composite of the restrictions.

## Main definitions

* `AlgebraicGeometry.Space.etaleModulePullbackIdIso`: the isomorphism for an identity morphism.
* `AlgebraicGeometry.Space.etaleModulePullbackCompIso`: the isomorphism for a composite.

## Main results

* `AlgebraicGeometry.Space.etaleModulePullback_congr`: étale restriction along equal morphisms.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Étale restriction of modules along equal morphisms is equal. -/
theorem etaleModulePullback_congr {X Y : AlgebraicSpaces B S hS} {f g : X ⟶ Y}
    (hf : IsEtale B S hS f.hom) (hg : IsEtale B S hS g.hom) (h : f = g) :
    etaleModulePullback.{u, m} B S hS f hf = etaleModulePullback.{u, m} B S hS g hg := by
  subst h; rfl

/-- Étale restriction of modules along an identity morphism is isomorphic to the identity functor.
-/
noncomputable def etaleModulePullbackIdIso {X : AlgebraicSpaces B S hS}
    (h : IsEtale B S hS (𝟙 X : X ⟶ X).hom) :
    etaleModulePullback.{u, m} B S hS (𝟙 X) h ≅ 𝟭 (Modules.{u, m} B S hS X.1 X.2) :=
  SheafOfModules.pushforwardId _

/-- Étale restriction of modules along `g` and then along `f` is isomorphic to étale restriction
along `f ≫ g`. -/
noncomputable def etaleModulePullbackCompIso {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsEtale B S hS f.hom) (hg : IsEtale B S hS g.hom)
    (hfg : IsEtale B S hS (f ≫ g).hom) :
    etaleModulePullback.{u, m} B S hS g hg ⋙ etaleModulePullback.{u, m} B S hS f hf ≅
      etaleModulePullback.{u, m} B S hS (f ≫ g) hfg :=
  SheafOfModules.pushforwardComp (F := smallEtalePostcomp B S hS f hf)
    (G := smallEtalePostcomp B S hS g hg) (φ := 𝟙 _) (ψ := 𝟙 _)

end AlgebraicGeometry.Space

end
