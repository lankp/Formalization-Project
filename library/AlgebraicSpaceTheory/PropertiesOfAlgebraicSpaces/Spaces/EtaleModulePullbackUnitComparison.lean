/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullbackUnitComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageIsoComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero

/-!
# The unit of étale restriction

Let $τ : V → W$ be an étale morphism of algebraic spaces. This file expresses the unit of étale
restriction of modules by the unit $F → τ_*τ^*F$ of pullback and pushforward, and the unit of étale
restriction of sheaves of sets by the isomorphism $τ^{-1}P ≅ P|_V$.

## Main results

* `AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_app`: the unit of étale restriction of
  modules.
* `AlgebraicGeometry.Space.homEquiv_smallToposMorphismTypeU_inverseImageIso_hom_app`: the unit of
  étale restriction of sheaves of sets.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V W : AlgebraicSpaces B S hS} (τ : V ⟶ W)

/-- The unit of étale restriction of modules is the unit $F → τ_*τ^*F$ of pullback and pushforward,
followed by the direct image of $τ^*F ≅ F|_V$. -/
theorem etaleModulePullbackAdjunction_unit_app (hτ : IsEtale B S hS τ.hom)
    (F : Modules.{u, u} B S hS W.1 W.2) :
    (etaleModulePullbackAdjunction B S hS τ hτ).unit.app F =
      (modulePullbackAdjunction B S hS τ).unit.app F ≫
        (modulePushforward B S hS τ).map
          ((modulePullbackIsoEtaleModulePullback B S hS τ hτ).hom.app F) := rfl

/-- As a map of sheaves of sets, the unit of étale restriction of modules is the unit $F → τ_*τ^*F$
of pullback and pushforward, followed by the direct image of $τ^*F ≅ F|_V$. -/
theorem moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app_comp
    (hτ : IsEtale B S hS τ.hom) (F : Modules.{u, u} B S hS W.1 W.2) :
    (Sheaf.moduleSheafFunctor.{u, u, u + 1}
          (AlgebraicGeometry.Space.structureRingSheaf B S hS W)).map
        ((etaleModulePullbackAdjunction B S hS τ hτ).unit.app F) =
      (Sheaf.moduleSheafFunctor.{u, u, u + 1}
            (AlgebraicGeometry.Space.structureRingSheaf B S hS W)).map
          ((modulePullbackAdjunction B S hS τ).unit.app F) ≫
        (smallEtaleDirectImage B S hS τ).map
          ((Sheaf.moduleSheafFunctor.{u, u, u + 1}
            (AlgebraicGeometry.Space.structureRingSheaf B S hS V)).map
              ((modulePullbackIsoEtaleModulePullback B S hS τ hτ).hom.app F)) :=
  (congrArg (Sheaf.moduleSheafFunctor.{u, u, u + 1}
        (AlgebraicGeometry.Space.structureRingSheaf B S hS W)).map
      (etaleModulePullbackAdjunction_unit_app B S hS τ hτ F)).trans
    ((Sheaf.moduleSheafFunctor.{u, u, u + 1}
      (AlgebraicGeometry.Space.structureRingSheaf B S hS W)).map_comp _ _)

/-- For a sheaf of sets `P` on the small étale site of $W$, the isomorphism $τ^{-1}P ≅ P|_V$ is
adjoint to the unit of étale restriction of sheaves of sets. -/
theorem homEquiv_smallToposMorphismTypeU_inverseImageIso_hom_app (hτ : IsEtale B S hS τ.hom)
    (P : Sheaf (SmallEtale.topology B S hS W.1) (Type u)) :
    (smallToposMorphismTypeU B S hS τ).adj.homEquiv _ _
        ((smallToposMorphismTypeUInverseImageIso B S hS τ hτ).hom.app P) =
      (smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app P :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ P

end AlgebraicGeometry.Space

end
