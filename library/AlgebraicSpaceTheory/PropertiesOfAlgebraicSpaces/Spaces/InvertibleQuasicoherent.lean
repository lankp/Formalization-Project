/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InvertibleQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-!
# Invertible modules on an algebraic space

An invertible module on an algebraic space is finite locally free of rank one, and so
quasi-coherent.

## Main results

* `AlgebraicGeometry.Space.isFiniteLocallyFreeOfRank_one_of_isInvertible`: an invertible
  $𝒪_X$-module is finite locally free of rank one.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertible`: an invertible $𝒪_X$-module is
  quasi-coherent.

## References

* [Stacks Project, Tag 0B8Q](https://stacks.math.columbia.edu/tag/0B8Q)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- An invertible $𝒪_X$-module on an algebraic space is finite locally free of rank one (Tag 0B8Q).
-/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (h : DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property M) :
    RingedSite.IsFiniteLocallyFreeOfRank (smallEtaleRingedSite B S hS X.1 X.2) M 1 := by
  have h₁ : HasWeakSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasWeakSheafify (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u})
  have h₂ : (smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((SmallEtale.topology B S hS X.1).WEqualsLocallyBijective AddCommGrpCat.{u})
  have h₃ : DCAG.SheafOfModules.IsInvertible
      (smallEtaleRingedSite B S hS X.1 X.2).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).property M := h
  exact RingedSite.isFiniteLocallyFreeOfRank_one_of_isInvertible'
    (smallEtaleRingedSite B S hS X.1 X.2) _
    (smallEtaleRingedSite_isLocallyRinged B S hS X.1 X.2)

/-- An invertible $𝒪_X$-module on an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_isInvertible
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (h : DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property M) :
    M.IsQuasicoherentOnSite := by
  have hfree : SheafOfModules.IsFiniteLocallyFreeOnSite M :=
    (isFiniteLocallyFreeOfRank_one_of_isInvertible B S hS X M h).isFiniteLocallyFreeOnSite
  have : M.IsFinitePresentationOnSite :=
    SheafOfModules.isFinitePresentationOnSite_of_isFiniteLocallyFreeOnSite hfree
  infer_instance

end AlgebraicGeometry.Space

end
