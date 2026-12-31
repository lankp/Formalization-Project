/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleExtensionByZeroForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForgetLocalized
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall

/-!
# Extension by zero of modules and of abelian sheaves

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`. The abelian sheaf underlying the
extension by zero `f_! M` of an `𝒪_X`-module is the extension by zero of the abelian sheaf
underlying `M`. This is Stacks 0798, whose condition holds since composition with `f` is an
equivalence from the charts over a chart `W` of `X` to the charts over `W` as a chart of `Y`.

## Main results

* `AlgebraicGeometry.Space.isIso_etaleLowerShriekForgetComparison`: the comparison is an
  isomorphism.

## References

* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- For an étale morphism of algebraic spaces the comparison from the extension by zero of the
underlying abelian sheaf to the abelian sheaf underlying the extension by zero of modules is an
isomorphism. -/
@[stacks 0798 "postcomposition along an étale morphism of algebraic spaces"]
instance isIso_etaleLowerShriekForgetComparison (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    IsIso (DCAG.SheafOfModules.lowerShriekForgetComparison.{u, u}
      (smallEtalePostcomp B S hS f hf)
      (DCAG.SheafOfModules.structureMap (SmallEtale.topology B S hS X.1)
        (SmallEtale.topology B S hS Y.1) (smallEtalePostcomp B S hS f hf)
        (structureRingSheaf B S hS Y))) := by
  have hsheafify : HasWeakSheafify (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{u} :=
    inferInstance
  have hbij : (SmallEtale.topology B S hS Y.1).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  exact DCAG.SheafOfModules.isIso_lowerShriekForgetComparison_of_sliceEquivalence
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)
    (smallEtalePostcomp B S hS f hf) (structureRingSheaf B S hS Y)

end AlgebraicGeometry.Space

end
