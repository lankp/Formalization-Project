/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleSectionsWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.VanishingAboveTheDimensionInduction

/-!
# An open subspace and the whole space

## References

* [Stacks Project, Tag 0A4L](https://stacks.math.columbia.edu/tag/0A4L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
  etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open subspace `U` of `X` and the identity of `X` form an elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_top {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {U : Subfunctor X} (hU : IsOpenSubspace B S hS U) :
    IsElementaryDistinguishedSquare B S hS hX U (⊤ : Subfunctor X).ι :=
  isElementaryDistinguishedSquare_of_compl_subset B S hS hX U hU (isOpenSubspace_top hX).1 _
    (isOpenSubspace_top hX).2 fun x _ ↦ pointsMap_surjective_of_isIso B S hS _ x

end AlgebraicGeometry.Space
