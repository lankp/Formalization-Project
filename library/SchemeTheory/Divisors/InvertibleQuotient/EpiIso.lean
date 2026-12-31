/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleQuotient/EpiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal

/-!
# A surjection between invertible sheaves of modules is an isomorphism

Let `X` be a ringed space and `q : E ⟶ L` a surjection of sheaves of `𝒪_X`-modules with `E` and `L`
both invertible. Then `q` is an isomorphism.

## Main results

* `DCAG.SheafOfModules.isIso_of_epi_of_isInvertible`: a surjection between two invertible sheaves of
  modules on a ringed space is an isomorphism

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace DCAG.SheafOfModules

/-- A surjection between two invertible sheaves of modules on a ringed space is an isomorphism. -/
theorem isIso_of_epi_of_isInvertible (X : AlgebraicGeometry.RingedSpace.{u, u})
    {E L : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (q : E ⟶ L) [Epi q]
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property E]
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property L] :
    IsIso q := by
  have hmono : Mono q := by
    apply AlgebraicGeometry.SheafOfModules.mono_of_stalk_mono
    intro x
    let := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X E.val x
    let := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X L.val x
    have hE := module_invertible_grpStalk X E x
    have hL := module_invertible_grpStalk X L x
    have hepi : Epi ((AlgebraicGeometry.SheafOfModules.stalkFunctor
        (structureSheafRing X) x).map q) :=
      (AlgebraicGeometry.SheafOfModules.stalkFunctor
        (structureSheafRing X) x).map_epi q
    have hsurj : Function.Surjective (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL X E.val
      L.val q.val x) :=
      (ModuleCat.epi_iff_surjective _).mp hepi
    have hbij := Module.Invertible.bijective_of_surjective hsurj
    exact (ModuleCat.mono_iff_injective _).mpr hbij.injective
  exact isIso_of_mono_of_epi q

end DCAG.SheafOfModules

end
