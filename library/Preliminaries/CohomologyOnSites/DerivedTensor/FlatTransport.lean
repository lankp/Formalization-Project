/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/FlatTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct

/-!
# Transport of flatness along isomorphisms, and flatness of a zero module

Flatness of a sheaf of modules is a property of its isomorphism class, and the zero sheaf of
modules is flat, as an empty direct sum of flat modules.

## Main results

* `AlgebraicGeometry.SheafOfModules.IsFlat.of_iso`: flatness transports along an isomorphism.
* `AlgebraicGeometry.SheafOfModules.IsFlat.of_isZero`: a zero sheaf of modules is flat.

## References

* [The Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [The Stacks Project, Tag 03EU](https://stacks.math.columbia.edu/tag/03EU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- Flatness of a sheaf of modules transports along an isomorphism. -/
theorem IsFlat.of_iso
    {M N : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)}
    (e : M ≅ N) (hM : IsFlat.{u, u, u, u} (O := R) M) : IsFlat.{u, u, u, u} (O := R) N :=
  (DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R N).2
    ((exactFunctor _ _).prop_of_iso
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.mapIso e)
      ((DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R M).1 hM))

/-- A zero sheaf of modules is flat: it is the direct sum of the empty family of flat
modules. -/
theorem IsFlat.of_isZero
    {M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)}
    (hM : IsZero M) : IsFlat.{u, u, u, u} (O := R) M := by
  let E : PEmpty.{u + 1} →
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) := fun i ↦ nomatch i
  exact IsFlat.of_iso R (IsZero.iso (DCAG.Cohomology.isInitialCoproductOfIsEmpty E).isZero hM)
    (DCAG.SheafOfModules.FlatCoproduct.isFlat_coproduct.{u, u} E (fun i ↦ nomatch i))

end AlgebraicGeometry.SheafOfModules

end

end
