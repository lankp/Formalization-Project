/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/ModuleCohomologyDeltaFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef

/-!
# The long exact cohomology sequence over an open

Let `R` be a sheaf of rings on a space `X` and `U` an open of `X`. Sections over `U` of sheaves of
`R`-modules are represented by a sheaf of modules, so `Hⁿ(U, -)` is an `Ext` functor and carries its
`δ`-functor structure.

## Main definitions

* `DCAG.Cohomology.ModuleDelta.sectionsCorepresentation`: the representation of `Γ(U, -)`.
* `DCAG.Cohomology.ModuleDelta.cohomologyDeltaFunctor`: the `δ`-functor `Hⁿ(U, -)`.

## Main results

* `DCAG.Cohomology.ModuleDelta.cohomologyDeltaFunctor_isUniversal`: it is universal.

## References

* [Stacks Project, Tag 010S](https://stacks.math.columbia.edu/tag/010S)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ModuleSheafCohomology

universe u

namespace DCAG.Cohomology.ModuleDelta

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (U : Opens X)

/-- The sheaf of modules which represents sections over `U`: the sheafification of the free presheaf
of modules on `U`. -/
def sectionsCorepresenting : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    (PresheafOfModules.tensorPresheaf.{u} R.obj (yoneda.obj U ⋙ AddCommGrpCat.free))

/-- Sections over `U` are the morphisms out of `sectionsCorepresenting R U`. -/
def sectionsCorepresentation :
    secF R U ≅ preadditiveCoyoneda.obj (op (sectionsCorepresenting R U)) :=
  Functor.isoWhiskerLeft (SheafOfModules.toSheaf R)
      (evaluationRepresentation (Opens.grothendieckTopology X) U) ≪≫
    (tensorSheafHomIso.{u} _ R (yoneda.obj U ⋙ AddCommGrpCat.free)).symm

/-- The `δ`-functor with components `Hⁿ(U, -)`, obtained from the one of `Ext`. -/
def cohomologyDeltaFunctor : DeltaFunctor (SheafOfModules.{u} R) AddCommGrpCat.{u} :=
  selfDerivedDeltaFunctor (secF R U) _ (sectionsCorepresentation R U)

/-- The `δ`-functor of the cohomology over `U` is universal. -/
instance cohomologyDeltaFunctor_isUniversal : (cohomologyDeltaFunctor R U).IsUniversal :=
  selfDerivedDeltaFunctor_isUniversal _ _ (sectionsCorepresentation R U)

end DCAG.Cohomology.ModuleDelta

end
