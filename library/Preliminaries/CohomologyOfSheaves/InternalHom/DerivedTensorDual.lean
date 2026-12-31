/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual

/-!
# The derived dual and the morphism `M ⊗^L L^∨ ⟶ RSheafHom(L, M)`

Let `L` be an object of the derived category of a ringed space `(X, O_X)`. Its dual is
`L^∨ = RSheafHom(L, O_X)`. For every `M` there is a canonical morphism
`M ⊗^L L^∨ ⟶ RSheafHom(L, M)`, natural in `M`.

## Main definitions

* `DCAG.SheafOfModules.derivedDual`: the dual.
* `DCAG.SheafOfModules.derivedTensorDualToSheafHom`: the canonical morphism.

## References

* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.ModuleSections

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The dual `L^∨ = RSheafHom(L, O_X)` of an object `L` of `D(O_X)`. It is reducible since it only
abbreviates a derived internal Hom. -/
abbrev derivedDual (L : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) :=
  RingedSite.derivedDual (ringedSite Rc) L

variable
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor.{u, u, u, u, u} Rc)
      (ComplexShape.up ℤ)]

/-- The canonical morphism `M ⊗^L L^∨ ⟶ RSheafHom(L, M)`. It is the composition morphism with middle
object `O_X` after the identification of `M` with `RSheafHom(O_X, M)`. -/
@[stacks 08I1 "the canonical map"]
def derivedTensorDualToSheafHom
    (L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    ((derivedTensor Rc).obj M).obj (derivedDual Rc L) ⟶
      ((derivedSheafHom Rc).obj (op L)).obj M :=
  RingedSite.derivedTensorDualToSheafHom (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) L M

/-- The canonical map of Stacks 08I1 is the derived composition morphism at intermediate object
the structure sheaf, precomposed in the left tensor factor with the identification of `M` with
`RSheafHom(O_X, M)`. -/
theorem derivedTensorDualToSheafHom_eq_composition
    (L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    derivedTensorDualToSheafHom Rc L M =
      ((derivedTensor Rc).map
            (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv).app
          (derivedDual Rc L) ≫
        RingedSite.derivedSheafHomComposition (ringedSite Rc)
          (canonicalDerivedTensorProduct (ringedSite Rc))
          (RingedSite.derivedInternalHomOfBifunctor (ringedSite Rc)) L
          (RingedSite.derivedStructureSheaf (ringedSite Rc)) M :=
  rfl

end DCAG.SheafOfModules

end
