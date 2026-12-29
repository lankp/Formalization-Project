/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedDualEvaluationAsApplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionReduction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationRightUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualPairing

/-! # The application morphism at target the structure sheaf is the evaluation of the dual

Let `(X, O_X)` be a ringed space and let `L` be an object of `D(O_X)`. Two morphisms

`L^∨ ⊗^L_{O_X} L ⟶ O_X`

are available. One is `DCAG.SheafOfModules.derivedSheafHomCounit Rc L O_X`, the application
morphism of Stacks 08J8 — the bijection of Stacks 08DI applied to the identity of
`RSheafHom(L, O_X)` — read at target the structure sheaf. The other is
`AlgebraicGeometry.RingedSite.derivedDualEvaluation (ringedSite Rc) L`, the evaluation `ε` of
Tag 0FPU, the bijection of Stacks 08J8 applied to the identity of `L^∨`. They are equal, since
`DCAG.SheafOfModules.derivedDual Rc L` is `RSheafHom(L, O_X)` and both constructions are the
same bijection at the identity of that object.

## Main results

Both results are in the namespace `DCAG.SheafOfModules`.

* `derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation`: the application morphism of
  Stacks 08J8 at target the structure sheaf is the evaluation of Tag 0FPU.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FPU](https://stacks.math.columbia.edu/tag/0FPU)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 100000] HasDerivedCategory.standard
attribute [local instance] derivedMonoidalStructure

-- The statement below crosses the two spellings of the sheaf of rings of the space:
-- `derivedSheafHomCounit Rc` is stated over `StructureSheafModules Rc`, i.e. over
-- `(sheafCompose _ (forget₂ CommRingCat RingCat)).obj Rc`, while
-- `RingedSite.derivedDualEvaluation (ringedSite Rc)` is stated over
-- `DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Rc).O`. The two are the same sheaf of
-- rings, but seeing it needs `TopCat.Sheaf`, `CategoryTheory.sheafCompose` and
-- `Tensor.ringSheaf` unfolded; without that the `Abelian` instances on the two sides are
-- different terms at the transparency the keyed matching of `rw` works at, and the first step
-- of the proof below does not fire. Same attribute, for the same reason, as in the neighbour
-- that defines `ringedSite`, `DCAG.Topology.Sheaves.Cohomology`
-- `.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso`.
attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose Tensor.ringSheaf

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- **The application morphism of Stacks 08J8 at target the structure sheaf is the evaluation of
Tag 0FPU.** Both are the bijection of Stacks 08DI applied to the identity of
`RSheafHom(L, O_X) = L^∨`, the first written through `DCAG.SheafOfModules.derivedSheafHom` and
the second through `AlgebraicGeometry.RingedSite.derivedDual`. -/
theorem derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation
    (L : DerivedCategory (StructureSheafModules Rc)) :
    derivedSheafHomCounit Rc L (RingedSite.derivedStructureSheaf (ringedSite Rc)) =
      RingedSite.derivedDualEvaluation (ringedSite Rc) L := by
  rw [derivedSheafHomCounit_eq, derivedSheafHomTensorEquiv_eq,
    RingedSite.derivedDualEvaluation_eq]

end DCAG.SheafOfModules

end
