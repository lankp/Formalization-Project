/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LeftDualLocalCoevaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The coevaluation of a left dual on complexes

Let `M^•` and `N^•` be K-flat complexes of modules on a ringed space `(X, O_X)`. A morphism
`O_X ⟶ M^• ⊗^L N^•` of `D(O_X)` is a morphism from `O_X[0]` to `Tot(M^• ⊗ N^•)` in the derived
category.

## Main definitions

* `DCAG.Cohomology.LeftDualPerfect.unitComplex`: the structure sheaf in degree zero.
* `DCAG.Cohomology.LeftDualPerfect.coevaluationUnitHom`: a morphism out of the unit of `D(O_X)` as a
  morphism between images of complexes.

## Main results

* `DCAG.Cohomology.LeftDualPerfect.isStrictlyPerfect_unitComplex`: the structure sheaf in degree
  zero is strictly perfect.

## References

* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0FP8](https://stacks.math.columbia.edu/tag/0FP8)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal DCAG.Cohomology.MonoidalDerived
open DCAG.Cohomology.MonoidalComplexes StrictlyPerfect

universe u d d'

namespace DCAG.Cohomology.LeftDualPerfect

variable (X : RingedSpace.{u, u})

/-- The structure sheaf of a ringed space in degree zero, which is the unit of the tensor product of
complexes. It is reducible since it only abbreviates a complex in one degree. -/
abbrev unitComplex : CochainComplex (Mod X.sheaf) ℤ :=
  (CochainComplex.singleFunctor (Mod X.sheaf) 0).obj
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf))

/-- The structure sheaf in degree zero is a strictly perfect complex. -/
theorem isStrictlyPerfect_unitComplex : IsStrictlyPerfect (unitComplex X) :=
  isStrictlyPerfect_single (isDirectSummandOfFiniteFree_structureModule X) 0

variable [inst : HasDerivedCategory.{d} (Mod X.sheaf)]
  [∀ U : Opens X.carrier,
    HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- Let `M^•` and `N^•` be K-flat complexes. A morphism from the unit of `D(O_X)` to the derived
tensor product of `M^•` and `N^•` as a morphism from `O_X[0]` to `Tot(M^• ⊗ N^•)` in the derived
category. -/
def coevaluationUnitHom (Mc Nc : CochainComplex (Mod X.sheaf) ℤ)
    (hM : KFlat X.sheaf Mc) (hN : KFlat X.sheaf Nc)
    (η : letI := derivedCategoryMonoidalCategory X
      𝟙_ (DerivedModules X.sheaf) ⟶
        DerivedCategory.Q.obj Mc ⊗ DerivedCategory.Q.obj Nc) :
    letI := cochainComplexMonoidalCategory X
    DerivedCategory.Q.obj (unitComplex X) ⟶
      DerivedCategory.Q.obj ((Mc ⊗ Nc : CochainComplex (Mod X.sheaf) ℤ)) :=
  letI := cochainComplexMonoidalCategory X
  letI := derivedCategoryMonoidalCategory X
  (symmetricMonoidalDerivedCategory X).unitIso.inv ≫ η ≫
    ((symmetricMonoidalDerivedCategory X).comparison Mc Nc hM hN).hom

end DCAG.Cohomology.LeftDualPerfect

end
