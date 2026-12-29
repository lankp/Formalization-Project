/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualLeftDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.CompositionApplicationLawGeneral
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationRightUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualEvaluationAsApplication
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectnessFromTheRingedSite
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualTensorHom
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.Categories.Monoidal.Rigid
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.SheavesOfModules.OnSpace
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicGeometry.Scheme
import Preliminaries.Tags.StacksAttribute

/-!
# The derived dual of a perfect object is a left dual

Let `(X, O_X)` be a ringed space and let `K` be a perfect object of `D(O_X)`, with
`K^∨ = RSheafHom(K, O_X)`.  The canonical map `K ⊗^L_{O_X} K^∨ ⟶ RSheafHom(K, K)` is an
isomorphism; let `η : O_X ⟶ K ⊗^L_{O_X} K^∨` be the map sending `1` to the section corresponding
to `id_K` under it, and `ε : K^∨ ⊗^L_{O_X} K ⟶ O_X` the evaluation map.  Then `K^∨, η, ε` is a
left dual of `K` (Stacks 0FPC): the two triangle identities

`(1 ⊗ ε) ∘ (η ⊗ 1) = id_K` and `(ε ⊗ 1) ∘ (1 ⊗ η) = id_{K^∨}`

hold.  The first is the composite of the defining property of `η`, the unit law of the
application morphism, and the composition law
`DCAG.SheafOfModules.compositionApplicationLaw` at intermediate object `O_X`; the second
follows from the first because `ε` detects endomorphisms of `K^∨`.

## Main results

* `DCAG.SheafOfModules.exactPairingDerivedDual`: the exact pairing `(K, K^∨)` with
  coevaluation `η` and evaluation `ε`.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- **The composition law at intermediate object the structure sheaf**, in the monoidal spelling
of Stacks 0FPT and with the inner application written as the evaluation `ε` of `K^∨`. -/
theorem derivedSheafHomComposition_structureSheaf_whiskerRight_comp_derivedSheafHomCounit
    (K : DerivedCategory (StructureSheafModules Rc)) :
    (letI := derivedMonoidalStructure Rc
    derivedSheafHomComposition Rc K
          (RingedSite.derivedStructureSheaf (ringedSite Rc)) K ▷ K ≫
        derivedSheafHomCounit Rc K K =
      (α_ (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).obj K)
          (derivedDual Rc K) K).hom ≫
        (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).obj K ◁
          derivedDualEvaluation Rc K) ≫
          derivedSheafHomCounit Rc
            (RingedSite.derivedStructureSheaf (ringedSite Rc)) K) := by
  have h := compositionApplicationLaw Rc K (RingedSite.derivedStructureSheaf (ringedSite Rc)) K
  unfold CompositionApplicationLaw at h
  rw [derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation] at h
  exact h

variable (K : DerivedCategory (StructureSheafModules Rc))

/-- **The left dual of a perfect object.**  For a perfect `K` the coevaluation
`η = DCAG.SheafOfModules.derivedDualCoevaluation` and the evaluation
`ε = DCAG.SheafOfModules.derivedDualEvaluation` form an exact pairing of `K` with
`K^∨ = RSheafHom(K, O_X)`. -/
@[instance_reducible]
def exactPairingDerivedDual (hK : (ringedSite Rc).IsPerfect K) :
    (letI := derivedMonoidalStructure Rc
    ExactPairing K (derivedDual Rc K)) :=
  exactPairingDerivedDualOfCompositionLaw Rc K hK
    (derivedSheafHomComposition_structureSheaf_whiskerRight_comp_derivedSheafHomCounit Rc K)

end DCAG.SheafOfModules

end
