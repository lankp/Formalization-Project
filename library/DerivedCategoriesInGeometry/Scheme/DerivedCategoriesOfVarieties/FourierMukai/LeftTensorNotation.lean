/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/LeftTensorNotation.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product

/-!
# The derived tensor product in the second variable

The functor `A ⊗^𝐋 -` on the derived category of a scheme, the projection formula as a natural
transformation in the second variable, and `L p^*𝒪_W ≅ 𝒪_V`.

## Main definitions

* `AlgebraicGeometry.dprojectionFormulaRight`: the map `(R p_* E) ⊗^𝐋 - ⟶ L p^* ⋙ (E ⊗^𝐋 -) ⋙ R p_*`
  of the projection formula ([Stacks, Tag 0B53]).
* `AlgebraicGeometry.derivedTensorSwapIso`: `- ⊗^𝐋 A ≅ A ⊗^𝐋 -`.
* `AlgebraicGeometry.derivedPullbackStructureSheafIso`: `L p^*(𝒪_W[0]) ≅ 𝒪_V[0]`.

## Notation

* `dtenLeft W A` is `A ⊗^𝐋 -` on `D(𝒪_W)`, and `dtenLeft W` the bifunctor.

## References

* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

section Notation

variable {V W : Scheme.{u}}

/-- `dtenLeft W A` is `A ⊗^𝐋 -` on `D(𝒪_W)`, and `dtenLeft W` is the bifunctor. -/
scoped syntax (name := dtenLeftStx) "dtenLeft " term:max (ppSpace term:max)? : term

macro_rules (kind := dtenLeftStx)
  | `(dtenLeft $W $A) => `((AlgebraicGeometry.Scheme.Modules.derivedTensor $W).obj $A)
  | `(dtenLeft $W) => `((AlgebraicGeometry.Scheme.Modules.derivedTensor $W).obj)

/-- The map `(R p_* E) ⊗^𝐋 A ⟶ R p_*(E ⊗^𝐋 L p^*A)` of the projection formula [Stacks, Tag 0B53], as
a natural transformation in `A`. -/
def dprojectionFormulaRight (p : V ⟶ W) (E : DerivedCategory V.Modules) :
    dtenLeft W ((derivedPushforward p).obj E) ⟶
      derivedPullback p ⋙ dtenLeft V E ⋙ derivedPushforward p where
  app A := DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
    p.toLRSHom.toShHom E A
  naturality _ _ a :=
    DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_right
      p.toLRSHom.toShHom E a

/-- The derived pullback of the structure sheaf in degree zero is the structure sheaf in degree
zero. -/
def derivedPullbackStructureSheafIso (p : V ⟶ W) :
    (derivedPullback p).obj ((DerivedCategory.singleFunctor W.Modules 0).obj
        (SheafOfModules.unit W.ringCatSheaf)) ≅
      (DerivedCategory.singleFunctor V.Modules 0).obj (SheafOfModules.unit V.ringCatSheaf) :=
  DCAG.Cohomology.derivedPullbackSingleIso p.toLRSHom.toShHom _
      (DCAG.SheafOfModules.isFlat_unit (W.toRingedSpace).sheaf) ≪≫
    (DerivedCategory.singleFunctor V.Modules 0).mapIso
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p.toLRSHom.toShHom)

end Notation

section Monoidal

variable (W : Scheme.{u})

/-- The derived tensor product is commutative: `- ⊗^𝐋 A ≅ A ⊗^𝐋 -` [Stacks, Tag 0FPB]. -/
def derivedTensorSwapIso (A : DerivedCategory W.Modules) : (derivedTensor W).flip.obj A ≅
    dtenLeft W A :=
  letI : MonoidalCategory (DerivedCategory W.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal W.toRingedSpace.sheaf
  letI : SymmetricCategory (DerivedCategory W.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric W.toRingedSpace.sheaf
  (BraidedCategory.tensorLeftIsoTensorRight A).symm

end Monoidal

end AlgebraicGeometry
