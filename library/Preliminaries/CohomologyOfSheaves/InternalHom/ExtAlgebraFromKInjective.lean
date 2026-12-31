/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/ExtAlgebraFromKInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtFromStrictlyPerfectResolution
public import Preliminaries.CohomologyOfSheaves.InternalHom.HomComplexCohomologyProduct
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
import Preliminaries.Injectives.KInjective.RightDerivedCriterion

/-!
# The Ext algebra of an object of `D(O_X)`

Let a K-injective complex `I` represent an object `A` of the derived category of a ringed space
`(X, O_X)`. The Ext sheaves `Ext^n(A, A)` are the cohomology sheaves of the internal Hom complex
`SheafHom^•(I, I)`, which form a sheaf of graded algebras by composition.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafExtIsoEndComplexHomology`: the isomorphism of the Ext sheaves
  with the cohomology sheaves.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 0BQP](https://stacks.math.columbia.edu/tag/0BQP)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Category Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive monoidalSpace' symmetricSpace'
  monoidalPreadditiveSpace' monoidalClosedSpace' preservesColimitTensorRightSpace'
  preservesFiniteColimitsTensorRight' preservesFiniteColimitsTensorLeft'

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (I : CochainComplex (StructureSheafModules Rc) ℤ) [I.IsKInjective]

/-- Let the K-injective complex `I` represent `A`. Then `Ext^n(A, A)` is the cohomology sheaf of
degree `n` of `SheafHom^•(I, I)`. -/
def derivedSheafExtIsoEndComplexHomology (A : DerivedCategory (StructureSheafModules Rc))
    (ε : DerivedCategory.Q.obj I ≅ A) (n : ℤ) :
    derivedSheafExt Rc A A n ≅ (endComplex Rc I).homology n :=
  derivedSheafExtMapIso Rc n ε ε.symm ≪≫
    (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).mapIso
      (derivedSheafHomComparison Rc I I) ≪≫
    (DerivedCategory.homologyFunctorFactors (StructureSheafModules Rc) n).app (endComplex Rc I)

/-! ### K-injective presentations of objects of `D(O_X)` -/

/-- Sheaves of `O_X`-modules on a ringed space form a Grothendieck abelian category. -/
local instance isGrothendieckAbelian' :
    IsGrothendieckAbelian.{u} (StructureSheafModules Rc) :=
  _root_.SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheaf Rc)

/-- Every object of `D(O_X)` is represented by a K-injective complex. -/
theorem exists_kInjective_presentation (A : DerivedCategory (StructureSheafModules Rc)) :
    ∃ I : CochainComplex (StructureSheafModules Rc) ℤ,
      I.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj I ≅ A) := by
  obtain ⟨I, q, hI, hq⟩ := DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _
    (DerivedCategory.Q.objPreimage A)
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  exact ⟨I, hI, ⟨(asIso (DerivedCategory.Q.map q)).symm ≪≫
    DerivedCategory.Q.objObjPreimageIso A⟩⟩

/-- A chosen K-injective complex presenting an object of `D(O_X)`. -/
def kInjectiveModel (A : DerivedCategory (StructureSheafModules Rc)) :
    CochainComplex (StructureSheafModules Rc) ℤ :=
  (exists_kInjective_presentation Rc A).choose

/-- The chosen complex `kInjectiveModel Rc A` is K-injective. -/
theorem isKInjective_kInjectiveModel (A : DerivedCategory (StructureSheafModules Rc)) :
    (kInjectiveModel Rc A).IsKInjective :=
  (exists_kInjective_presentation Rc A).choose_spec.1

/-- The isomorphism between the class of `kInjectiveModel Rc A` and `A`. -/
def kInjectiveModelIso (A : DerivedCategory (StructureSheafModules Rc)) :
    DerivedCategory.Q.obj (kInjectiveModel Rc A) ≅ A :=
  (exists_kInjective_presentation Rc A).choose_spec.2.some

end DCAG.SheafOfModules

end
