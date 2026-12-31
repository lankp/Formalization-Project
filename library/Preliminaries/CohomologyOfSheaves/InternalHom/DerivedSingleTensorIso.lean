/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSingleTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorKFlatOneSided
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleBothFactors

/-!
# The derived tensor product with a flat module

Let `M` and `N` be sheaves of modules on a ringed site, with `M` flat. Then
`M[0] ⊗^𝐋 N[0] ≅ (M ⊗ N)[0]`.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorSingleIso`: the isomorphism.

## References

* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 06YN](https://stacks.math.columbia.edu/tag/06YN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The total tensor product of two modules in degree zero is their tensor product in degree
zero. -/
public def tensorObjSingleIso (M N : Mod R) :
    MonoidalCategory.tensorObj (C := Complexes R)
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (MonoidalCategory.tensorObj (C := Mod R) M N) :=
  CochainComplex.KFlatBifunctor.mapBifunctorSingleBothIso
    (MonoidalCategory.curriedTensor (Mod R)) M N

variable [HasDerivedCategory.{d} (Mod R)]

/-- The isomorphism `M[0] ⊗^𝐋 N[0] ≅ (M ⊗ N)[0]` for modules on a ringed site with `M` flat. -/
public def derivedTensorSingleIso (M N : Mod R)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R) M) :
    letI := derivedMonoidal R
    MonoidalCategory.tensorObj
        ((DerivedCategory.singleFunctor (Mod R) 0).obj M)
        ((DerivedCategory.singleFunctor (Mod R) 0).obj N) ≅
      (DerivedCategory.singleFunctor (Mod R) 0).obj
        (MonoidalCategory.tensorObj (C := Mod R) M N) :=
  letI := derivedMonoidal R
  CochainComplex.KFlatMonoidal.derivedTensorLeftKFlatIso (Mod R) (exists_kFlat_resolution R)
      (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat R M hM 0)
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) ≪≫
    (DerivedCategory.Q (C := Mod R)).mapIso (tensorObjSingleIso R M N)

end DCAG.SheafOfModules.DerivedMonoidal

end
