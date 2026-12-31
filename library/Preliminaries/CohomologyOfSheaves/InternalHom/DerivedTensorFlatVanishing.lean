/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorFlatVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor

/-!
# The derived tensor product of flat modules with zero tensor product

Let `M` and `N` be modules on a ringed site with `M` flat and `M ⊗ N = 0`. Then the derived tensor
product of `M` and `N` in degree zero vanishes.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 06YN](https://stacks.math.columbia.edu/tag/06YN)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.SheafOfModules.DerivedMonoidal

/-- A complex whose terms are zero is zero. -/
private theorem isZero_of_forall_isZero_X {D : Type*} [Category* D] [Preadditive D] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex D c) (h : ∀ i, IsZero (K.X i)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  exact (h i).eq_of_src _ _

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

/-- Every term of the termwise complex `p ↦ M[0]^p ⊗_O N` is a zero object when `M ⊗_O N` is:
in degree zero it is `M ⊗_O N` up to the identification `M[0]^0 ≅ M`, and in every other degree
`M[0]^p` is a zero object, which an additive bifunctor carries to one. -/
private theorem isZero_rowComplex_single_X (M N : Mod R)
    (h : IsZero (MonoidalCategory.tensorObj (C := Mod R) M N)) (p : ℤ) :
    IsZero ((CochainComplex.KFlatBifunctor.rowComplex (curriedTensor (Mod R))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M) N).X p) := by
  by_cases hp : p = 0
  · subst hp
    exact h.of_iso (((curriedTensor (Mod R)).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M)).app N)
  · exact CochainComplex.KFlatBifunctor.isZero_obj_obj_of_isZero (curriedTensor (Mod R))
      (HomologicalComplex.isZero_single_obj_X _ 0 M p hp) N

/-- If the tensor product of two modules is zero, then so is the total tensor product of the modules
in degree zero. -/
public theorem isZero_tensorObj_single_of_isZero (M N : Mod R)
    (h : IsZero (MonoidalCategory.tensorObj (C := Mod R) M N)) :
    IsZero (MonoidalCategory.tensorObj (C := Complexes R)
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) :=
  (isZero_of_forall_isZero_X _ (isZero_rowComplex_single_X R M N h)).of_iso
    (CochainComplex.KFlatBifunctor.totalSingleIso (curriedTensor (Mod R)) _ N)

end DCAG.SheafOfModules.DerivedMonoidal

end
