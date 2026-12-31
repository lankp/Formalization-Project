/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/SliceDerivedTensorTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
import Preliminaries.Categories.Shift.CommShiftTwoOfIso
import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransport
import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatInBothVariables
import Preliminaries.CohomologyOnSites.KFlat.RestrictionToSlice

/-!
# The derived tensor product commutes with restriction to a slice site

Let `(C, O)` be a ringed site and `U` an object of `C`. Restriction of sheaves of modules to `C/U`
is exact, commutes with the tensor product and preserves K-flatness in both variables. So
`(K ⊗^𝐋_O L)|_U ≅ K|_U ⊗^𝐋_{O|_U} L|_U` for all `K` and `L` in `D(O)`.

## Main definitions

* `DCAG.Cohomology.SliceDerivedTensor.sliceTensorIso`: the isomorphism
  `(M ⊗_O L)|_U ≅ M|_U ⊗_{O|_U} L|_U` for modules.
* `DCAG.Cohomology.SliceDerivedTensor.derivedTensorRestrictionNatIso`: the isomorphism on the
  derived categories, as an isomorphism of bifunctors.
* `DCAG.Cohomology.SliceDerivedTensor.derivedTensorRestrictionObjIso`: its value at two objects.

## Main results

* `DCAG.Cohomology.SliceDerivedTensor.kFlatLeft_restrictionComplex`: restriction to `C/U` preserves
  K-flatness in the first variable of the tensor product.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0E8K](https://stacks.math.columbia.edu/tag/0E8K)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules DCAG.SheafOfModules.ExtensionByZero
open DCAG.SheafOfModules.Tensor (sheafTensor)
open DCAG.DerivedTensor.RingedSite (Modules)
open DCAG.DerivedTensor.ExtensionByZero (restriction restrictionComplex)
open DCAG.SheafOfModules.TensorPower (whiskerTensorSheafIso_naturality overTensorSheafIso)

universe d u

namespace DCAG.Cohomology.SliceDerivedTensor

/-- The structure sheaf of a ringed site, as a presheaf of rings, is a sheaf. -/
theorem siteIsSheaf (X : RingedSite.{u, u, u}) :
    Presheaf.IsSheaf X.J (ringPresheaf X.O.obj) :=
  (Tensor.ringSheaf.{u, u, u} X.O).property

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `(M ⊗_O L)|_U ≅ M|_U ⊗_{O|_U} L|_U` for the restriction to the slice site
`C/U`. -/
abbrev sliceTensorIso (M L : Modules X.O) :
    (restriction X U).obj (((sheafTensor X.O).obj M).obj L) ≅
      ((sheafTensor (X.O.over U)).obj ((restriction X U).obj M)).obj
        ((restriction X U).obj L) :=
  overTensorSheafIso X.O.obj (siteIsSheaf X) U M L

/-- `sliceTensorIso` is natural in both variables. -/
private theorem sliceTensorIso_naturality {M M' L L' : Modules X.O} (f : M ⟶ M') (g : L ⟶ L') :
    (restriction X U).map (((sheafTensor X.O).map f).app L ≫
          ((sheafTensor X.O).obj M').map g) ≫
        (sliceTensorIso X U M' L').hom =
      (sliceTensorIso X U M L).hom ≫
        (((sheafTensor (X.O.over U)).map ((restriction X U).map f)).app
            ((restriction X U).obj L) ≫
          ((sheafTensor (X.O.over U)).obj ((restriction X U).obj M')).map
            ((restriction X U).map g)) :=
  whiskerTensorSheafIso_naturality (J' := X.J.over U) X.O.obj (siteIsSheaf X)
    (Over.forget U) f g

/-- `sliceTensorIso` is natural in the first variable. -/
theorem sliceTensorIso_naturality_left {M M' : Modules X.O} (f : M ⟶ M') (L : Modules X.O) :
    (restriction X U).map (((sheafTensor X.O).map f).app L) ≫
        (sliceTensorIso X U M' L).hom =
      (sliceTensorIso X U M L).hom ≫
        ((sheafTensor (X.O.over U)).map ((restriction X U).map f)).app
          ((restriction X U).obj L) := by
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
    sliceTensorIso_naturality X U f (𝟙 L)

/-- `sliceTensorIso` is natural in the second variable. -/
theorem sliceTensorIso_naturality_right (M : Modules X.O) {L L' : Modules X.O} (g : L ⟶ L') :
    (restriction X U).map (((sheafTensor X.O).obj M).map g) ≫
        (sliceTensorIso X U M L').hom =
      (sliceTensorIso X U M L).hom ≫
        ((sheafTensor (X.O.over U)).obj ((restriction X U).obj M)).map
          ((restriction X U).map g) := by
  simpa only [CategoryTheory.Functor.map_id, CategoryTheory.NatTrans.id_app,
    Category.id_comp] using
    sliceTensorIso_naturality X U (𝟙 M) g

/-- Restriction to a slice preserves the coproducts that occur in the total complex of a double
complex over `ℤ`. -/
lemma restriction_preservesAntidiagonalCoproducts (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
        {n})) (restriction X U) :=
  (DCAG.SheafOfModules.KFlatRestriction.preservesColimitsOfSize_zero_restriction X.O
    U).preservesColimitsOfShape

/-- The restriction to `C/U` of a complex of `O`-modules which is K-flat in the first variable of
`⊗_O` is K-flat in the first variable of `⊗_{O|_U}`. -/
theorem kFlatLeft_restrictionComplex (K : CochainComplex (Modules X.O) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlatLeft (sheafTensor X.O) K) :
    CochainComplex.KFlatBifunctor.KFlatLeft (sheafTensor (X.O.over U))
      ((restrictionComplex X U).obj K) :=
  DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat (X.O.over U)
    (DCAG.DerivedTensor.ExtensionByZero.kFlat_restrictionComplex X U K
      (DCAG.DerivedTensor.RingedSite.kFlat_of_kFlatLeft X.O hK))

variable [(sheafTensor X.O).Additive]
  [∀ M, ((sheafTensor X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]
  [(sheafTensor (X.O.over U)).Additive]
  [∀ M, ((sheafTensor (X.O.over U)).obj M).Additive]
  [∀ (K L : CochainComplex (Modules (X.O.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor (X.O.over U)) (ComplexShape.up ℤ)]

/-- The restriction of the tensor double complex of `K` and `L` has a total complex. -/
instance hasTotal_mapBicomplex_restriction (K L : CochainComplex (Modules X.O) ℤ) :
    HomologicalComplex₂.HasTotal
      (HomologicalComplex₂.mapBicomplex (restriction X U)
        ((((sheafTensor X.O).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L))
      (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_iso
    (Functor.mapBifunctorBicomplexIso (sheafTensor X.O) (sheafTensor (X.O.over U))
      (restriction X U) (restriction X U) (restriction X U)
      (sliceTensorIso X U) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (fun f N ↦ sliceTensorIso_naturality_left X U f N)
      (fun M {_ _} g ↦ sliceTensorIso_naturality_right X U M g) K L).symm
    (ComplexShape.up ℤ)

variable [HasDerivedCategory.{d} (Modules X.O)]
  [HasDerivedCategory.{d} (Modules (X.O.over U))]

/-- The isomorphism `(K ⊗^𝐋_O L)|_U ≅ K|_U ⊗^𝐋_{O|_U} L|_U` of bifunctors on `D(O)`, for the
restriction to the slice site `C/U`. -/
def derivedTensorRestrictionNatIso :
    CochainComplex.KFlatBifunctor.derivedTransportSource (sheafTensor X.O)
        (restriction X U) ≅
      CochainComplex.KFlatBifunctor.derivedTransportTarget (sheafTensor (X.O.over U))
        (restriction X U) (restriction X U) :=
  letI := restriction_preservesAntidiagonalCoproducts X U
  CochainComplex.KFlatBifunctor.derivedTransportIso (sheafTensor X.O)
    (sheafTensor (X.O.over U)) (restriction X U) (restriction X U) (restriction X U)
    (sliceTensorIso X U)
    (fun f L ↦ sliceTensorIso_naturality_left X U f L)
    (fun M {_ _} g ↦ sliceTensorIso_naturality_right X U M g)
    (kFlatLeft_restrictionComplex X U)
    (DCAG.DerivedTensor.ExtensionByZero.kFlat_restrictionComplex X U)

/-- The isomorphism `(K ⊗^𝐋_O L)|_U ≅ K|_U ⊗^𝐋_{O|_U} L|_U` for two objects of `D(O)`. -/
def derivedTensorRestrictionObjIso (K L : DerivedCategory (Modules X.O)) :
    (restriction X U).mapDerivedCategory.obj
        (((CochainComplex.KFlatBifunctor.derivedBifunctor (sheafTensor X.O)).obj K).obj L) ≅
      ((CochainComplex.KFlatBifunctor.derivedBifunctor
            (sheafTensor (X.O.over U))).obj
          ((restriction X U).mapDerivedCategory.obj K)).obj
        ((restriction X U).mapDerivedCategory.obj L) :=
  ((derivedTensorRestrictionNatIso X U).app K).app L

end DCAG.Cohomology.SliceDerivedTensor

end
