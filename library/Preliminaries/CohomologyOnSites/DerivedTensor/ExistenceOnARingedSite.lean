/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceOnARingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatInBothVariables
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTotalComplex
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorCommShiftTwoInstances
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTensorCommShift
import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product on a ringed site in one universe exists

The derived tensor product of sheaves of modules on a ringed site is a bifunctor on the unbounded
derived category, exact in each variable, with a natural map to the total tensor product that is an
isomorphism if one of the two complexes is K-flat.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.derivedTensorProductConstruction`: the construction, with
  the two-variable shift structure of the derived bifunctor.
* `DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct`: the derived tensor product,
  the construction made opaque with `irreducible_def` (defining equation
  `canonicalDerivedTensorProduct_def`, restated as `canonicalDerivedTensorProduct_eq`).
* `DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor`: its bifunctor.

## Implementation notes

The bifunctor is `CochainComplex.KFlatBifunctor.derivedBifunctor` at the tensor bifunctor
`DCAG.SheafOfModules.Tensor.sheafTensor`: the total tensor product `Tot(- ⊗_O -)` descends along the
localizations of the K-flat complexes, which have resolutions by
`DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso`. The comparison for a K-flat right factor is
part of this descent. The one for a K-flat left factor is the canonical map
`CochainComplex.KFlatBifunctor.toTensor`.

The objects, morphisms, rings and modules of the site live in one universe `u`. For objects in
another universe see `DCAG.SheafOfModules.canonicalDerivedTensorProduct`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace DCAG.DerivedTensor.RingedSite

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Modules R)]
variable
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

open CochainComplex.KFlatBifunctor in
/-- **The construction of the derived tensor product of sheaves of modules on a ringed site**:
the bifunctor is the descent `CochainComplex.KFlatBifunctor.derivedBifunctor` of `Tot(- ⊗_O -)`
along the two K-flat localizations, with its one-sided K-flat comparisons, its canonical map to
the ordinary total tensor product, and the two-variable shift structure obtained by descending
that of total complexes, for which it is exact in each variable and the canonical map commutes
with the shifts (`CochainComplex.KFlatBifunctor.toTensorSecond_commShift` and
`toTensorFirst_commShift`). -/
def derivedTensorProductConstruction : DerivedTensorProduct R :=
  let S := DCAG.SheafOfModules.Tensor.sheafTensor R
  have hres := exists_kFlat_quasiIso R
  { tensor := derivedBifunctor S
    comparison := fun K L _ hL => comparisonRight S K L hL
    comparison_naturality := fun f g _ _ hL hL' => comparisonRight_naturality_merged S f g hL hL'
    comparisonRight := fun K L hL => comparisonRight S K L hL
    comparisonRight_naturality := fun f g hL hL' => comparisonRight_naturality_merged S f g hL hL'
    comparisonRight_eq_comparison := fun _ _ _ _ => rfl
    comparisonLeft := fun K L hK =>
      @asIso _ _ _ _ (toTensor S hres K L)
        (isIso_toTensor_of_kFlatLeft S hres
          (kFlatLeft_of_kFlat R hK) L)
    comparisonLeft_naturality := fun f g _ _ => toTensor_naturality S hres f g
    comparisonLeft_eq_comparison := fun K _ _ hL =>
      Iso.ext (toTensor_eq_comparisonRight S hres K hL)
    toTensor := fun K L => toTensor S hres K L
    toTensor_naturality := fun f g => toTensor_naturality S hres f g
    toTensor_eq_comparisonRight := fun K _ hL => toTensor_eq_comparisonRight S hres K hL
    toTensor_eq_comparisonLeft := fun _ _ _ => rfl
    commShift₂ := inferInstance
    exact_left := fun _ => inferInstance
    exact_right := fun _ => inferInstance
    toTensor_commShift₂ := by
      let : (DCAG.SheafOfModules.Tensor.tensorComplex R).CommShift₂Int :=
        Functor.instCommShift₂IntMap₂HomologicalComplexReg _
      exact
        { commShift_app := fun K ↦ toTensorSecond_commShift _ hres (exists_kFlatLeft_quasiIso R) K
          commShift_flipApp := fun L ↦
            toTensorFirst_commShift _ hres (exists_kFlatLeft_quasiIso R) L } }

/-- The canonical derived tensor product of sheaves of modules on a ringed site, with its
natural map to the ordinary total tensor product, its K-flat comparisons, and exactness in
both variables. It is the construction `derivedTensorProductConstruction R`, made opaque with
`irreducible_def` so that definitional unfolding does not reach the construction;
`canonicalDerivedTensorProduct_def` is the defining equation. -/
@[stacks 06YU "the derived tensor product",
  sga "4½ Etat_0 6.2" "X ⊗^L Y on a site",
  sga "4 XVII 4.1.7" "(i)"]
irreducible_def canonicalDerivedTensorProduct : DerivedTensorProduct R :=
  derivedTensorProductConstruction R

/-- The canonical derived tensor product is the construction `derivedTensorProductConstruction`,
with its shift structure. -/
theorem canonicalDerivedTensorProduct_eq :
    canonicalDerivedTensorProduct R = derivedTensorProductConstruction R :=
  canonicalDerivedTensorProduct_def R

/-- The derived tensor bifunctor on the unbounded derived category of `X`. -/
abbrev derivedTensorProductFunctor := (canonicalDerivedTensorProduct R).tensor

end DCAG.DerivedTensor.RingedSite

end
