/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohomologyHypercohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingComplexLowerVanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SingleQuasiCoherent
public import SchemeTheory.CohomologyOfSchemes.CohomologyZeroLinear.Basic
public import SchemeTheory.CohomologyOfSchemes.ExtFromStructureSheaf
import Preliminaries.Tags.StacksAttribute

/-!
# Serre duality for the dualizing sheaf of a proper curve

Let `k` be a field and `f : X ⟶ Spec k` a proper morphism with `X` of topological Krull dimension
at most one — the hypotheses of Situation [Stacks, Tag 0B5D]. The dualizing *complex* of
[Stacks, Tag 0BS2] is `ω_X^• = f^×(𝒪_{Spec k})` and the dualizing *sheaf* is its degree `-1`
cohomology sheaf

  `ω_X = H^{-1}(ω_X^•)`.

For a quasi-coherent `ℱ` with no global sections, `Ext^1_{𝒪_X}(ℱ, ω_X) = 0`.

## Main definitions

* `DCAG.Duality.dualizingModuleOverField`: the cohomology sheaf `H^{-m}(ω_X^•)`.
* `DCAG.Duality.dualizingSheafOverField`: the dualizing sheaf `ω_X = H^{-1}(ω_X^•)`.
* `DCAG.Duality.truncLEIsoSingleHomology`: `τ^{≤ n}(ω_X^•) ≅ H^n(ω_X^•)[-n]` for a dualizing
  complex with no cohomology below degree `n`, and
  `DCAG.Duality.singleShiftIsoTruncLEHomology` the same read with the shift on the left.

## Implementation notes

The objects of `AlgebraicGeometry.quasiCoherentDerivedCategory X` must be named with their
`X.Modules` ascription: a `_` in their position is read at `SheafOfModules X.ringCatSheaf`, where
the `HasDerivedCategory` instance is not found.

Everything up to `subsingleton_zExt_one_dualizingSheafOverField` is at the locally small
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, the model instance search picks for
`X.Modules`; `subsingleton_cohomologyOverField_of_subsingleton_zExt` crosses to
`CategoryTheory.HasDerivedCategory.standard`, where the comparison with sheaf cohomology is stated.

## References

* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
* [Stacks Project, Tag 0BS3](https://stacks.math.columbia.edu/tag/0BS3)
* [Stacks Project, Tag 0BS4](https://stacks.math.columbia.edu/tag/0BS4)
* [Stacks Project, Tag 0B5D](https://stacks.math.columbia.edu/tag/0B5D)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  CategoryTheory.Triangulated

universe u

namespace DCAG.Duality

/-! ### The dualizing sheaf -/

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]

/-- **The cohomology sheaf `H^{-m}(f^×(𝒪_{Spec k}))` of the dualizing complex.** For
`m = dim(X)` this is the *dualizing module* `ω_X` of [Stacks, Tag 0AWI] in the case where the
base is a field, and for `m = 1` it is the dualizing sheaf of a curve,
`DCAG.Duality.dualizingSheafOverField`. -/
def dualizingModuleOverField (m : ℤ) : X.Modules :=
  (DerivedCategory.homologyFunctor X.Modules (-m)).obj (dualizingComplexOverField f).obj

/-- **The dualizing sheaf `ω_X = H^{-1}(f^×(𝒪_{Spec k}))`** of [Stacks, Tag 0BS2]: the degree
`-1` cohomology sheaf of the dualizing complex `DCAG.Duality.dualizingComplexOverField`. -/
def dualizingSheafOverField : X.Modules :=
  dualizingModuleOverField f 1

/-- In degree `-dim(X)`, `dualizingModuleOverField` is the base's relative dualizing module
`DCAG.Duality.relativeDualizingModule` of [Stacks, Tag 0AWI] for `ω_{Spec k}^• = 𝒪_{Spec k}[0]`.
-/
theorem dualizingModuleOverField_dim_eq_relativeDualizingModule :
    dualizingModuleOverField f (ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ) =
      relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) :=
  rfl

/-- **For a curve, `ω_X` is the relative dualizing module of [Stacks, Tag 0AWI]**: when `X` has
dimension one, the dualizing sheaf `H^{-1}(ω_X^•)` of [Stacks, Tag 0BS2] is
`DCAG.Duality.relativeDualizingModule` over `𝒪_{Spec k}[0]`. -/
theorem dualizingSheafOverField_eq_relativeDualizingModule (hX : topologicalKrullDim X = 1) :
    dualizingSheafOverField f =
      relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) := by
  rw [← dualizingModuleOverField_dim_eq_relativeDualizingModule, hX]
  rfl

/-- **`τ^{≤ n}(ω_X^•) ≅ H^n(ω_X^•)[-n]`**: if the dualizing complex has no cohomology below
degree `n`, its truncation below degree `n+1` is the cohomology sheaf `H^n(ω_X^•)` placed in
degree `n`. -/
def truncLEIsoSingleHomology (n : ℤ) (hge : (dualizingComplexOverField f).obj.IsGE n) :
    (DerivedCategory.TStructure.t.truncLE n).obj (dualizingComplexOverField f).obj ≅
      (DerivedCategory.singleFunctor X.Modules n).obj
        ((DerivedCategory.homologyFunctor X.Modules n).obj
          (dualizingComplexOverField f).obj) := by
  have hY := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((DerivedCategory.TStructure.t.truncLE n).obj (dualizingComplexOverField f).obj) n
  set Y := hY.choose with hYdef
  have e := hY.choose_spec.some
  have hiso : IsIso ((DerivedCategory.homologyFunctor X.Modules n).map
      ((DerivedCategory.TStructure.t.truncLEι n).app (dualizingComplexOverField f).obj)) :=
    DCAG.DerivedTruncation.isIso_homologyMap_truncLEι
      (dualizingComplexOverField f).obj n n le_rfl
  refine e ≪≫ (DerivedCategory.singleFunctor X.Modules n).mapIso
    (((DerivedCategory.homologyFunctor X.Modules n).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules n).app Y).symm ≪≫
      @asIso _ _ _ _ _ hiso)

/-- **`H^{-m}(ω_X^•)[0]⟦m⟧ ≅ τ^{≤ -m}(ω_X^•)`**, the isomorphism of
`DCAG.Duality.truncLEIsoSingleHomology` read with the shift on the left. -/
def singleShiftIsoTruncLEHomology (m : ℤ)
    (hge : (dualizingComplexOverField f).obj.IsGE (-m)) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj (dualizingModuleOverField f m))⟦m⟧ ≅
      (DerivedCategory.TStructure.t.truncLE (-m)).obj (dualizingComplexOverField f).obj :=
  ((DerivedCategory.singleFunctors X.Modules).shiftIso m (-m) 0 (by ring)).app
      (dualizingModuleOverField f m) ≪≫
    (truncLEIsoSingleHomology f (-m) hge).symm

/-- **`ω_X[0]⟦1⟧ ≅ τ^{≤ -1}(ω_X^•)`**, the isomorphism of `truncLEIsoSingleDualizingSheaf` read
with the shift on the left. -/
def singleShiftOneIsoTruncLE (hdim : topologicalKrullDim X ≤ (1 : WithBot ℕ∞)) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj (dualizingSheafOverField f))⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.TStructure.t.truncLE (-1)).obj (dualizingComplexOverField f).obj :=
  singleShiftIsoTruncLEHomology f 1 (isGE_dualizingComplexOverField f hdim)

end DCAG.Duality

end
