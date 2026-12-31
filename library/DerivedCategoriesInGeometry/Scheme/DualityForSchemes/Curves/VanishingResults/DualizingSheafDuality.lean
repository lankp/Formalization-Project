/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafDuality.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohomologyHypercohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingComplexLowerVanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SingleQuasiCoherent
public import SchemeTheory.CohomologyOfSchemes.ExtFromStructureSheaf

/-!
# Serre duality for the dualizing sheaf of a proper curve

Let `f : X ⟶ Spec k` be a proper morphism to the spectrum of a field with `X` of dimension at most
one. The dualizing sheaf is `ω_X = H^{-1}(ω_X^•)` for the dualizing complex
`ω_X^• = f^×(𝒪_{Spec k})` ([Stacks, Tag 0BS2]). For a quasi-coherent `ℱ` without global sections,
`Ext^1_{𝒪_X}(ℱ, ω_X) = 0`.

## Main definitions

* `DCAG.Duality.dualizingModuleOverField`: the cohomology sheaf `H^{-m}(ω_X^•)`.
* `DCAG.Duality.dualizingSheafOverField`: the dualizing sheaf `ω_X = H^{-1}(ω_X^•)`.
* `DCAG.Duality.truncLEIsoSingleHomology`: `τ^{≤ n}(ω_X^•) ≅ H^n(ω_X^•)[-n]` for a dualizing
  complex with no cohomology below degree `n`, and `DCAG.Duality.singleShiftIsoTruncLEHomology` the
  same read with the shift on the left.

## References

* [Stacks Project, Tag 0AWI](https://stacks.math.columbia.edu/tag/0AWI)
* [Stacks Project, Tag 0B5D](https://stacks.math.columbia.edu/tag/0B5D)
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  CategoryTheory.Triangulated

universe u

namespace DCAG.Duality

/-! ### The dualizing sheaf -/

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]

/-- The cohomology sheaf `H^{-m}(f^×(𝒪_{Spec k}))` of the dualizing complex. For `m = dim(X)` it is
the dualizing module of [Stacks, Tag 0AWI]. -/
def dualizingModuleOverField (m : ℤ) : X.Modules :=
  (DerivedCategory.homologyFunctor X.Modules (-m)).obj (dualizingComplexOverField f).obj

/-- The dualizing sheaf `ω_X = H^{-1}(f^×(𝒪_{Spec k}))` of [Stacks, Tag 0BS2]: the degree `-1`
cohomology sheaf of the dualizing complex `DCAG.Duality.dualizingComplexOverField`. -/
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

/-- For a curve, `ω_X` is the relative dualizing module of [Stacks, Tag 0AWI]: when `X` has
dimension one, the dualizing sheaf `H^{-1}(ω_X^•)` of [Stacks, Tag 0BS2] is
`DCAG.Duality.relativeDualizingModule` over `𝒪_{Spec k}[0]`. -/
theorem dualizingSheafOverField_eq_relativeDualizingModule (hX : topologicalKrullDim X = 1) :
    dualizingSheafOverField f =
      relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) := by
  have h := dualizingModuleOverField_dim_eq_relativeDualizingModule f
  rw [hX] at h
  exact h

/-- `τ^{≤ n}(ω_X^•) ≅ H^n(ω_X^•)[-n]`: if the dualizing complex has no cohomology below degree `n`,
its truncation below degree `n+1` is the cohomology sheaf `H^n(ω_X^•)` placed in degree `n`. -/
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
    DerivedCategory.isIso_homologyMap_truncLEι_app n n le_rfl
      (dualizingComplexOverField f).obj
  refine e ≪≫ (DerivedCategory.singleFunctor X.Modules n).mapIso
    (((DerivedCategory.homologyFunctor X.Modules n).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules n).app Y).symm ≪≫
      @asIso _ _ _ _ _ hiso)

/-- `H^{-m}(ω_X^•)[0]⟦m⟧ ≅ τ^{≤ -m}(ω_X^•)`, the isomorphism of
`DCAG.Duality.truncLEIsoSingleHomology` read with the shift on the left. -/
def singleShiftIsoTruncLEHomology (m : ℤ)
    (hge : (dualizingComplexOverField f).obj.IsGE (-m)) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj (dualizingModuleOverField f m))⟦m⟧ ≅
      (DerivedCategory.TStructure.t.truncLE (-m)).obj (dualizingComplexOverField f).obj :=
  ((DerivedCategory.singleFunctors X.Modules).shiftIso m (-m) 0 (by ring)).app
      (dualizingModuleOverField f m) ≪≫
    (truncLEIsoSingleHomology f (-m) hge).symm

/-- `ω_X[0]⟦1⟧ ≅ τ^{≤ -1}(ω_X^•)`, the isomorphism of `truncLEIsoSingleDualizingSheaf` read with the
shift on the left. -/
def singleShiftOneIsoTruncLE (hdim : topologicalKrullDim X ≤ (1 : WithBot ℕ∞)) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj (dualizingSheafOverField f))⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.TStructure.t.truncLE (-1)).obj (dualizingComplexOverField f).obj :=
  singleShiftIsoTruncLEHomology f 1 (isGE_dualizingComplexOverField f hdim)

end DCAG.Duality
