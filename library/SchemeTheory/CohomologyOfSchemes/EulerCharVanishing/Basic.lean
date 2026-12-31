/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.CoveringNumber
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Vanishing of cohomology above the number of affine opens of a covering

Let `X` be a scheme with affine diagonal which is covered by `t` affine opens.  The cohomology of a
quasi-coherent module on `X` vanishes in the degrees `≥ t`.

## Main results

* `DCAG.Cohomology.FiniteCover.isZero_Hgroup_of_finite_affine_cover`: this statement.
* `AlgebraicGeometry.exists_isZero_cohomologyOverField_of_isProper`: for `X` proper over a field,
  there is a degree above which the cohomology of every quasi-coherent module vanishes.
* `AlgebraicGeometry.eulerCharacteristic_add_of_shortExact_of_finiteDimensional`: the Euler
  characteristic is additive in short exact sequences of coherent modules with finite-dimensional
  cohomology.

## References

* [Stacks Project, Tag 01XI](https://stacks.math.columbia.edu/tag/01XI)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry

universe u

namespace DCAG.Cohomology.FiniteCover

variable (X : Scheme.{u})

/-! ### The comparison between the two spellings of sheaf cohomology -/

/-- The right derived functor of the sections over `U` vanishes at the abelian sheaf of a module `F`
if and only if the cohomology group of `F` over `U` does. -/
private theorem isZero_rightDerived_iff_isZero_Hgroup (F : X.Modules) (U : X.Opens) (n : ℕ) :
    IsZero ((((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (op U)).rightDerived n).obj ((SheafOfModules.toSheaf X.ringCatSheaf).obj F)) ↔
      IsZero (Hgroup X.ringCatSheaf U n F) := by
  obtain ⟨-, -, hopen⟩ := ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying
    (Opens.grothendieckTopology X) X.ringCatSheaf
  obtain ⟨eU, -⟩ := hopen U
  exact ((eU n).app F).isZero_iff.symm

/-! ### Vanishing above the size of a finite affine cover -/

/-- **Stacks 01XI.** On a scheme with affine diagonal which is covered by `t` affine opens, the
cohomology of a quasi-coherent module vanishes in the degrees `≥ t`. -/
@[stacks 01XI "finite-cover form"]
theorem isZero_Hgroup_of_finite_affine_cover
    [IsAffineHom (pullback.diagonal (terminal.from X))] (F : X.Modules) [F.IsQuasicoherent]
    {t : ℕ} (U : Fin t → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (W : X.Opens)
    (hcover : ⨆ i, U i = W) (n : ℕ) (hn : t ≤ n) :
    IsZero (Hgroup X.ringCatSheaf W n F) :=
  AffineCover.isZero_hgroup_of_infClosed_cover IsAffineOpen (fun _ _ hV hW => hV.inf hW)
    (fun _ h => h) U hU W hcover F n hn

end DCAG.Cohomology.FiniteCover

namespace AlgebraicGeometry

open DCAG.Cohomology

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The vanishing input of the Euler characteristic -/

/-- If the cohomology group of a module on a scheme over a field vanishes, then so does the
cohomology as a vector space. -/
theorem isZero_cohomologyOverField_of_isZero_Hgroup (F : X.Modules) (n : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ n F)) : IsZero (cohomologyOverField k f F n) := by
  have hderived :=
    (FiniteCover.isZero_rightDerived_iff_isZero_Hgroup X F ⊤ n).2 h
  have hforget : IsZero ((forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens))))
      AddCommGrpCat.{u}).obj
      (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).obj F)) :=
    IsZero.of_iso hderived
      ((ModuleComparison.rightDerivedSectionsForgetIso X.ringCatSheaf ⊤ n).app F)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact AddCommGrpCat.subsingleton_of_isZero hforget

/-- For a scheme proper over a field there is a degree from which on the cohomology of every
quasi-coherent module vanishes. -/
theorem exists_isZero_cohomologyOverField_of_isProper [IsProper f] :
    ∃ N : ℕ, ∀ F : X.Modules, F.IsQuasicoherent →
      ∀ n : ℕ, N ≤ n → IsZero (cohomologyOverField k f F n) := by
  have : CompactSpace X := (AlgebraicGeometry.quasiCompact_iff_compactSpace f).mp inferInstance
  have hsep : IsSeparated (terminal.from X) := by
    have : IsSeparated (f ≫ terminal.from (Spec (.of k))) := inferInstance
    simpa using this
  have : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  obtain ⟨t, U, hU, hcover⟩ :=
    exists_fin_affine_cover_of_isCompact (⊤ : X.Opens) isCompact_univ
  exact ⟨t, fun F _ n hn => isZero_cohomologyOverField_of_isZero_Hgroup k f F n
    (FiniteCover.isZero_Hgroup_of_finite_affine_cover X F U hU ⊤ hcover n hn)⟩

/-! ### Tag 08AA modulo finite dimensionality -/

/-- **Stacks 08AA.** Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of coherent modules on a
scheme proper over a field.  If the cohomology of `ℱ₁` and `ℱ₃` is finite-dimensional, then `χ(X,
ℱ₂) = χ(X, ℱ₁) + χ(X, ℱ₃)`. -/
@[ega "III 2.5.2" "special case"]
theorem eulerCharacteristic_add_of_shortExact_of_finiteDimensional [IsProper f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent]
    (hfin₁ : ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₁ n))
    (hfin₃ : ∀ n, FiniteDimensional k (cohomologyOverField k f S.X₃ n)) :
    eulerCharacteristic k f S.X₂ =
      eulerCharacteristic k f S.X₁ + eulerCharacteristic k f S.X₃ := by
  obtain ⟨N, hN⟩ := exists_isZero_cohomologyOverField_of_isProper k f
  exact eulerCharacteristic_add_of_shortExact_of_outer k f hS N
    (fun n _ => hfin₁ n) (fun n _ => hfin₃ n)
    (fun n hn => hN S.X₁ (SheafOfModules.isQuasicoherent_of_isCoherent S.X₁) n hn)
    (fun n hn => hN S.X₃ (SheafOfModules.isQuasicoherent_of_isCoherent S.X₃) n hn)

end AlgebraicGeometry

end
