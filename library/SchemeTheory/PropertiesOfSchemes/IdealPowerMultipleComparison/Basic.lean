/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerMultipleComparison/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.IdealSmul
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap

/-!
# The two definitions of `I ^ n • F` agree

Let `I` be a quasi-coherent ideal sheaf on a scheme `X` and `F` a quasi-coherent module. The
submodule `I ^ n • F` is defined as the smallest one whose sections over every affine open `U`
contain `I(U) ^ n • Γ(F, U)` (`DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple`) and as the one
given by the compatible family of these products
(`DCAG.AlgebraicGeometry.IdealPowerSmul.idealPowSmul`).

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerComparison.idealPowerMultiple_eq_idealPowSmul`: the two agree.
* `DCAG.AlgebraicGeometry.IdealPowerComparison.obj_idealPowerMultiple_eq_top`: over an open outside
  the support of `I`, every section of `F` lies in `I ^ n • F`.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.GabberColimit
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealPowerSmul
open DCAG.LocalCohomology

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerComparison

variable {X : Scheme.{u}}

/-! ### The ideal outside its support -/

/-- On an affine open outside its support, an ideal sheaf is the unit ideal. -/
theorem ideal_eq_top_of_le_idealComplement (I : X.IdealSheafData) {V : X.Opens}
    (hV : V ≤ idealComplement I) (W : X.affineOpens) (hWV : W.1 ≤ V) :
    I.ideal W = ⊤ := by
  rw [← Ideal.span_eq (I.ideal W), ← W.2.self_le_iSup_basicOpen_iff]
  intro x hx
  have hns : x ∉ I.supportSet := hV (hWV hx)
  have hz : x ∉ X.zeroLocus (U := W.1) (I.ideal W) := fun hzero ↦
    hns ((I.mem_supportSet_iff_of_mem (show x ∈ (W : X.Opens) from hx)).2 hzero)
  simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe, not_forall] at hz
  obtain ⟨g, hgI, hgb⟩ := hz
  exact Opens.mem_iSup.mpr ⟨⟨g, hgI⟩, not_not.mp hgb⟩

/-! ### Comparison -/

/-- The smallest submodule that contains the products `I(U) ^ n • Γ(F, U)` is contained in the one
given by them. -/
theorem idealPowerMultiple_le_idealPowSmul (I : X.IdealSheafData) (n : ℕ) (F : X.Modules)
    [F.IsQuasicoherent] : idealPowerMultiple I n F ≤ idealPowSmul I n F := by
  rw [idealPowerMultiple_le_iff]
  intro U
  rw [obj_idealPowSmul I n F U]

/-- The submodule given by the products `I(U) ^ n • Γ(F, U)` is contained in the smallest one that
contains them. -/
theorem idealPowSmul_le_idealPowerMultiple (I : X.IdealSheafData) (n : ℕ) (F : X.Modules)
    [F.IsQuasicoherent] : idealPowSmul I n F ≤ idealPowerMultiple I n F := by
  intro V s hs
  refine (idealPowerMultiple I n F).isSheaf s fun x hx ↦ ?_
  obtain ⟨-, ⟨W, hWaff, rfl⟩, hxW, hWle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.unop.isOpen
  refine ⟨W, homOfLE (show W ≤ V.unop from hWle), ?_, hxW⟩
  exact le_idealPowerMultiple_obj I n F ⟨W, hWaff⟩ (hs ⟨W, hWaff⟩ hWle)

/-- The two definitions of `I ^ n • F` agree for quasi-coherent `F`. -/
theorem idealPowerMultiple_eq_idealPowSmul (I : X.IdealSheafData) (n : ℕ) (F : X.Modules)
    [F.IsQuasicoherent] : idealPowerMultiple I n F = idealPowSmul I n F :=
  le_antisymm (idealPowerMultiple_le_idealPowSmul I n F)
    (idealPowSmul_le_idealPowerMultiple I n F)

/-! ### Sections outside the support -/

/-- Over an open outside the support of `I`, the sections of `I ^ n • F` are all sections of `F`. -/
theorem obj_idealPowerMultiple_eq_top (I : X.IdealSheafData) (n : ℕ) (F : X.Modules)
    [F.IsQuasicoherent] {V : X.Opens} (hV : V ≤ idealComplement I) :
    (idealPowerMultiple I n F).toSubmodule.obj (op V) = ⊤ := by
  rw [idealPowerMultiple_eq_idealPowSmul I n F]
  exact localSections_idealPowFamily_eq_top I n F
    fun W hWV ↦ ideal_eq_top_of_le_idealComplement I hV W hWV

/-- A section of `F` over an open outside the support of `I` lies in `I ^ n • F`. -/
theorem mem_idealPowerMultiple (I : X.IdealSheafData) (n : ℕ) (F : X.Modules)
    [F.IsQuasicoherent] {V : X.Opens} (hV : V ≤ idealComplement I)
    (s : F.val.obj (op V)) :
    s ∈ (idealPowerMultiple I n F).toSubmodule.obj (op V) := by
  rw [obj_idealPowerMultiple_eq_top I n F hV]
  exact Submodule.mem_top

end DCAG.AlgebraicGeometry.IdealPowerComparison
