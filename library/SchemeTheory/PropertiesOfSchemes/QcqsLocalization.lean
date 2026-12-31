/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QcqsLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Data.Fintype.Order
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

/-!
# Sections of quasi-coherent modules over basic opens of quasi-compact opens

Let `M` be a quasi-coherent module on a scheme `X`, `U` a quasi-compact open and `f : Γ(X, U)`.

## Main results

* `DCAG.AlgebraicGeometry.QcqsLocalization.exists_pow_smul_eq_of_res_eq_of_isCompact`: two sections
  of `M` over `U` that agree on the basic open of `f` agree after multiplication by a power of `f`.
* `DCAG.AlgebraicGeometry.QcqsLocalization.exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact`: a
  section of `M` over `U` that is zero on the basic open of `f` is annihilated by a power of `f`.
* `DCAG.AlgebraicGeometry.QcqsLocalization.exists_eq_pow_smul_of_isAffineOpen`: if `U` is affine,
  then every section over the basic open of `f` extends to `U` after multiplication by a power of
  `f`.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7) for the
  structure sheaf
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.QcqsLocalization

variable {X : Scheme.{u}}

/-- Restricting a section of a module twice is restricting it once. -/
theorem map_map (M : X.Modules) {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (h₃ : W ≤ U)
    (z : Γ(M, U)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op z) =
      M.presheaf.map (homOfLE h₃).op z := by
  exact (M.presheaf.map_comp_apply _ _ z).symm

/-- Restricting a section of the structure sheaf twice is restricting it once. -/
theorem presheaf_map_map {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (h₃ : W ≤ U) (z : Γ(X, U)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op z) =
      X.presheaf.map (homOfLE h₃).op z := by
  exact (X.presheaf.map_comp_apply _ _ z).symm

/-- Let `U` be an affine open and `f : Γ(X, U)`. Every section of a quasi-coherent module over the
basic open of `f` is, after multiplication by a power of `f`, the restriction of a section over `U`.
-/
theorem exists_eq_pow_smul_of_isAffineOpen (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) {W : X.Opens} (hW : W = X.basicOpen f) (hWU : W ≤ U)
    (x : Γ(M, W)) :
    ∃ (n : ℕ) (y : Γ(M, U)), M.presheaf.map (homOfLE hWU).op y =
      (X.presheaf.map (homOfLE hWU).op f) ^ n • x := by
  let := moduleOfLE M hWU
  have := isLocalizedModule_restrictₗ M hU f hW hWU
  obtain ⟨n, y, e⟩ :=
    IsLocalizedModule.Away.surj (f := restrictₗ M hWU) (r := f) x
  refine ⟨n, y, ?_⟩
  have e' : X.presheaf.map (homOfLE hWU).op (f ^ n) • x =
      M.presheaf.map (homOfLE hWU).op y := e
  rw [← e', map_pow]

/-- Let `U` be an affine open and `f : Γ(X, U)`. Two sections of a quasi-coherent module over `U`
that agree on the basic open of `f` agree after multiplication by a power of `f`. -/
theorem exists_pow_smul_eq_of_res_eq_of_isAffineOpen (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) {W : X.Opens} (hW : W = X.basicOpen f)
    (hWU : W ≤ U) (z₁ z₂ : Γ(M, U))
    (H : M.presheaf.map (homOfLE hWU).op z₁ = M.presheaf.map (homOfLE hWU).op z₂) :
    ∃ n : ℕ, f ^ n • z₁ = f ^ n • z₂ := by
  let := moduleOfLE M hWU
  have := isLocalizedModule_restrictₗ M hU f hW hWU
  exact IsLocalizedModule.Away.exists_of_eq (f := restrictₗ M hWU) f H

/-- A quasi-compact open is the union of finitely many affine opens. -/
private theorem exists_finite_affine_cover {U : X.Opens} (hU : IsCompact U.1) :
    ∃ (s : Set X.affineOpens) (_ : Fintype s), (∀ i : s, (i : X.Opens) ≤ U) ∧
      U = iSup fun i : s ↦ (i : X.Opens) := by
  obtain ⟨s, hsfin, hcov⟩ :=
    isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp ⟨hU, U.2⟩
  replace hcov : U = iSup fun i : s ↦ (i : X.Opens) := by ext1; simpa using hcov
  refine ⟨s, hsfin.fintype, fun i ↦ ?_, hcov⟩
  rw [hcov]; exact le_iSup (fun i : s ↦ (i : X.Opens)) i

/-- Let `U` be a quasi-compact open and `f : Γ(X, U)`. Two sections of a quasi-coherent module over
`U` that agree on the basic open of `f` agree after multiplication by a power of `f`. -/
theorem exists_pow_smul_eq_of_res_eq_of_isCompact (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsCompact U.1) (f : Γ(X, U)) {W : X.Opens} (hW : W = X.basicOpen f)
    (hWU : W ≤ U) (z₁ z₂ : Γ(M, U))
    (H : M.presheaf.map (homOfLE hWU).op z₁ = M.presheaf.map (homOfLE hWU).op z₂) :
    ∃ n : ℕ, f ^ n • z₁ = f ^ n • z₂ := by
  subst hW
  obtain ⟨s, _, hle, hcov⟩ := exists_finite_affine_cover hU
  have hPV : ∀ i : s, (i : X.Opens) ⊓ X.basicOpen f ≤ (i : X.Opens) := fun _ ↦ inf_le_left
  have hPb : ∀ i : s, (i : X.Opens) ⊓ X.basicOpen f ≤ X.basicOpen f := fun _ ↦ inf_le_right
  have hPU : ∀ i : s, (i : X.Opens) ⊓ X.basicOpen f ≤ U := fun i ↦ inf_le_left.trans (hle i)
  have key : ∀ i : s, ∃ k : ℕ,
      (X.presheaf.map (homOfLE (hle i)).op f) ^ k •
          M.presheaf.map (homOfLE (hle i)).op z₁ =
        (X.presheaf.map (homOfLE (hle i)).op f) ^ k •
          M.presheaf.map (homOfLE (hle i)).op z₂ := by
    intro i
    refine exists_pow_smul_eq_of_res_eq_of_isAffineOpen M i.1.2
      (X.presheaf.map (homOfLE (hle i)).op f)
      ((X.basicOpen_res f (homOfLE (hle i)).op).symm) (hPV i) _ _ ?_
    rw [map_map M (hPV i) (hle i) (hPU i) z₁, map_map M (hPV i) (hle i) (hPU i) z₂,
      ← map_map M (hPb i) hWU (hPU i) z₁, ← map_map M (hPb i) hWU (hPU i) z₂, H]
  choose k hk using key
  obtain ⟨K, hK⟩ := Finite.exists_le k
  have hloc : ∀ i : s, M.presheaf.map (homOfLE (hle i)).op (f ^ K • z₁) =
      M.presheaf.map (homOfLE (hle i)).op (f ^ K • z₂) := by
    intro i
    rw [M.map_smul, M.map_smul, map_pow, ← Nat.sub_add_cancel (hK i), pow_add, mul_smul,
      mul_smul, hk i]
  refine ⟨K, ?_⟩
  subst hcov
  exact TopCat.Sheaf.eq_of_locally_eq (F := ⟨M.presheaf, M.isSheaf⟩)
    (fun i : s ↦ (i : X.Opens)) _ _ hloc

/-- Let `U` be a quasi-compact open and `f : Γ(X, U)`. A section of a quasi-coherent module over `U`
that is zero on the basic open of `f` is annihilated by a power of `f`. -/
theorem exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsCompact U.1) (f : Γ(X, U)) {W : X.Opens} (hW : W = X.basicOpen f)
    (hWU : W ≤ U) (z : Γ(M, U)) (H : M.presheaf.map (homOfLE hWU).op z = 0) :
    ∃ n : ℕ, f ^ n • z = 0 := by
  have H' : M.presheaf.map (homOfLE hWU).op z = M.presheaf.map (homOfLE hWU).op 0 := by
    rw [map_zero]; exact H
  obtain ⟨n, e⟩ := exists_pow_smul_eq_of_res_eq_of_isCompact M hU f hW hWU z 0 H'
  exact ⟨n, by simpa using e⟩

end DCAG.AlgebraicGeometry.QcqsLocalization
