/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QcqsLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Data.Fintype.Order
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

/-!
# The Qcqs lemma for quasi-coherent modules

Let `X` be a scheme, let `M` be a quasi-coherent `𝒪_X`-module and let `S` be a **quasi-compact
and quasi-separated** open of `X`. For `a : Γ(X, S)` this file proves that the sections of `M`
over the basic open `X.basicOpen a` are the localization of `Γ(M, S)` away from `a`.

This is the module-valued analogue of `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs`, the
*Qcqs lemma* for the structure sheaf, and it generalizes
`DCAG.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ`, which is the
case of an affine `S`.

## Main results

* `exists_pow_smul_eq_of_res_eq_of_isCompact`: injectivity up to a power of `a`. For `S` merely
  quasi-compact, two sections of `M` over `S` agreeing on `X.basicOpen a` agree after
  multiplication by a power of `a`.
* `exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact` and
  `exists_pow_smul_eq_of_res_basicOpen_eq_of_isCompact`: the module-valued analogues of Mathlib's
  `AlgebraicGeometry.exists_of_res_zero_of_qcqs` and
  `AlgebraicGeometry.exists_of_res_eq_of_qcqs`. Unlike Mathlib's, these need only
  quasi-compactness.

## Implementation notes

The statements below spell restriction of sections as `M.presheaf.map (homOfLE h).op` rather
than using the `x |_ V` notation, because the `≤` proofs occurring here are not the ones that
`restrict_tac` produces and the lemmas are consumed by `rw`. The intended reading of, say,
`exists_eq_pow_smul_of_isCompact_of_isQuasiSeparated` is
`y |_ X.basicOpen f = (f |_ X.basicOpen f) ^ n • x`.

The module structure on `Γ(M, V)` over `Γ(X, U)` for `V ≤ U` is the one supplied by
`DCAG.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE`; as explained there it has to be
provided by hand, so it appears as a `letI` in the statement of the main result.

Unlike Mathlib's structure-sheaf proof, which runs an induction over compact opens
(`AlgebraicGeometry.compact_open_induction_on`), the argument here is a single finite-cover
argument: choose a finite affine cover `Vᵢ` of `S`, solve the problem on each `Vᵢ` with the
affine case `isLocalizedModule_restrictₗ`, make the exponents uniform, and glue. The pairwise
intersections `Vᵢ ⊓ Vⱼ` are quasi-compact because `S` is quasi-separated, which is exactly what
is needed to compare the local solutions via `exists_pow_smul_eq_of_res_eq_of_isCompact` (that
lemma needs quasi-compactness only).

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7) (the structure-sheaf
  statement; this file proves a module-valued generalisation of it)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.QcqsLocalization

variable {X : Scheme.{u}}

/-- The sheaf of abelian groups underlying an `𝒪_X`-module. -/
noncomputable def abSheaf (M : X.Modules) : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩

/-- Restriction of sections of an `𝒪_X`-module along `W ≤ V ≤ U` factors through `V`. -/
theorem map_map (M : X.Modules) {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (h₃ : W ≤ U)
    (z : Γ(M, U)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op z) =
      M.presheaf.map (homOfLE h₃).op z := by
  rw [← Functor.map_comp_apply]
  rfl

/-- Restriction of sections of the structure sheaf along `W ≤ V ≤ U` factors through `V`. -/
theorem presheaf_map_map {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (h₃ : W ≤ U) (z : Γ(X, U)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op z) =
      X.presheaf.map (homOfLE h₃).op z := by
  rw [← Functor.map_comp_apply]
  rfl

/-- **Affine case, surjectivity.** For `U` an affine open, `f : Γ(X, U)` and `W = X.basicOpen f`,
every section of a quasi-coherent `M` over `W` becomes the restriction of a section over `U`
after multiplication by a power of `f`. -/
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

/-- **Affine case, injectivity.** For `U` an affine open, `f : Γ(X, U)` and `W = X.basicOpen f`,
two sections of a quasi-coherent `M` over `U` that agree over `W` agree after multiplication by
a power of `f`. -/
theorem exists_pow_smul_eq_of_res_eq_of_isAffineOpen (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) {W : X.Opens} (hW : W = X.basicOpen f)
    (hWU : W ≤ U) (z₁ z₂ : Γ(M, U))
    (H : M.presheaf.map (homOfLE hWU).op z₁ = M.presheaf.map (homOfLE hWU).op z₂) :
    ∃ n : ℕ, f ^ n • z₁ = f ^ n • z₂ := by
  let := moduleOfLE M hWU
  have := isLocalizedModule_restrictₗ M hU f hW hWU
  exact IsLocalizedModule.Away.exists_of_eq (f := restrictₗ M hWU) f H

/-- A quasi-compact open is the supremum of finitely many affine opens contained in it. -/
private theorem exists_finite_affine_cover {U : X.Opens} (hU : IsCompact U.1) :
    ∃ (s : Set X.affineOpens) (_ : Fintype s), (∀ i : s, (i : X.Opens) ≤ U) ∧
      U = iSup fun i : s ↦ (i : X.Opens) := by
  obtain ⟨s, hsfin, hcov⟩ :=
    isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp ⟨hU, U.2⟩
  replace hcov : U = iSup fun i : s ↦ (i : X.Opens) := by ext1; simpa using hcov
  refine ⟨s, hsfin.fintype, fun i ↦ ?_, hcov⟩
  rw [hcov]; exact le_iSup (fun i : s ↦ (i : X.Opens)) i

/-- **Injectivity over a quasi-compact open.** Two sections of a quasi-coherent `M` over a
quasi-compact open `U` that agree over `W = X.basicOpen f` agree after multiplication by a power
of `f`. This is the module-valued analogue of
`AlgebraicGeometry.exists_of_res_eq_of_qcqs`; note that quasi-separatedness is not needed. -/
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
  exact TopCat.Sheaf.eq_of_locally_eq (F := abSheaf M) (fun i : s ↦ (i : X.Opens)) _ _ hloc

/-- **Vanishing over a quasi-compact open.** A section of a quasi-coherent `M` over a
quasi-compact open `U` that vanishes over `W = X.basicOpen f` is annihilated by a power of `f`.
This is the module-valued analogue of `AlgebraicGeometry.exists_of_res_zero_of_qcqs`. -/
theorem exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsCompact U.1) (f : Γ(X, U)) {W : X.Opens} (hW : W = X.basicOpen f)
    (hWU : W ≤ U) (z : Γ(M, U)) (H : M.presheaf.map (homOfLE hWU).op z = 0) :
    ∃ n : ℕ, f ^ n • z = 0 := by
  have H' : M.presheaf.map (homOfLE hWU).op z = M.presheaf.map (homOfLE hWU).op 0 := by
    rw [map_zero]; exact H
  obtain ⟨n, e⟩ := exists_pow_smul_eq_of_res_eq_of_isCompact M hU f hW hWU z 0 H'
  exact ⟨n, by simpa using e⟩

end DCAG.AlgebraicGeometry.QcqsLocalization

end
