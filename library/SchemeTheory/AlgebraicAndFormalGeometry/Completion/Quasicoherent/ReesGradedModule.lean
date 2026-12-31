/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/ReesGradedModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.Divisors.ReesAlgebraModule
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple

/-!
# The parts of the module `⨁ I ^ n F` over the Rees algebra

## References

* [Stacks Project, Tag 02O9](https://stacks.math.columbia.edu/tag/02O9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Algebraization

namespace DCAG.Blowup

universe u

attribute [local instance] DCAG.Algebraization.sectionsModuleΓSheaf
  DCAG.Algebraization.sectionsModuleΓ
  AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

/-- The part of degree `n` of the module over the Rees algebra of `I` that `F` defines is `I ^ n F`.
-/
lemma reesMultiple_natCast_eq_idealPowerMultiple {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (F : X.Modules) :
    reesMultiple I (n : ℤ) F = idealPowerMultiple I n F := by
  refine le_antisymm ?_ ?_
  · refine (reesMultiple_le_iff I (n : ℤ) F _).2 fun U r m ↦ ?_
    refine mem_submodule_of_affine _ U _ ?_
    intro V hiV
    have hle : V.1 ≤ U := leOfHom hiV
    have hmem : reesPieceAmbient I (n : ℤ) V.1
        (DCAG.restr (reesPiece I (n : ℤ)).val (homOfLE hle).op r) ∈ I.ideal V ^ n := by
      simpa using reesPieceAmbient_mem_affine I (n : ℤ) (Int.natCast_nonneg n) V
        (DCAG.restr (reesPiece I (n : ℤ)).val (homOfLE hle).op r)
    have hres : DCAG.restr F.val (homOfLE hle).op (reesPieceAmbient I (n : ℤ) U r • m) =
        reesPieceAmbient I (n : ℤ) V.1
          (DCAG.restr (reesPiece I (n : ℤ)).val (homOfLE hle).op r) •
          DCAG.restr F.val (homOfLE hle).op m :=
      (restr_smul_gamma (F := F) hle (reesPieceAmbient I (n : ℤ) U r) m).trans
        (congrArg (fun a : Γ(X, V.1) ↦ a • DCAG.restr F.val (homOfLE hle).op m)
          (reesPieceAmbient_restr I (n : ℤ) hle r).symm)
    have hfin := (idealPowerMultiple_le_iff I n F _).mp le_rfl V (Submodule.smul_mem_smul hmem
      (Submodule.mem_top (x := DCAG.restr F.val (homOfLE hle).op m)))
    rw [Subsingleton.elim hiV (homOfLE hle)]
    change DCAG.restr F.val (homOfLE hle).op (reesPieceAmbient I (n : ℤ) U r • m) ∈
      (idealPowerMultiple I n F).toSubmodule.obj (op V.1)
    exact hres ▸ hfin
  · refine (idealPowerMultiple_le_iff I n F _).2 fun U ↦ ?_
    refine Submodule.smul_le.2 fun a ha m _ ↦ ?_
    have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    set r := (reesPieceAffineEquiv I (n : ℤ) hn U).symm ⟨a, by rwa [Int.toNat_natCast]⟩ with hr
    have hamb : reesPieceAmbient I (n : ℤ) U.1 r = a := by
      rw [← reesPieceAffineEquiv_coe I (n : ℤ) hn U r, hr, AddEquiv.apply_symm_apply]
    exact hamb ▸ smul_mem_reesMultiple I (n : ℤ) F U.1 r m

/-- If `F` is quasi-coherent, then so are the parts of the module over the Rees algebra in degrees
`n ≥ 0`. -/
lemma reesMultiple_isQuasicoherent {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)
    (F : X.Modules) [F.IsQuasicoherent] :
    (reesMultiple I (n : ℤ) F).toSheafOfModules.IsQuasicoherent := by
  rw [reesMultiple_natCast_eq_idealPowerMultiple]
  exact idealPowerMultiple_isQuasicoherent I n F

end DCAG.Blowup
