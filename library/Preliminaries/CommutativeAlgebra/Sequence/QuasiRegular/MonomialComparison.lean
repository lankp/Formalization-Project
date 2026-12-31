/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Sequence/QuasiRegular/MonomialComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs.Defs
public import Preliminaries.MoreOnAlgebra.RingTheory.Regular.Quasiregular

/-!
# Two models of the canonical map of a sequence

## Main results

* `Quasiregular.isMQuasiregularSeq_iff_bijective_quasiRegularCanonicalMap`: `Quasiregular.qregPhi`
  is bijective if and only if `RingTheory.Sequence.quasiRegularCanonicalMap` is.
* `Quasiregular.isQuasiregularSeq_iff_isQuasiRegular`: a family `f : Fin c → R` satisfies
  `Quasiregular.IsQuasiregularSeq` if and only if `List.ofFn f` satisfies
  `RingTheory.Sequence.IsQuasiRegular`.
-/

@[expose] public section

open RingTheory.Sequence

namespace Quasiregular

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {r : ℕ} {f : Fin r → R}

/-- A family is `M`-quasi-regular if and only if its canonical map is bijective. -/
theorem isMQuasiregularSeq_iff_bijective_quasiRegularCanonicalMap (f : Fin r → R) :
    IsMQuasiregularSeq M f ↔ Function.Bijective (quasiRegularCanonicalMap (M := M) f) := by
  let q : (M ⧸ jpow (Ideal.span (Set.range f)) M 1) ≃ₗ[R] qrMbar M f :=
    Submodule.quotEquivOfEq _ _ (by simp [jpow, Jid])
  let e : Source M f ≃ₗ[R] ((Fin r →₀ ℕ) →₀ (M ⧸ jpow (Ideal.span (Set.range f)) M 1)) :=
    ((srcFinsuppEquiv M f).restrictScalars R).trans (Finsupp.mapRange.linearEquiv q).symm
  have he (d : Fin r →₀ ℕ) (m : M) :
      e (srcMono f d m) = Finsupp.single d (Submodule.Quotient.mk m) := by
    refine (LinearEquiv.symm_apply_eq _).mpr ((srcFinsuppEquiv_srcMono f d m).trans ?_)
    exact (Finsupp.mapRange_single (f := q) (hf := map_zero q) (a := d)
      (b := Submodule.Quotient.mk m)).symm
  have hphi : qregPhi (M := M) f =
      (quasiRegularCanonicalMap f).restrictScalars R ∘ₗ e.symm.toLinearMap := by
    refine Finsupp.lhom_ext fun d m ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    have hd : qrMdeg d = d.sum fun _ k ↦ k := by simp [Finsupp.sum_fintype, qrMdeg]
    have hm : fpow f d • m ∈ JpowM M f (d.sum fun _ k ↦ k) := hd ▸ fpow_smul_mem f d m
    refine Eq.trans ?_
      (congrArg (quasiRegularCanonicalMap f) (e.symm_apply_eq.mpr (he d m).symm)).symm
    rw [canonicalMap_srcMono, imgTargetLin_eq_degLift f d m _ hd hm]
    exact Finsupp.lsum_single ..
  change Function.Bijective (qregPhi (M := M) f) ↔ _
  rw [hphi]
  exact e.symm.bijective.of_comp_iff _

/-- Reindexing a finite family as the list it spells out does not change the canonical map, so
the two spellings of quasi-regularity of a finite family agree. -/
theorem bijective_quasiRegularCanonicalMap_iff_isQuasiRegular (f : Fin r → R) :
    Function.Bijective (quasiRegularCanonicalMap (M := M) f) ↔
      IsQuasiRegular M (List.ofFn f) := by
  let P := fun s : Σ n, Fin n → R ↦
    Function.Bijective (quasiRegularCanonicalMap (M := M) s.2)
  change P ⟨r, f⟩ ↔ P (List.equivSigmaTuple (List.equivSigmaTuple.symm ⟨r, f⟩))
  rw [Equiv.apply_symm_apply]

/-- A family is quasi-regular if and only if the list of its values is. -/
theorem isQuasiregularSeq_iff_isQuasiRegular (f : Fin r → R) :
    IsQuasiregularSeq f ↔ IsQuasiRegular R (List.ofFn f) :=
  (isMQuasiregularSeq_iff_bijective_quasiRegularCanonicalMap f).trans
    (bijective_quasiRegularCanonicalMap_iff_isQuasiRegular f)

end Quasiregular
