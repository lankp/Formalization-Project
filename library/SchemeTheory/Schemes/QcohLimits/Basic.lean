/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohLimits/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Schemes.QcohLimits.Sections
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The kernel of a morphism of quasi-coherent modules is quasi-coherent

## Main results

* `DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel`

## Implementation notes

Quasi-coherence is detected by localization on basic opens
(`TorsionQuasicoherent.isQuasicoherent_of_isLocalizedModule_restrictₗ`), and localization commutes
with kernels.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.AlgebraicGeometry.TorsionQuasicoherent

universe u

namespace DCAG.AlgebraicGeometry.QcohLimits

/-- Localization commutes with kernels: in a map of left exact sequences `0 → K → M → N` and
`0 → K' → M' → N'`, the map `K → K'` is a localization if the other two are. -/
private theorem isLocalizedModule_of_exact {R K M N K' M' N' : Type*} [CommRing R] (S : Submonoid R)
    [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup K'] [AddCommGroup M']
    [AddCommGroup N'] [Module R K] [Module R M] [Module R N] [Module R K'] [Module R M']
    [Module R N'] {i : K →ₗ[R] M} {f : M →ₗ[R] N} {i' : K' →ₗ[R] M'} {f' : M' →ₗ[R] N'}
    {k : K →ₗ[R] K'} {m : M →ₗ[R] M'} {n : N →ₗ[R] N'} [IsLocalizedModule S m]
    [IsLocalizedModule S n] (hi : Function.Injective i) (hif : Function.Exact i f)
    (hi' : Function.Injective i') (hif' : Function.Exact i' f') (him : ∀ x, i' (k x) = m (i x))
    (hfn : ∀ x, f' (m x) = n (f x)) : IsLocalizedModule S k where
  map_units s := by
    refine (Module.End.isUnit_iff _).mpr ⟨fun x y h ↦ hi' ?_, fun y ↦ ?_⟩
    · exact IsLocalizedModule.smul_injective m s (by simpa [Submonoid.smul_def] using congrArg i' h)
    · obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units m s)).2 (i' y)
      replace hz : (s : R) • z = i' y := hz
      obtain ⟨x, rfl⟩ := (hif' z).mp (IsLocalizedModule.smul_injective n s
        (by simpa [Submonoid.smul_def, ← map_smul, hz] using hif'.apply_apply_eq_zero y))
      exact ⟨x, hi' (by simpa using hz)⟩
  surj y := by
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj S m (i' y)
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S n).mp (show n (f x) = 0 by
      rw [← hfn, ← hx, Submonoid.smul_def, map_smul, hif'.apply_apply_eq_zero, smul_zero])
    obtain ⟨z, hz⟩ := (hif (t • x)).mp (by simpa [Submonoid.smul_def] using ht)
    refine ⟨⟨z, t * s⟩, hi' ?_⟩
    simp only [him, hz, Submonoid.smul_def, map_smul, mul_smul] at hx ⊢
    rw [hx]
  exists_of_eq {x y} h := by
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := m)
      (show m (i x) = m (i y) by rw [← him, ← him, h])
    exact ⟨s, hi (by simpa [Submonoid.smul_def] using hs)⟩

/-- A kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
@[ega "I 4.1.1" "kernel", stacks 01LB "kernel", stacks 01IC "kernel"]
instance isQuasicoherent_kernel {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] : (kernel φ).IsQuasicoherent := by
  refine isQuasicoherent_of_isLocalizedModule_restrictₗ _ fun U hU a ↦ ?_
  have h := X.basicOpen_le a
  let := moduleOfLE M h
  let := moduleOfLE N h
  let := moduleOfLE (kernel φ) h
  have : IsLocalizedModule.Away a (restrictₗ M h) := isLocalizedModule_restrictₗ M hU a rfl h
  have : IsLocalizedModule.Away a (restrictₗ N h) := isLocalizedModule_restrictₗ N hU a rfl h
  exact isLocalizedModule_of_exact (i := appₗ (kernel.ι φ) U) (f := appₗ φ U)
    (i' := appOfLEₗ (kernel.ι φ) h) (f' := appOfLEₗ φ h) (m := restrictₗ M h) (n := restrictₗ N h)
    (.powers a) (injective_app_kernel_ι φ U) (exact_app_kernel φ U) (injective_app_kernel_ι φ _)
    (exact_app_kernel φ _) (app_naturality (kernel.ι φ) h) (app_naturality φ h)

end DCAG.AlgebraicGeometry.QcohLimits
