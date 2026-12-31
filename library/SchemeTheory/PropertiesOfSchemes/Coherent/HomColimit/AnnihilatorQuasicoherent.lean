/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/AnnihilatorQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowerBridge
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization

/-!
# The sections annihilated by a power of an ideal sheaf

Let `I` be an ideal sheaf of finite type on a scheme and `F` a quasi-coherent module.

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPowerColimit.annihilatorModule`: the submodule of sections
  annihilated by `I ^ n`, as a module on `X`

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerColimit.isQuasicoherent_annihilatorModule_of_fg`: it is
  quasi-coherent; [Stacks, Tag 01PO] (1) for `I ^ n`.
* `DCAG.AlgebraicGeometry.IdealPowerColimit.exists_idealPow_smul_inf_idealPowerAnnihilator_eq_bot`:
  for `F` coherent on a Noetherian scheme, `I ^ m F` meets it in zero for large `m`.

## References

* [Stacks Project, Tag 01PO](https://stacks.math.columbia.edu/tag/01PO)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.GabberColimit
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.AlgebraicGeometry.TorsionQuasicoherent

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-- The submodule of `F` of sections annihilated by `I ^ n`, as an object of `X.Modules`. The type
is fixed, so that the module structure on its sections is found. -/
noncomputable def annihilatorModule (I : X.IdealSheafData) (F : X.Modules) (n : ℕ) : X.Modules :=
  (idealPowerAnnihilator I.unitSubmodule F n).toSheafOfModules

/-- The section of `F` underlying a section of `annihilatorModule I F n`. -/
noncomputable def annihilatorVal {I : X.IdealSheafData} {F : X.Modules} {n : ℕ} {W : X.Opens}
    (z : Γ(annihilatorModule I F n, W)) : Γ(F, W) :=
  z.1

/-- A section of `F` annihilated by `I ^ n`, as a section of `annihilatorModule I F n`. -/
noncomputable def annihilatorMk (I : X.IdealSheafData) (F : X.Modules) (n : ℕ) {W : X.Opens}
    (s : Γ(F, W))
    (hs : s ∈ (idealPowerAnnihilator I.unitSubmodule F n).toSubmodule.obj (op W)) :
    Γ(annihilatorModule I F n, W) :=
  ⟨s, hs⟩

/-- The section underlying a section of `annihilatorModule I F n` is annihilated by `I ^ n`. -/
theorem annihilatorVal_mem {I : X.IdealSheafData} {F : X.Modules} {n : ℕ} {W : X.Opens}
    (z : Γ(annihilatorModule I F n, W)) :
    annihilatorVal z ∈ (idealPowerAnnihilator I.unitSubmodule F n).toSubmodule.obj (op W) :=
  z.2

/-- Sections of `annihilatorModule I F n` with the same underlying section are equal. -/
theorem annihilatorVal_inj {I : X.IdealSheafData} {F : X.Modules} {n : ℕ} {W : X.Opens}
    {z₁ z₂ : Γ(annihilatorModule I F n, W)} (h : annihilatorVal z₁ = annihilatorVal z₂) :
    z₁ = z₂ :=
  Subtype.ext h

/-- Equal sections of `annihilatorModule I F n` have the same underlying section. -/
theorem annihilatorVal_eq {I : X.IdealSheafData} {F : X.Modules} {n : ℕ} {W : X.Opens}
    {z₁ z₂ : Γ(annihilatorModule I F n, W)} (h : z₁ = z₂) :
    annihilatorVal z₁ = annihilatorVal z₂ := by
  rw [h]

/-- The underlying section of `annihilatorMk I F n s hs` is `s`. -/
@[simp]
theorem annihilatorVal_annihilatorMk (I : X.IdealSheafData) (F : X.Modules) (n : ℕ) {W : X.Opens}
    (s : Γ(F, W))
    (hs : s ∈ (idealPowerAnnihilator I.unitSubmodule F n).toSubmodule.obj (op W)) :
    annihilatorVal (annihilatorMk I F n s hs) = s :=
  rfl

/-- The map `annihilatorVal` is linear. -/
@[simp]
theorem annihilatorVal_smul {I : X.IdealSheafData} {F : X.Modules} {n : ℕ} {W : X.Opens}
    (r : Γ(X, W)) (z : Γ(annihilatorModule I F n, W)) :
    annihilatorVal (r • z) = r • annihilatorVal z :=
  rfl

/-- Let `J` be a finitely generated ideal. If for every `g` in `J` a power of `a` kills `g • x`,
then `J` kills `a ^ m • x` for some `m`. -/
private theorem exists_forall_smul_pow_smul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {J : Ideal R} (hJ : J.FG) (a : R) (x : M)
    (h : ∀ g ∈ J, ∃ m : ℕ, a ^ m • g • x = 0) : ∃ m : ℕ, ∀ b ∈ J, b • a ^ m • x = 0 := by
  obtain ⟨G, rfl⟩ := hJ
  choose! m hm using h
  refine ⟨G.sup m, fun b hb ↦ ?_⟩
  have hle : Submodule.span R (G : Set R) ≤
      LinearMap.ker (LinearMap.toSpanSingleton R M (a ^ G.sup m • x)) := by
    refine Submodule.span_le.mpr fun g hg ↦ ?_
    change g • a ^ G.sup m • x = 0
    rw [smul_comm, ← Nat.sub_add_cancel (Finset.le_sup hg : m g ≤ G.sup m), pow_add, mul_smul,
      hm g (Submodule.subset_span hg), smul_zero]
  exact hle hb

/-- Let `U` be an affine open on which `I ^ n` is finitely generated, and `a` a function on `U`. The
sections of `annihilatorModule I F n` over the basic open of `a` are the localization at `a` of
those over `U`. -/
theorem isLocalizedModule_annihilatorModule (I : X.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] (n : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (hFG : (I.ideal ⟨U, hU⟩ ^ n : Ideal Γ(X, U)).FG) (a : Γ(X, U)) :
    letI := moduleOfLE (annihilatorModule I F n) (X.basicOpen_le a)
    IsLocalizedModule.Away a (restrictₗ (annihilatorModule I F n) (X.basicOpen_le a)) := by
  let := moduleOfLE (annihilatorModule I F n) (X.basicOpen_le a)
  let := moduleOfLE F (X.basicOpen_le a)
  have hlocF : IsLocalizedModule.Away a (restrictₗ F (X.basicOpen_le a)) :=
    isLocalizedModule_restrictₗ F hU a rfl (X.basicOpen_le a)
  have hann (y : Γ(F, U)) (hy : restrictₗ F (X.basicOpen_le a) y = 0) :
      ∃ k : ℕ, a ^ k • y = 0 := by
    obtain ⟨k, hk⟩ := IsLocalizedModule.Away.exists_of_eq a (y := (0 : Γ(F, U)))
      (by rw [hy, map_zero])
    exact ⟨k, by rwa [smul_zero] at hk⟩
  refine IsLocalizedModule.Away.mk_of_addCommGroup
    (DCAG.ModuleSectionExtension.isUnit_algebraMap_end_basicOpen _ a) (fun z ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨k, x₀, hx₀⟩ :=
      IsLocalizedModule.Away.surj (restrictₗ F (X.basicOpen_le a)) a (annihilatorVal z)
    have hz (g : Γ(X, U)) (hg : g ∈ I.ideal ⟨U, hU⟩ ^ n) : g • annihilatorVal z = 0 :=
      (mem_idealPowerAnnihilator_affineOpen I F n ⟨X.basicOpen a, hU.basicOpen a⟩
        (annihilatorVal z)).mp (annihilatorVal_mem z) _
        (res_mem_idealPow I n (U := ⟨U, hU⟩) (W := ⟨X.basicOpen a, hU.basicOpen a⟩)
          (X.basicOpen_le a) hg)
    obtain ⟨m, hm⟩ := exists_forall_smul_pow_smul_eq_zero hFG a x₀ fun g hg ↦ hann (g • x₀) (by
      rw [map_smul, ← hx₀, smul_comm, hz g hg, smul_zero])
    refine ⟨m + k, annihilatorMk I F n (a ^ m • x₀)
      ((mem_idealPowerAnnihilator_affineOpen I F n ⟨U, hU⟩ _).mpr hm), annihilatorVal_inj ?_⟩
    change a ^ (m + k) • annihilatorVal z = restrictₗ F (X.basicOpen_le a) (a ^ m • x₀)
    rw [map_smul, ← hx₀, smul_smul, ← pow_add]
  · obtain ⟨k, hk⟩ := hann (annihilatorVal y) (annihilatorVal_eq hy)
    exact ⟨k, annihilatorVal_inj hk⟩

/-- If `I` is of finite type, then the submodule of sections of a quasi-coherent module annihilated
by `I ^ n` is quasi-coherent. -/
theorem isQuasicoherent_annihilatorModule_of_fg (I : X.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] (n : ℕ) (hFG : ∀ U : X.affineOpens, (I.ideal U).FG) :
    (idealPowerAnnihilator I.unitSubmodule F n).toSheafOfModules.IsQuasicoherent :=
  isQuasicoherent_of_isLocalizedModule_restrictₗ (annihilatorModule I F n)
    fun U hU a ↦ isLocalizedModule_annihilatorModule I F n hU (hFG ⟨U, hU⟩).pow a

/-- On a locally Noetherian scheme, the submodule of sections of a quasi-coherent module annihilated
by `I ^ n` is quasi-coherent. -/
instance isQuasicoherent_idealPowerAnnihilator [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    (idealPowerAnnihilator I.unitSubmodule F n).toSheafOfModules.IsQuasicoherent :=
  isQuasicoherent_annihilatorModule_of_fg I F n fun U ↦
    letI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    IsNoetherian.noetherian _

/-- For a coherent module `F` on a Noetherian scheme there is `m ≥ n` such that over every affine
open `I ^ m F` contains no nonzero section annihilated by `I ^ n`. -/
theorem exists_idealPow_smul_inf_idealPowerAnnihilator_eq_bot [IsNoetherian X] (F : X.Modules)
    [F.IsCoherent] (I : X.IdealSheafData) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∀ U : X.affineOpens,
      (I.ideal U ^ m • (⊤ : Submodule Γ(X, U.1) Γ(F, U.1))) ⊓
          (idealPowerAnnihilator I.unitSubmodule F n).toSubmodule.obj (op U.1) = ⊥ := by
  have : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  obtain ⟨c, hc⟩ :=
    exists_ideal_pow_smul_inf_eq_ideal F (idealPowerAnnihilator I.unitSubmodule F n) I
  refine ⟨n + c, Nat.le_add_right n c, fun U ↦ ?_⟩
  rw [← hc (n + c) (Nat.le_add_left c n) U, Nat.add_sub_cancel]
  refine le_antisymm (Submodule.smul_le.mpr fun a ha s hs ↦ ?_) bot_le
  have hmem : a • s ∈ (I.ideal U ^ n : Ideal Γ(X, U.1)) •
      (show Submodule Γ(X, U.1) Γ(F, U.1) from
        (idealPowerAnnihilator I.unitSubmodule F n).toSubmodule.obj (op U.1)) :=
    Submodule.smul_mem_smul ha hs.2
  rwa [idealPow_smul_idealPowerAnnihilator_affineOpen I F n U] at hmem

end DCAG.AlgebraicGeometry.IdealPowerColimit
