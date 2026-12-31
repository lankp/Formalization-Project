/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineExtend/Induction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Pair

/-!
# Extension of a submodule of finite type from a quasi-compact open

Let `X` be a quasi-compact and quasi-separated scheme and `F` a quasi-coherent module.

## Main results

*
  `FiniteTypeSubsheafExtension.exists_isFiniteType_submodule_restrictTo_eq_of_qcqs`:
  a quasi-coherent submodule of finite type of `F` over a quasi-compact open extends to one over
  `X`.
* `DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension.quasiCompact_ι`: the inclusion of a
  quasi-compact open of a quasi-separated scheme is quasi-compact.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension

open DCAG.AlgebraicGeometry.SubmodulePrimitives DCAG.AlgebraicGeometry.SubmoduleRestrict
open DCAG.AlgebraicGeometry.SubmoduleGlueOpens DCAG.AlgebraicGeometry.SubmoduleAgree
open DCAG.AlgebraicGeometry.SubmoduleRelativeLocality

variable {X : Scheme.{u}} {F : X.Modules}

/-- The inclusion of a quasi-compact open of a quasi-separated scheme is quasi-compact. -/
theorem quasiCompact_ι [QuasiSeparatedSpace X] {W : X.Opens} (hW : IsCompact (W : Set X)) :
    QuasiCompact W.ι :=
  quasiCompact_iff_isSpectralMap.mpr
    (IsRetrocompact_iff_isSpectralMap_subtypeVal.mp (hW.isRetrocompact W.2))

/-- A module whose restriction to `⊤` is quasi-coherent is quasi-coherent. -/
theorem isQuasicoherent_of_restrict_top (M : X.Modules)
    (hqc : (Scheme.Modules.restrict M (⊤ : X.Opens).ι).IsQuasicoherent) : M.IsQuasicoherent :=
  have h1 : (Scheme.Modules.restrict M X.topIso.symm.inv).IsQuasicoherent := hqc
  have := h1
  isQuasicoherent_of_iso (CoherentTFAE.restrictIsoSelf X.topIso.symm M) inferInstance

/-- A module whose restriction to `⊤` is of finite type is of finite type. -/
theorem isFiniteType_of_restrict_top (M : X.Modules)
    (hft : (Scheme.Modules.restrict M (⊤ : X.Opens).ι).IsFiniteType) : M.IsFiniteType :=
  have h1 : (Scheme.Modules.restrict M X.topIso.symm.inv).IsFiniteType := hft
  have := h1
  AlgebraicGeometry.Modules.isFiniteType_of_iso (CoherentTFAE.restrictIsoSelf X.topIso.symm M)
    (DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict X.topIso.symm.hom _)

/-- Let `X` be quasi-separated, `s` a finite set of affine opens and `U` a quasi-compact open. A
submodule `N₀` of `F` that is quasi-coherent and of finite type over `U` extends: some submodule of
`F` is so over the union of `U` and the members of `s`, and has the sections of `N₀` over every open
inside `U`. -/
theorem exists_submodule_obj_eq_of_finset [QuasiSeparatedSpace X] [F.IsQuasicoherent]
    (s : Finset X.affineOpens) : ∀ U : X.Opens, IsCompact (U : Set X) → ∀ N₀ : F.Submodule,
      ((restrictTo U.ι N₀).toSheafOfModules : U.toScheme.Modules).IsQuasicoherent →
      ((restrictTo U.ι N₀).toSheafOfModules : U.toScheme.Modules).IsFiniteType →
      ∃ N : F.Submodule,
        ((restrictTo (U ⊔ ⨆ V ∈ s, (V : X.Opens)).ι N).toSheafOfModules :
          (U ⊔ ⨆ V ∈ s, (V : X.Opens)).toScheme.Modules).IsQuasicoherent ∧
        ((restrictTo (U ⊔ ⨆ V ∈ s, (V : X.Opens)).ι N).toSheafOfModules :
          (U ⊔ ⨆ V ∈ s, (V : X.Opens)).toScheme.Modules).IsFiniteType ∧
        ∀ Z : X.Opens, Z ≤ U → N.obj (op Z) = N₀.obj (op Z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U hU N₀ hqc hft
    have heq : U ⊔ (⨆ V ∈ (∅ : Finset X.affineOpens), (V : X.Opens)) = U := by simp
    rw [heq]
    exact ⟨N₀, hqc, hft, fun _ _ ↦ rfl⟩
  | @insert V s _ ih =>
    intro U hU N₀ hqc hft
    have hqcV : QuasiCompact V.1.ι := quasiCompact_ι V.2.isCompact
    have : IsAffine V.1.toScheme := V.2
    have hcpt : IsCompact (((V.1.ι ⁻¹ᵁ U) : V.1.toScheme.Opens) : Set V.1.toScheme) :=
      V.1.ι.isCompact_preimage hU
    obtain ⟨N₁, hN₁qc, hN₁ft, hN₁⟩ :=
      exists_submodule_obj_eq_sup U V.1 V.2 hcpt (quasiCompact_ι hcpt) N₀ hqc hft
    have hUV : IsCompact ((U ⊔ V.1 : X.Opens) : Set X) := by
      rw [Opens.coe_sup]
      exact hU.union V.2.isCompact
    obtain ⟨N, hNqc, hNft, hN⟩ := ih (U ⊔ V.1) hUV N₁ hN₁qc hN₁ft
    have heq : (U ⊔ V.1) ⊔ (⨆ V' ∈ s, (V' : X.Opens)) =
        U ⊔ (⨆ V' ∈ insert V s, (V' : X.Opens)) := by
      rw [Finset.iSup_insert, sup_assoc]
    rw [← heq]
    exact ⟨N, hNqc, hNft,
      fun Z hZ ↦ (hN Z (hZ.trans le_sup_left)).trans (hN₁ Z hZ)⟩

/-- A quasi-compact scheme is a finite union of affine opens. -/
theorem exists_finset_affineOpens_iSup_eq_top [CompactSpace X] :
    ∃ s : Finset X.affineOpens, (⨆ V ∈ s, (V : X.Opens)) = ⊤ := by
  classical
  have htopcpt : IsCompact ((⊤ : X.Opens) : Set X) := by
    rw [Opens.coe_top]; exact isCompact_univ
  obtain ⟨s, hsfin, hcov⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (X := X) (U := ⊤)).mp htopcpt
  refine ⟨hsfin.toFinset, ?_⟩
  have h1 : (⨆ V ∈ hsfin.toFinset, (V : X.Opens)) = ⨆ V ∈ s, (V : X.Opens) := by
    simp only [Set.Finite.mem_toFinset]
  rw [h1, ← hcov]

/-- Let `U` be a quasi-compact open. A submodule `N₀` of `F` that is quasi-coherent and of finite
type over `U` has the same sections over the opens inside `U` as a quasi-coherent submodule of
finite type of `F`. -/
theorem exists_submodule_obj_eq_of_qcqs [CompactSpace X] [QuasiSeparatedSpace X]
    [F.IsQuasicoherent] {U : X.Opens} (hU : IsCompact (U : Set X)) (N₀ : F.Submodule)
    (hqc : ((restrictTo U.ι N₀).toSheafOfModules : U.toScheme.Modules).IsQuasicoherent)
    (hft : ((restrictTo U.ι N₀).toSheafOfModules : U.toScheme.Modules).IsFiniteType) :
    ∃ N : F.Submodule, (N.toSheafOfModules : X.Modules).IsQuasicoherent ∧
      (N.toSheafOfModules : X.Modules).IsFiniteType ∧
      ∀ Z : X.Opens, Z ≤ U → N.obj (op Z) = N₀.obj (op Z) := by
  obtain ⟨s, hs⟩ := exists_finset_affineOpens_iSup_eq_top (X := X)
  obtain ⟨N, hNqc, hNft, hN⟩ := exists_submodule_obj_eq_of_finset s U hU N₀ hqc hft
  have htop : U ⊔ (⨆ V ∈ s, (V : X.Opens)) = ⊤ := by rw [hs, sup_top_eq]
  rw [htop] at hNqc hNft
  have e := restrictTo_toSheafOfModules (⊤ : X.Opens).ι N
  exact ⟨N, isQuasicoherent_of_restrict_top _ (e ▸ hNqc),
    isFiniteType_of_restrict_top _ (e ▸ hNft), hN⟩

/-- Let `X` be a quasi-compact and quasi-separated scheme, `U` a quasi-compact open and `F` a
quasi-coherent module. Every quasi-coherent submodule of finite type of `F|_U` is the restriction of
a quasi-coherent submodule of finite type of `F`. -/
@[stacks 01PF, ega "I 9.4.6" "qcqs case", ega "I 9.4.3" "qcqs scheme", ega "I 9.4.7" "(b)"]
theorem exists_isFiniteType_submodule_restrictTo_eq_of_qcqs
    [CompactSpace X] [QuasiSeparatedSpace X] [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsCompact (U : Set X)) (G : (F.restrict U.ι).Submodule)
    (hqc : (G.toSheafOfModules : U.toScheme.Modules).IsQuasicoherent)
    (hft : (G.toSheafOfModules : U.toScheme.Modules).IsFiniteType) :
    ∃ N : F.Submodule, (N.toSheafOfModules : X.Modules).IsQuasicoherent ∧
      (N.toSheafOfModules : X.Modules).IsFiniteType ∧ restrictTo U.ι N = G := by
  obtain ⟨N, hNqc, hNft, hN⟩ := exists_submodule_obj_eq_of_qcqs hU (coRestrict U.ι G)
    (by rwa [restrictTo_coRestrict]) (by rwa [restrictTo_coRestrict])
  exact ⟨N, hNqc, hNft,
    (restrictTo_eq_of_obj_eq (W := U) hN).trans (restrictTo_coRestrict U.ι G)⟩

end DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension
