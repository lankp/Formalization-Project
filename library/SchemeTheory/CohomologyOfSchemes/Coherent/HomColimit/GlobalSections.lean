/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.SheavesOfModules.Colimits
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.AscendingChain
public import SchemeTheory.PropertiesOfSchemes.Coherent.HomColimit.AnnihilatorQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.Coherent.HomColimit.Surjectivity
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule

/-!
# Extension of sections from the complement of a closed subscheme

Let `X` be a Noetherian scheme, `I` a quasi-coherent sheaf of ideals, `U` the complement of its
closed subscheme and `F` a quasi-coherent module.  Every section of `F` over `U` is `φ(1)` for a
homomorphism `φ : Iⁿ ⟶ F`.

For a coherent module `F` some `F' = Iᵐ F` has no section killed by a power of `I`, by the
Artin-Rees lemma and because the chain of the submodules killed by `Iⁿ` is stationary.  The section
then extends for `F'`, which agrees with `F` on `U`.

## Main definitions

* `subobjectOfSubmodule`: the subobject given by a submodule.

## Main results

* `exists_idealPowerAnnihilator_eventually_constant`: the chain of the submodules killed by `Iⁿ` is
  stationary.
* `exists_noIdealTorsion_idealPowerMultiple`: some `Iᵐ F` has no section killed by a power of `I`.
* `exists_isCoherent_app_eq`: a section of `F` comes from a coherent module.
* `exists_hom_idealPow_app_oneSection_eq_of_isQuasicoherent`: the extension of a section.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01PF, 01PQ, 01Y8, 01YA, 01YB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower SheafOfModules
open AlgebraicGeometry.SheafOfModules.Submodule
  (eq_zero_of_ιModules_app_eq_zero mem_of_ιModules_app)

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### Submodules as subobjects -/

/-- The inclusion of a submodule. -/
noncomputable def submoduleι {M : X.Modules} (N : M.Submodule) : subMod N ⟶ M := N.ι

/-- The inclusion of a submodule in a larger one. -/
noncomputable def submoduleHomOfLE {M : X.Modules} {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    subMod N₁ ⟶ subMod N₂ := SheafOfModules.Submodule.homOfLE h

/-- The inclusion `N₁ ⟶ N₂` followed by `N₂ ⟶ M` is the inclusion `N₁ ⟶ M`. -/
theorem submoduleHomOfLE_ι {M : X.Modules} {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    submoduleHomOfLE h ≫ submoduleι N₂ = submoduleι N₁ := rfl

/-- The inclusion of a submodule is a monomorphism. -/
instance mono_submoduleι {M : X.Modules} (N : M.Submodule) : Mono (submoduleι N) :=
  ⟨fun _ _ h ↦ cancel_sheafSubmodule_ι N _ _ h⟩

/-- The subobject of `M` given by a submodule. -/
noncomputable def subobjectOfSubmodule {M : X.Modules} (N : M.Submodule) : Subobject M :=
  Subobject.mk (submoduleι N)

/-- A larger submodule gives a larger subobject. -/
theorem subobjectOfSubmodule_mono {M : X.Modules} :
    Monotone (subobjectOfSubmodule (M := M)) := fun _ _ h ↦
  Subobject.mk_le_mk_of_comm (submoduleHomOfLE h) (submoduleHomOfLE_ι h)

/-- If the subobject of `N₁` is contained in that of `N₂`, then `N₁ ≤ N₂`. -/
theorem le_of_subobjectOfSubmodule_le {M : X.Modules} {N₁ N₂ : M.Submodule}
    (h : subobjectOfSubmodule N₁ ≤ subobjectOfSubmodule N₂) : N₁ ≤ N₂ := by
  have hg : Subobject.ofMkLEMk (submoduleι N₁) (submoduleι N₂) h ≫ submoduleι N₂
      = submoduleι N₁ := Subobject.ofMkLEMk_comp h
  refine SheafOfModules.Submodule.le_iff.mpr (PresheafOfModules.Submodule.le_iff.mpr ?_)
  intro W s hs
  set g := Subobject.ofMkLEMk (submoduleι N₁) (submoduleι N₂) h with hgdef
  set z : N₁.toSubmodule.obj W := ⟨s, hs⟩ with hz
  have key : (((g.val.app W) z).1 : M.val.obj W) = s :=
    congrArg (fun φ : subMod N₁ ⟶ M ↦ (φ.val.app W) z) hg
  rw [← key]
  exact ((g.val.app W) z).2

/-- A submodule is determined by its subobject. -/
theorem subobjectOfSubmodule_injective {M : X.Modules} :
    Function.Injective (subobjectOfSubmodule (M := M)) := fun _ _ h ↦
  le_antisymm (le_of_subobjectOfSubmodule_le h.le) (le_of_subobjectOfSubmodule_le h.ge)

/-- The subobject of a quasi-coherent submodule is quasi-coherent. -/
theorem isQuasicoherent_subobjectOfSubmodule {M : X.Modules} (N : M.Submodule)
    (h : N.toSheafOfModules.IsQuasicoherent) :
    (subobjectOfSubmodule N : X.Modules).IsQuasicoherent :=
  DCAG.Descent.isQuasicoherent_of_iso (Subobject.underlyingIso (submoduleι N)).symm h

/-! ### The submodules killed by the powers of `I` -/

/-- For a coherent module on a Noetherian scheme, the chain of the submodules killed by the powers
`Iⁿ` is stationary. -/
theorem exists_idealPowerAnnihilator_eventually_constant [AlgebraicGeometry.IsNoetherian X]
    (I : X.IdealSheafData) (F : X.Modules) [F.IsCoherent] :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      idealPowerAnnihilator I.unitSubmodule F m
        = idealPowerAnnihilator I.unitSubmodule F n := by
  have hqc : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  obtain ⟨n, hn⟩ := AlgebraicGeometry.exists_eventually_constant_quasicoherentSubobjects X F
    (fun k ↦ subobjectOfSubmodule (idealPowerAnnihilator I.unitSubmodule F k))
    (fun _ ↦ isQuasicoherent_subobjectOfSubmodule _ inferInstance)
    (fun _ _ hkl ↦ subobjectOfSubmodule_mono
      (idealPowerAnnihilator_monotone I.unitSubmodule F hkl))
  exact ⟨n, fun m hm ↦ subobjectOfSubmodule_injective (hn m hm)⟩

/-! ### The Artin-Rees lemma for these submodules -/

/-- For a coherent module `F` on a Noetherian scheme there is an `m` such that no nonzero section of
`Iᵐ F` is killed by a power of `I`, on every affine open. -/
theorem exists_idealPow_smul_inf_forall_idealPowerAnnihilator_eq_bot
    [AlgebraicGeometry.IsNoetherian X] (I : X.IdealSheafData) (F : X.Modules) [F.IsCoherent] :
    ∃ m : ℕ, ∀ (N : ℕ) (U : X.affineOpens),
      (I.ideal U ^ m • (⊤ : Submodule Γ(X, U.1) Γ(F, U.1))) ⊓
        (idealPowerAnnihilator I.unitSubmodule F N).toSubmodule.obj (op U.1) = ⊥ := by
  obtain ⟨n, hn⟩ := exists_idealPowerAnnihilator_eventually_constant I F
  obtain ⟨m, _, hm⟩ := exists_idealPow_smul_inf_idealPowerAnnihilator_eq_bot F I n
  refine ⟨m, fun N U ↦ le_antisymm ?_ bot_le⟩
  have hle : idealPowerAnnihilator I.unitSubmodule F N
      ≤ idealPowerAnnihilator I.unitSubmodule F n :=
    le_trans (idealPowerAnnihilator_monotone I.unitSubmodule F (le_max_left N n))
      (le_of_eq (hn _ (le_max_right N n)))
  refine le_trans (inf_le_inf_left _ ?_) (le_of_eq (hm U))
  exact (PresheafOfModules.Submodule.le_iff.mp (SheafOfModules.Submodule.le_iff.mp hle)) _

/-! ### A module `Iᵐ F` without sections killed by a power of `I` -/

/-- For a coherent module `F` on a Noetherian scheme some `Iᵐ F` has no nonzero section killed by a
power of `I`. -/
theorem exists_noIdealTorsion_idealPowerMultiple [AlgebraicGeometry.IsNoetherian X]
    (I : X.IdealSheafData) (F : X.Modules) [F.IsCoherent] :
    ∃ m : ℕ, NoIdealTorsion I (subMod (idealPowerMultiple I m F)) := by
  have hqc : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  obtain ⟨m, hm⟩ := exists_idealPow_smul_inf_forall_idealPowerAnnihilator_eq_bot I F
  refine ⟨m, fun N V s hs ↦ eq_zero_of_ιModules_app_eq_zero _ _ s ?_⟩
  set t := (submoduleι (idealPowerMultiple I m F)).app V.1 s with ht
  have hval : ∀ a ∈ (I.ideal V ^ N : Ideal Γ(X, V.1)), a • t = 0 := by
    intro a ha
    rw [ht, ← Scheme.Modules.Hom.app_smul, hs a ha]
    exact map_zero (ConcreteCategory.hom
      ((submoduleι (idealPowerMultiple I m F)).app V.1))
  have hann := (mem_idealPowerAnnihilator_affineOpen I F N V t).mpr hval
  have hmul : t ∈ (I.ideal V ^ m • (⊤ : Submodule Γ(X, V.1) Γ(F, V.1))) := by
    have h2 := mem_of_ιModules_app (idealPowerMultiple I m F) V.1 s
    rwa [idealPowerMultiple_obj_affineOpen I m F V] at h2
  have hinf : t ∈ (I.ideal V ^ m • (⊤ : Submodule Γ(X, V.1) Γ(F, V.1))) ⊓
      (idealPowerAnnihilator I.unitSubmodule F N).toSubmodule.obj (op V.1) := ⟨hmul, hann⟩
  rw [hm N V, Submodule.mem_bot] at hinf
  exact hinf

/-! ### `Iᵐ F` and `F` away from the support of `I` -/

/-- On an open disjoint from the support of `I`, the modules `Iᵐ F` and `F` have the same sections.
-/
theorem submoduleι_app_bijective_of_disjoint_support (I : X.IdealSheafData) (m : ℕ)
    (F : X.Modules) {W : X.Opens} (hW : Disjoint (W : Set X) (I.support : Set X)) :
    Function.Bijective (ConcreteCategory.hom
      ((submoduleι (idealPowerMultiple I m F)).app W)) := by
  have htop : (idealPowerMultiple I m F).toSubmodule.obj (op W) = ⊤ :=
    idealPowerMultiple_obj_eq_top_of_disjoint_support I m F hW le_rfl
  exact ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, htop ▸ Submodule.mem_top⟩, rfl⟩⟩

/-! ### Extension of sections -/

/-- On a locally Noetherian scheme the ideals of a quasi-coherent sheaf of ideals are finitely
generated. -/
theorem idealSheafData_ideal_fg [AlgebraicGeometry.IsLocallyNoetherian X] (I : X.IdealSheafData)
    (V : X.affineOpens) : (I.ideal V).FG :=
  let : IsNoetherianRing Γ(X, V.1) := AlgebraicGeometry.IsLocallyNoetherian.component_noetherian V
  IsNoetherian.noetherian _

/-! ### Sections of a quasi-coherent module come from coherent modules -/

/-- The compatible family of the restrictions of a global section. -/
noncomputable def sectionsOfTop (M : X.Modules) (t : Γ(M, ⊤)) : M.sections :=
  M.val.sectionsMk (fun V ↦ M.val.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op t)
    (by
      intro V W g
      change M.val.presheaf.map g
          (M.val.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op t) = _
      exact (M.val.presheaf.map_comp_apply _ g t).symm.trans
        (congrArg (fun j ↦ M.val.presheaf.map j t) (Subsingleton.elim _ _)))

/-- The member over `X` of the family of a global section `t` is `t`. -/
theorem sectionsOfTop_val_top (M : X.Modules) (t : Γ(M, ⊤)) :
    (sectionsOfTop M t).val (op ⊤) = t := by
  change M.val.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op t = t
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op ⊤)) t

/-- Every global section of a quasi-coherent module lies in a quasi-coherent submodule of finite
type. -/
theorem exists_finiteType_subobject_app_top_eq {Y : Scheme.{u}} (F : Y.Modules)
    [F.IsQuasicoherent] (s : Γ(F, ⊤)) :
    ∃ K : Subobject F, (K : Y.Modules).IsQuasicoherent ∧ (K : Y.Modules).IsFiniteType ∧
      ∃ k : Γ((K : Y.Modules), ⊤), K.arrow.app ⊤ k = s := by
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let _ : O.IsQuasicoherent := (unit_isQuasicoherent_and_isFiniteType (X := Y)).1
  let _ : O.IsFiniteType := (unit_isQuasicoherent_and_isFiniteType (X := Y)).2
  let f : O ⟶ F := F.unitHomEquiv.symm (sectionsOfTop F s)
  refine ⟨imageSubobject f, imageSubobject_isQuasicoherent f, imageSubobject_isFiniteType f,
    (factorThruImageSubobject f).app ⊤ (1 : Γ(Y, ⊤)), ?_⟩
  refine (congrArg (fun q : O ⟶ F ↦ q.app ⊤ (1 : Γ(Y, ⊤)))
    (imageSubobject_arrow_comp f)).trans ?_
  have h := SheafOfModules.unitHomEquiv_apply_coe F f (op ⊤)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (sectionsOfTop_val_top F s)

/-- On a Noetherian scheme every section of a quasi-coherent module `F` over an open `U` is the
image of a section over `U` of a coherent module `G ⟶ F`. -/
theorem exists_isCoherent_app_eq [AlgebraicGeometry.IsNoetherian X]
    (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens) (hU : IsCompact (U : Set X))
    (s : Γ(F, U)) :
    ∃ (G : X.Modules) (ι : G ⟶ F) (t : Γ(G, U)),
      _root_.SheafOfModules.IsCoherent G ∧ ι.app U t = s := by
  classical
  let Fw : U.toScheme.Modules := F.restrict U.ι
  let sTop : Γ(Fw, ⊤) := (AlgebraicGeometry.restrictTopIso F U).inv s
  obtain ⟨K, _, _, k, hk⟩ := exists_finiteType_subobject_app_top_eq Fw sTop
  obtain ⟨G', hG'qc, hG'ft, e, he⟩ :=
    exists_finiteTypeQuasicoherentSubobject_extension F U hU K
  let w : Γ((G' : X.Modules).restrict U.ι, ⊤) := e.inv.app ⊤ k
  have hw : ((Scheme.Modules.restrictFunctor U.ι).map G'.arrow).app ⊤ w = sTop := by
    have h1 := congrArg
      (fun q : (G' : X.Modules).restrict U.ι ⟶ Fw ↦ q.app ⊤ w) he
    refine h1.trans ?_
    change K.arrow.app ⊤ (e.hom.app ⊤ (e.inv.app ⊤ k)) = sTop
    exact (congrArg (fun q : (K : U.toScheme.Modules) ⟶ (K : U.toScheme.Modules) ↦
      K.arrow.app ⊤ (q.app ⊤ k)) (Iso.inv_hom_id e)).trans hk
  refine ⟨(G' : X.Modules), G'.arrow,
    (AlgebraicGeometry.restrictTopIso (G' : X.Modules) U).hom w, ?_, ?_⟩
  · exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType
      (G' : X.Modules)
  · have h2 := ConcreteCategory.congr_hom
      (AlgebraicGeometry.restrictTopIso_naturality G'.arrow U) w
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hw] at h2
    rw [← h2]
    change (AlgebraicGeometry.restrictTopIso F U).hom
      ((AlgebraicGeometry.restrictTopIso F U).inv s) = s
    exact Iso.inv_hom_id_apply _ _

/-- Every section over the complement of the support of `I` of a coherent module `F` on a Noetherian
scheme is `φ(1)` for some `φ : Iⁿ ⟶ F`. -/
theorem exists_hom_idealPow_app_oneSection_eq_of_isCoherent
    [AlgebraicGeometry.IsNoetherian X]
    (I : X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (s : Γ(F, (I.support.compl : X.Opens))) :
    ∃ (n : ℕ) (φ : idealPow I n ⟶ F),
      φ.app (I.support.compl : X.Opens) (oneSection I n) = s := by
  have hqc : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  obtain ⟨m, hm⟩ := exists_noIdealTorsion_idealPowerMultiple I F
  obtain ⟨s', hs'⟩ := (submoduleι_app_bijective_of_disjoint_support I m F
    (W := (I.support.compl : X.Opens)) disjoint_compl_left).2 s
  obtain ⟨n, ψ, hψ⟩ := exists_hom_idealPow_app_oneSection_eq I (idealSheafData_ideal_fg I)
    (subMod (idealPowerMultiple I m F)) hm s'
  refine ⟨n, ψ ≫ submoduleι (idealPowerMultiple I m F), ?_⟩
  rw [Scheme.Modules.Hom.comp_app]
  change (submoduleι (idealPowerMultiple I m F)).app _
    (ψ.app (I.support.compl : X.Opens) (oneSection I n)) = s
  rw [hψ]
  exact hs'

/-- Every section over the complement of the support of `I` of a quasi-coherent module `F` on a
Noetherian scheme is `φ(1)` for some `φ : Iⁿ ⟶ F`. -/
theorem exists_hom_idealPow_app_oneSection_eq_of_isQuasicoherent
    [AlgebraicGeometry.IsNoetherian X] (I : X.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] (s : Γ(F, (I.support.compl : X.Opens))) :
    ∃ (n : ℕ) (φ : idealPow I n ⟶ F),
      φ.app (I.support.compl : X.Opens) (oneSection I n) = s := by
  obtain ⟨G, ιG, t, hG, ht⟩ := exists_isCoherent_app_eq F (I.support.compl : X.Opens)
    (NoetherianSpace.isCompact _) s
  have : G.IsCoherent := hG
  obtain ⟨n, φ, hφ⟩ := exists_hom_idealPow_app_oneSection_eq_of_isCoherent I G t
  refine ⟨n, φ ≫ ιG, ?_⟩
  rw [Scheme.Modules.Hom.comp_app]
  change ιG.app (I.support.compl : X.Opens)
    (φ.app (I.support.compl : X.Opens) (oneSection I n)) = s
  rw [hφ]
  exact ht

end DCAG.AlgebraicGeometry.IdealPowerColimit
