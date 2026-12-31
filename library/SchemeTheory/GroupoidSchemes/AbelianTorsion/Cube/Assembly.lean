/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianTorsion/Cube/Assembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenAtUnit
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import SchemeTheory.Descent.TrivialOverBaseCover
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.AssemblyStructureSheaf
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.FibreSubgroup
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenSubgroup

/-!
# The cube module is trivial

Let `k` be an algebraically closed field, `A` an abelian variety over `k`, `L` an invertible
`𝒪_A`-module and `N` its cube module on `A × A × A`. Then `N` is trivial, and the cube relation
([Stacks, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE)) holds for `L`.

## Main results

* `DCAG.Groupoids.isTrivial_cubeModule`: the cube module is trivial.
* `DCAG.Groupoids.cubeClass_eq_zero`: the cube class vanishes.

## References

* [Stacks Project, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
  (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
  (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)

section

variable (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃)
    (t₁₂ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₂ A) L) N₁₂))
    (t₁₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₃ A) L) N₁₃))
    (t₂₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₂ A * cubeProj₃ A) L) N₂₃))

include h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃

/-- If the cube module of `L` is trivial
over `W × U` and `t : Y ⟶ A` factors through `U`, then `D_L(f, g, t) = 0` for all `f, g`. -/
theorem cubeClass_eq_zero_of_isTrivial_pullback_fst (U : A.left.Opens)
    (hU : DCAG.SheafOfModules.IsTrivial (pullback (cubeProj₃ A).left U.ι).presheaf
      (pullback (cubeProj₃ A).left U.ι).ringCatIsSheaf
      ((modulePullback (pullback.fst (cubeProj₃ A).left U.ι).toLRSHom.toShHom).obj
        (cubeModule A L N₁₂ N₁₃ N₂₃)))
    {Y : Over (Spec (.of k))} (f g t : Y ⟶ A) (q : Y.left ⟶ U.toScheme)
    (hq : q ≫ U.ι = t.left) :
    cubeClass L hL f g t = 0 := by
  have hφ := pullbackPicardClass_cubeModule_eq_cubeClass L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
    t₁₂ t₁₃ t₂₃ (lift (lift f g) t)
  simp only [lift_lift_cubeProj₁, lift_lift_cubeProj₂, lift_lift_cubeProj₃] at hφ
  rw [← hφ]
  have hw : (lift (lift f g) t).left ≫ (cubeProj₃ A).left = q ≫ U.ι := by
    rw [hq, ← Over.comp_left, lift_lift_cubeProj₃]
  let m : Y.left ⟶ pullback (cubeProj₃ A).left U.ι :=
    pullback.lift (lift (lift f g) t).left q hw
  have hm : (lift (lift f g) t).left = m ≫ pullback.fst (cubeProj₃ A).left U.ι :=
    (pullback.lift_fst _ _ _).symm
  have hN := isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
  rw [hm, DCAG.SheafOfModules.pullbackPicardClass_comp m
    (pullback.fst (cubeProj₃ A).left U.ι) _ hN
    (have := hN; DCAG.RingedSpace.modulePullback_isInvertible _ _),
    DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff]
  exact ⟨(modulePullback m.toLRSHom.toShHom).mapIso hU.some ≪≫
    modulePullbackObjUnitIso m.toLRSHom.toShHom⟩

end

/-- The unit has an open neighborhood `U` with `D_L(f, g, t) = 0`
whenever `t` factors through `U`. -/
private theorem exists_opens_cubeClass_eq_zero [IsAlgClosed k]
    [AlgebraicGeometry.IsAbelianVariety k A] :
    ∃ U : A.left.Opens, η[A].left (IsLocalRing.closedPoint k) ∈ U ∧
      ∀ {Y : Over (Spec (.of k))} (f g t : Y ⟶ A) (q : Y.left ⟶ U.toScheme),
        q ≫ U.ι = t.left → cubeClass L hL f g t = 0 := by
  obtain ⟨N₁₂, N₁₃, N₂₃, h₁₂, h₁₃, h₂₃, t₁₂, t₁₃, t₂₃⟩ :=
    exists_isTrivial_schemeTensor_pullbackOver_mul L hL
  obtain ⟨U, heU, hU⟩ := exists_opens_isTrivial_of_isTrivial_cubeFace A _
    (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃)
    (isTrivial_cubeModule_cubeFace₁ A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃)
    (isTrivial_cubeModule_cubeFace₂ A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃)
    (isTrivial_cubeModule_cubeFace₃ A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃)
  exact ⟨U, heU, cubeClass_eq_zero_of_isTrivial_pullback_fst L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
    t₁₂ t₁₃ t₂₃ U hU⟩

/-- The cube class of `L` vanishes at every `k`-point. -/
theorem isCubeTrivialAt [IsAlgClosed k] [AlgebraicGeometry.IsAbelianVariety k A]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    IsCubeTrivialAt L hL a := by
  have : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  obtain ⟨U, heU, hU⟩ := exists_opens_cubeClass_eq_zero L hL
  refine forall_of_mul_of_isOpen (IsCubeTrivialAt L hL) (fun _ _ ha hb ↦ ha.mul L hL hb) U heU
    (fun b hb B f g ↦ ?_) a
  have hr : Set.range b.left ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) x _
    rw [Scheme.Opens.range_ι, hx]
    exact hb
  refine hU f g (toUnit B ≫ b) (B.hom ≫ IsOpenImmersion.lift U.ι b.left hr) ?_
  rw [Category.assoc, IsOpenImmersion.lift_fac, Over.comp_left, Over.toUnit_left]

/-- Translation by `a⁻¹` maps the `k`-point `a` to the unit. -/
private theorem comp_translate_inv (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    a ≫ translate a⁻¹ = η[A] := by
  rw [comp_translate, Subsingleton.elim (toUnit _) (𝟙 _), Category.id_comp, mul_inv_cancel,
    Hom.one_def, Subsingleton.elim (toUnit _) (𝟙 _), Category.id_comp]

/-- A morphism `f` is its translate by `a⁻¹`, translated by `a`. -/
private theorem comp_translate_inv_mul {Y : Over (Spec (.of k))} (f : Y ⟶ A)
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (f ≫ translate a⁻¹) * (toUnit Y ≫ a) = f := by
  rw [comp_translate, mul_assoc, ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one, mul_one]

section

variable (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃)
    (t₁₂ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₂ A) L) N₁₂))
    (t₁₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₃ A) L) N₁₃))
    (t₂₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₂ A * cubeProj₃ A) L) N₂₃))

include h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃

/-- If the cube class of `L` vanishes at `a` and that of `t_a^*L` over the open `U`, then the cube
module of `L` is trivial over `A × A × (U + a)`. -/
private theorem isTrivial_cubeModule_translate_preimage [IsCommMonObj A]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) (ha : IsCubeTrivialAt L hL a) (U : A.left.Opens)
    (hU : ∀ {Y : Over (Spec (.of k))} (f g t : Y ⟶ A) (q : Y.left ⟶ U.toScheme),
      q ≫ U.ι = t.left → cubeClass (pullbackOver (translate a) L)
        (isInvertible_pullbackOver (translate a) L hL) f g t = 0) :
    DCAG.SheafOfModules.IsTrivial
      (pullback (cubeProj₃ A).left ((translate a⁻¹).left ⁻¹ᵁ U).ι).presheaf
      (pullback (cubeProj₃ A).left ((translate a⁻¹).left ⁻¹ᵁ U).ι).ringCatIsSheaf
      ((modulePullback (pullback.fst (cubeProj₃ A).left
        ((translate a⁻¹).left ⁻¹ᵁ U).ι).toLRSHom.toShHom).obj (cubeModule A L N₁₂ N₁₃ N₂₃)) := by
  have hN := isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
  let V := (translate a⁻¹).left ⁻¹ᵁ U
  let ψ : Over.mk (pullback.fst (cubeProj₃ A).left V.ι ≫ (cubeObj A).hom) ⟶ cubeObj A :=
    Over.homMk (pullback.fst (cubeProj₃ A).left V.ι) rfl
  have hψ : ψ.left = pullback.fst (cubeProj₃ A).left V.ι := rfl
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _ hN]
  change pullbackPicardClass ψ.left _ hN = 0
  rw [pullbackPicardClass_cubeModule_eq_cubeClass L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃ ψ,
    ← comp_translate_inv_mul (ψ ≫ cubeProj₃ A) a, ← cubeClass_translate L hL ha]
  refine hU _ _ _
    (pullback.snd (cubeProj₃ A).left V.ι ≫ (translate a⁻¹).left.resLE U V le_rfl) ?_
  rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, ← pullback.condition,
    Over.comp_left, Over.comp_left, hψ]

include hL in
/-- Every `k`-point of `A` has an open neighborhood `V` such that the
cube module of `L` is trivial over `A × A × V`. -/
private theorem exists_isTrivial_cubeModule_nhds [IsAlgClosed k]
    [AlgebraicGeometry.IsAbelianVariety k A] (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    ∃ V : A.left.Opens, a.left (IsLocalRing.closedPoint k) ∈ V ∧
      DCAG.SheafOfModules.IsTrivial (pullback (cubeProj₃ A).left V.ι).presheaf
        (pullback (cubeProj₃ A).left V.ι).ringCatIsSheaf
        ((modulePullback (pullback.fst (cubeProj₃ A).left V.ι).toLRSHom.toShHom).obj
          (cubeModule A L N₁₂ N₁₃ N₂₃)) := by
  have : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  obtain ⟨U, heU, hU⟩ := exists_opens_cubeClass_eq_zero (pullbackOver (translate a) L)
    (isInvertible_pullbackOver (translate a) L hL)
  refine ⟨(translate a⁻¹).left ⁻¹ᵁ U, ?_, isTrivial_cubeModule_translate_preimage L hL N₁₂ N₁₃ N₂₃
    h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃ a (isCubeTrivialAt L hL a) U hU⟩
  change (a ≫ translate a⁻¹).left (IsLocalRing.closedPoint k) ∈ U
  rwa [comp_translate_inv]

include hL in
/-- The cube module of `L` is trivial along the section `x ↦ (e, e, x)` of the third
projection. -/
private theorem isTrivial_pullback_lift_one_cubeModule :
    DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
      (pullbackOver (lift (lift 1 1) (𝟙 A)) (cubeModule A L N₁₂ N₁₃ N₂₃)) := by
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff (lift (lift 1 1) (𝟙 A)).left _
      (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃),
    pullbackPicardClass_cubeModule_eq_cubeClass L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃]
  simp only [lift_lift_cubeProj₁, lift_lift_cubeProj₂, lift_lift_cubeProj₃, cubeClass_def,
    one_mul, pullbackPicardClass_one L hL]
  abel

include hL in
/-- The cube module of `L` is trivial. -/
theorem isTrivial_cubeModule [IsAlgClosed k] [AlgebraicGeometry.IsAbelianVariety k A] :
    DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf (cubeObj A).left.ringCatIsSheaf
      (cubeModule A L N₁₂ N₁₃ N₂₃) := by
  have := isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
  choose V hV hVt using exists_isTrivial_cubeModule_nhds L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
    t₁₂ t₁₃ t₂₃
  have htop := eq_top_of_forall_comp_mem (⨆ a, V a) fun a ↦ Opens.mem_iSup.2 ⟨a, hV a⟩
  refine AlgebraicGeometry.SheafOfModules.isTrivial_of_isTrivial_modulePullback_fst_ι
    (cubeProj₃ A).left (isIso_structureSheafHom_cubeProj₃ A)
    (lift (lift 1 1) (𝟙 A) : A ⟶ cubeObj A).left
    (by rw [← Over.comp_left, lift_lift_cubeProj₃, Over.id_left]) _
    (isTrivial_pullback_lift_one_cubeModule L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃) fun z ↦ ?_
  obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (htop ▸ trivial : z ∈ ⨆ a, V a)
  exact ⟨V a, ha, hVt a⟩

end

/-- The cube class vanishes: `D_L(f, g, t) = 0` in `Pic(B)` for all
`f, g, t : B ⟶ A`. -/
theorem cubeClass_eq_zero [IsAlgClosed k] [AlgebraicGeometry.IsAbelianVariety k A]
    {B : Over (Spec (.of k))} (f g t : B ⟶ A) : cubeClass L hL f g t = 0 := by
  obtain ⟨N₁₂, N₁₃, N₂₃, h₁₂, h₁₃, h₂₃, t₁₂, t₁₃, t₂₃⟩ :=
    exists_isTrivial_schemeTensor_pullbackOver_mul L hL
  have htriv := isTrivial_cubeModule L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ t₁₂ t₁₃ t₂₃
  have h0 := pullbackPicardClass_cubeModule_eq_cubeClass L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
    t₁₂ t₁₃ t₂₃ (𝟙 (cubeObj A))
  rw [Over.id_left, DCAG.SheafOfModules.pullbackPicardClass_id,
    (DCAG.SheafOfModules.picardClass_eq_zero_iff _ _ _
      (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃)).mpr htriv] at h0
  simpa only [← Category.assoc, Category.comp_id, lift_lift_cubeProj₁, lift_lift_cubeProj₂,
    lift_lift_cubeProj₃] using cubeClass_comp_eq_zero L hL h0.symm (lift (lift f g) t)

end DCAG.Groupoids

end
