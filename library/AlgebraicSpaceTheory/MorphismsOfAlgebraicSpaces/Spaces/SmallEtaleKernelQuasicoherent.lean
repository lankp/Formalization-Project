/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleKernelQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineKernelBaseChange
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import SchemeTheory.ConstructionsOfSchemes.SheafComplexLocality.Basic

/-!
# Kernels of quasi-coherent modules on an algebraic space

The kernel of a morphism of quasi-coherent modules on an algebraic space is quasi-coherent.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04CK](https://stacks.math.columbia.edu/tag/04CK)
* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace Module.BaseChange

/-- An injective linear map whose image is the kernel of `g` identifies its source with the kernel
of `g`. -/
private noncomputable def equivKerOfKernelData {R K M N : Type*} [CommRing R]
    [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [Module R K] [Module R M] [Module R N]
    (g : M →ₗ[R] N) (j : K →ₗ[R] M)
    (hz : ∀ x, g (j x) = 0) (hj : Function.Injective j) (hk : ∀ z, g z = 0 → ∃ x, j x = z) :
    K ≃ₗ[R] LinearMap.ker g :=
  LinearEquiv.ofBijective (j.codRestrict (LinearMap.ker g) fun x ↦ LinearMap.mem_ker.mpr (hz x))
    ⟨fun _ _ hab ↦ hj (congrArg Subtype.val hab),
      fun y ↦ (hk y.1 (LinearMap.mem_ker.mp y.2)).imp fun _ hx ↦ Subtype.ext hx⟩

/-- Flat base change commutes with kernels: if the base change maps of `MT ⟶ MW` and `NT ⟶ NW` are
bijective, then so is that of the kernels `KT ⟶ KW`. -/
theorem bijective_liftBaseChange_of_kernelData
    {A Bc : Type*} [CommRing A] [CommRing Bc] [Algebra A Bc] [Module.Flat A Bc]
    {MT MW NT NW KT KW : Type*}
    [AddCommGroup MT] [Module A MT]
    [AddCommGroup MW] [Module A MW] [Module Bc MW] [IsScalarTower A Bc MW]
    [AddCommGroup NT] [Module A NT]
    [AddCommGroup NW] [Module A NW] [Module Bc NW] [IsScalarTower A Bc NW]
    [AddCommGroup KT] [Module A KT]
    [AddCommGroup KW] [Module A KW] [Module Bc KW] [IsScalarTower A Bc KW]
    {rM : MT →ₗ[A] MW} {rN : NT →ₗ[A] NW} {rK : KT →ₗ[A] KW}
    (hM : Function.Bijective (rM.liftBaseChange Bc))
    (hN : Function.Bijective (rN.liftBaseChange Bc))
    (gT : MT →ₗ[A] NT) (gW : MW →ₗ[Bc] NW)
    (jT : KT →ₗ[A] MT) (jW : KW →ₗ[Bc] MW)
    (hzT : ∀ x, gT (jT x) = 0) (hzW : ∀ y, gW (jW y) = 0)
    (hjT : Function.Injective jT) (hjW : Function.Injective jW)
    (hkT : ∀ z, gT z = 0 → ∃ x, jT x = z) (hkW : ∀ z, gW z = 0 → ∃ y, jW y = z)
    (hng : ∀ x, rN (gT x) = gW (rM x)) (hnj : ∀ x, jW (rK x) = rM (jT x)) :
    Function.Bijective (rK.liftBaseChange Bc) := by
  have hmem : ∀ x : LinearMap.ker gT, rM (x : MT) ∈ LinearMap.ker gW := fun x ↦ by
    rw [LinearMap.mem_ker, ← hng, LinearMap.mem_ker.mp x.2, map_zero]
  let kap : LinearMap.ker gT →ₗ[A] LinearMap.ker gW :=
    { toFun := fun x ↦ ⟨rM (x : MT), hmem x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add rM (x : MT) (y : MT))
      map_smul' := fun c x ↦ Subtype.ext (map_smul rM c (x : MT)) }
  have hbij := bijective_liftBaseChange_ker A Bc gT gW rM rN hng hM hN kap fun _ ↦ rfl
  refine bijective_liftBaseChange_of_comm rK kap
    (equivKerOfKernelData gT jT hzT hjT hkT) (equivKerOfKernelData gW jW hzW hjW hkW)
    (fun n ↦ Subtype.ext (hnj n)) hbij

end Module.BaseChange

namespace SheafOfModules

universe w v r m t

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The map on the universe-lifted sections over `U` of a morphism of sheaves of modules. -/
def uliftForPresentationApp {M N : SheafOfModules.{m} R} (φ : M ⟶ N) (U : Cᵒᵖ) :
    (uliftForPresentation.{w, v, r, m, t} M).val.obj U →ₗ[R.obj.obj U]
      (uliftForPresentation.{w, v, r, m, t} N).val.obj U where
  toFun x := ULift.up (φ.val.app U x.down)
  map_add' x y := congrArg ULift.up (map_add (φ.val.app U).hom x.down y.down)
  map_smul' c x := congrArg ULift.up (map_smul (φ.val.app U).hom c x.down)

/-- The map on universe-lifted sections commutes with restriction. -/
theorem uliftForPresentationApp_map_apply {M N : SheafOfModules.{m} R} (φ : M ⟶ N) {U U' : Cᵒᵖ}
    (h : U ⟶ U') (x : (uliftForPresentation.{w, v, r, m, t} M).val.obj U) :
    (uliftForPresentation.{w, v, r, m, t} N).val.map h (uliftForPresentationApp φ U x) =
      uliftForPresentationApp φ U' ((uliftForPresentation.{w, v, r, m, t} M).val.map h x) :=
  congrArg ULift.up (PresheafOfModules.naturality_apply φ.val h x.down).symm

end SheafOfModules

universe m u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

namespace SmallEtale

/-- The composite `ker f ⟶ M ⟶ N` is zero on universe-lifted sections. -/
theorem uliftApp_over_kernel_eq_zero {M N : Modules.{u, max (u + 1) m} B S hS F hF} (f : M ⟶ N)
    (V : (smallEtaleRingedSite B S hS F hF).C) (W : (Over V)ᵒᵖ)
    (x : (SheafOfModules.uliftForPresentation.{u + 1, u, u, max (u + 1) m, u + 1}
      ((kernel f).over V)).val.obj W) :
    SheafOfModules.uliftForPresentationApp (f.over V) W
      (SheafOfModules.uliftForPresentationApp ((kernel.ι f).over V) W x) = 0 :=
  congrArg ULift.up (DCAG.SheafOfModules.ComplexLocality.app_kernel_ι_app f (op W.unop.left) x.down)

/-- The inclusion `ker f ⟶ M` is injective on universe-lifted sections. -/
theorem uliftApp_over_kernel_injective {M N : Modules.{u, max (u + 1) m} B S hS F hF} (f : M ⟶ N)
    (V : (smallEtaleRingedSite B S hS F hF).C) (W : (Over V)ᵒᵖ) :
    Function.Injective (fun x : (SheafOfModules.uliftForPresentation.{u + 1, u, u,
        max (u + 1) m, u + 1} ((kernel f).over V)).val.obj W ↦
      SheafOfModules.uliftForPresentationApp ((kernel.ι f).over V) W x) := fun _ _ hab ↦
  ULift.down_injective
    (DCAG.SheafOfModules.injective_app_kernel_ι f (op W.unop.left) (congrArg ULift.down hab))

/-- A universe-lifted section of `M` that `f` maps to zero is a section of `ker f`. -/
theorem uliftApp_over_exists_kernel {M N : Modules.{u, max (u + 1) m} B S hS F hF} (f : M ⟶ N)
    (V : (smallEtaleRingedSite B S hS F hF).C) (W : (Over V)ᵒᵖ)
    (z : (SheafOfModules.uliftForPresentation.{u + 1, u, u, max (u + 1) m, u + 1}
      (M.over V)).val.obj W)
    (hz : SheafOfModules.uliftForPresentationApp (f.over V) W z = 0) :
    ∃ x, SheafOfModules.uliftForPresentationApp ((kernel.ι f).over V) W x = z := by
  obtain ⟨w, hw⟩ := SheafOfModules.exists_kernel_val_app.{u + 1, u, u, max (u + 1) m} f
    (op W.unop.left) z.down (congrArg ULift.down hz)
  exact ⟨ULift.up w, ULift.down_injective hw⟩

section Sections

variable {V : (smallEtaleRingedSite B S hS F hF).C}
  (X : SheafOfModules.{max (u + 1) m} (((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V)) (W : Over V)

/-- The sections over `W` are a module over the functions on `W`. -/
private abbrev moduleSections :
    Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left), ⊤)
      (X.val.obj (op W)) :=
  inferInstanceAs (Module ((((DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op W)) (X.val.obj (op W)))

/-- The sections over `V` are a module over the functions on `V`. -/
private abbrev moduleSectionsTop :
    Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V), ⊤)
      (X.val.obj (op (Over.mk (𝟙 V)))) :=
  moduleSections B S hS F hF X (Over.mk (𝟙 V))

/-- The functions on `W` are an algebra over those on `V`. -/
private noncomputable abbrev algebraFunctions :
    Algebra Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V), ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left), ⊤) :=
  RingHom.toAlgebra ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map
    (Over.mkIdTerminal.from W : W ⟶ Over.mk (𝟙 V)).left)).appTop.hom

/-- The sections over `W` are a module over the functions on `V`. -/
private noncomputable abbrev moduleSectionsRestrict :
    Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V), ⊤)
      (X.val.obj (op W)) :=
  let _ := moduleSections B S hS F hF X W
  let _ := algebraFunctions B S hS F hF W
  Module.compHom _ (algebraMap
    Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V), ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left), ⊤))

/-- The two module structures on the sections over `W` are compatible. -/
private theorem isScalarTower_moduleSections :
    let _ := moduleSections B S hS F hF X W
    let _ := moduleSectionsRestrict B S hS F hF X W
    let _ := algebraFunctions B S hS F hF W
    IsScalarTower Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V), ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left), ⊤)
      (X.val.obj (op W)) := by
  intro _ _ _
  exact IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The restriction of sections from `V` to `W` is linear over the functions on `V`. -/
private noncomputable abbrev sectionsRestriction :
    let _ := moduleSectionsTop B S hS F hF X
    let _ := moduleSectionsRestrict B S hS F hF X W
    X.val.obj (op (Over.mk (𝟙 V))) →ₗ[Γ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj V), ⊤)] X.val.obj (op W) :=
  let _ := moduleSectionsTop B S hS F hF X
  let _ := moduleSectionsRestrict B S hS F hF X W
  { toFun := fun n ↦ X.val.map (Over.mkIdTerminal.from W).op n
    map_add' := map_add (X.val.map (Over.mkIdTerminal.from W).op).hom
    map_smul' := fun c n ↦ (X.val.map_smul (Over.mkIdTerminal.from W).op c n).symm ▸ rfl }

end Sections

/-- Let `V` be an affine étale chart and `f : M ⟶ N` a morphism of modules. If the sections of `M`
and `N` over certain affine objects over `V` are the base change of the sections over `V`, then so
are those of `ker f`. -/
theorem hasSectionBaseChangeOn_kernel {V : (smallEtaleRingedSite B S hS F hF).C}
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V)))
    {M N : Modules.{u, max (u + 1) m} B S hS F hF} (f : M ⟶ N) {Q : Over V → Prop}
    (hQ : ∀ W : Over V, Q W → IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W.left)))
    (hM : HasSectionBaseChangeOn B S hS F hF
      (SheafOfModules.uliftForPresentation.{u + 1, u, u, max (u + 1) m, u + 1} (M.over V)) Q)
    (hN : HasSectionBaseChangeOn B S hS F hF
      (SheafOfModules.uliftForPresentation.{u + 1, u, u, max (u + 1) m, u + 1} (N.over V)) Q) :
    HasSectionBaseChangeOn B S hS F hF
      (SheafOfModules.uliftForPresentation.{u + 1, u, u, max (u + 1) m, u + 1}
        ((kernel f).over V)) Q := by
  intro W hQW mKT mKW algW mKWA twKW
  have hflat := SmallEtale.flat_gamma_of_isAffine B S hS F (U := W.left) (W := V)
    (Over.mkIdTerminal.from W : W ⟶ Over.mk (𝟙 V)).left (hQ W hQW) hV rfl
  let _ := fun X ↦ moduleSectionsTop.{m, u} B S hS F hF (V := V) X
  let _ := fun X ↦ moduleSections.{m, u} B S hS F hF X W
  let _ := fun X ↦ moduleSectionsRestrict.{m, u} B S hS F hF X W
  have _ := fun X ↦ isScalarTower_moduleSections.{m, u} B S hS F hF X W
  let res := fun X ↦ sectionsRestriction B S hS F hF X W
  exact Module.BaseChange.bijective_liftBaseChange_of_kernelData
    (rM := res (SheafOfModules.uliftForPresentation.{u + 1, u, u, max (u + 1) m, u + 1} (M.over V)))
    (rN := res (SheafOfModules.uliftForPresentation.{u + 1, u, u, max (u + 1) m, u + 1} (N.over V)))
    (show Function.Bijective ((res _).liftBaseChange _) from hM W hQW)
    (show Function.Bijective ((res _).liftBaseChange _) from hN W hQW)
    (SheafOfModules.uliftForPresentationApp (f.over V) (op (Over.mk (𝟙 V))))
    (SheafOfModules.uliftForPresentationApp (f.over V) (op W))
    (SheafOfModules.uliftForPresentationApp ((kernel.ι f).over V) (op (Over.mk (𝟙 V))))
    (SheafOfModules.uliftForPresentationApp ((kernel.ι f).over V) (op W))
    (uliftApp_over_kernel_eq_zero B S hS F hF f V (op (Over.mk (𝟙 V))))
    (uliftApp_over_kernel_eq_zero B S hS F hF f V (op W))
    (uliftApp_over_kernel_injective B S hS F hF f V (op (Over.mk (𝟙 V))))
    (uliftApp_over_kernel_injective B S hS F hF f V (op W))
    (uliftApp_over_exists_kernel B S hS F hF f V (op (Over.mk (𝟙 V))))
    (uliftApp_over_exists_kernel B S hS F hF f V (op W))
    (fun x ↦ SheafOfModules.uliftForPresentationApp_map_apply (f.over V)
      (Over.mkIdTerminal.from W : W ⟶ Over.mk (𝟙 V)).op x)
    (fun x ↦ (SheafOfModules.uliftForPresentationApp_map_apply ((kernel.ι f).over V)
      (Over.mkIdTerminal.from W : W ⟶ Over.mk (𝟙 V)).op x).symm)

end SmallEtale

/-- The kernel of a morphism of quasi-coherent modules has a global presentation on every affine
étale chart. -/
theorem hasGlobalPresentation_over_kernel {M N : Modules.{u, max (u + 1) m} B S hS F hF}
    (f : M ⟶ N) (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)
    (V : (smallEtaleRingedSite B S hS F hF).C)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V))) :
    ((kernel f).over V).HasGlobalPresentation := by
  obtain ⟨k, Z, gZ, hcov, hZaff, hbcM, hbcN⟩ :=
    SmallEtale.exists_hasSectionBaseChangeOn_pair_of_isQuasicoherentOnSite B S hS F hF M N
      hM hN V hV
  exact SmallEtale.hasGlobalPresentation_of_hasSectionBaseChangeOn B S hS F hF
    ((kernel f).over V) hV gZ hcov
    (SmallEtale.hasSectionBaseChangeOn_kernel B S hS F hF hV f (fun _ hW ↦ hW.1) hbcM hbcN)

/-- The kernel of a morphism of quasi-coherent modules on an algebraic space is quasi-coherent. -/
theorem kernel_isQuasicoherentOnSite {M N : Modules.{u, max (u + 1) m} B S hS F hF} (f : M ⟶ N)
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (kernel f).IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.isQuasicoherentOnSite_of_coversTop_hasGlobalPresentation (kernel f)
    (SmallEtale.coversTop_affineCharts B S hS F)
    fun V ↦ hasGlobalPresentation_over_kernel B S hS F hF f hM hN V.1 V.2

/-- The quasi-coherent modules on an algebraic space are closed under kernels. -/
theorem isClosedUnderKernels :
    ObjectProperty.IsClosedUnderKernels
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, max (u + 1) m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact ObjectProperty.prop_of_iso _ (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hk)
      (kernel_isQuasicoherentOnSite B S hS F hF f hf.1 hf.2)

end AlgebraicGeometry.Space

end
