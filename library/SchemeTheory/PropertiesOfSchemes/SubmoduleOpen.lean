/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SubmoduleOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic

/-!
# Submodules of a module on a scheme and their sections

## Main definitions

* `AlgebraicGeometry.imageSubmodule`: the image of a morphism of modules, as the kernel of the
  projection to the cokernel

## Main results

* `AlgebraicGeometry.imageSubmodule_obj`: the sections of the image of a monomorphism are the images
  of sections.
* `AlgebraicGeometry.isQuasicoherent_imageSubmodule`: the image of a morphism of quasi-coherent
  modules is quasi-coherent.
* `AlgebraicGeometry.isIso_restrictFunctor_map_of_range_le`: a morphism that is an isomorphism on
  the opens in `V` is one after restriction to `V`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w u

namespace AlgebraicGeometry

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A section maps to zero in the cokernel of a monomorphism if and only if it is the image of a
section. -/
theorem cokernel_π_val_app_eq_zero_iff {M N : X.Modules} (p : M ⟶ N) (hp : Mono p)
    (U : X.Opens) (s : Γ(N, U)) :
    (cokernel.π (C := X.Modules) p).val.app (op U) s = 0 ↔
      ∃ t : Γ(M, U), (p.val.app (op U)) t = s := by
  let T : X.Modules ⥤ ModuleCat Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let _ : T.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let _ : PreservesFiniteLimits T :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op U)
  have hh := (ShortComplex.moduleCat_exact_iff _).mp
    ((ShortComplex.exact_cokernel (C := X.Modules) p).map_of_mono_of_preservesKernel T
      inferInstance inferInstance)
  refine ⟨hh s, ?_⟩
  rintro ⟨t, rfl⟩
  exact congrArg (fun f : M ⟶ cokernel (C := X.Modules) p ↦ f.val.app (op U) t)
    (cokernel.condition (C := X.Modules) p)

/-- The image of a morphism of modules: the sections that map to zero in the cokernel. -/
def imageSubmodule {M N : X.Modules} (p : M ⟶ N) : N.Submodule :=
  DCAG.Algebraization.kernelSubmodule (cokernel.π (C := X.Modules) p)

/-- The sections of the image of a monomorphism over an open are the images of sections over it. -/
theorem imageSubmodule_obj {M N : X.Modules} (p : M ⟶ N) (hp : Mono p) (U : X.Opens) :
    (imageSubmodule p).toSubmodule.obj (op U) = LinearMap.range (p.val.app (op U)).hom := by
  rw [imageSubmodule, DCAG.Algebraization.kernelSubmodule_toSubmodule_obj]
  ext s
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  exact cokernel_π_val_app_eq_zero_iff p hp U s

/-- The kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
private theorem isQuasicoherent_kernelSubmodule {M N : X.Modules} (ψ : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (DCAG.Algebraization.kernelSubmodule ψ).toSheafOfModules.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (DCAG.Algebraization.kernelSubmoduleIso ψ).symm
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel _)

/-- The image of a morphism of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_imageSubmodule {M N : X.Modules} (p : M ⟶ N) [M.IsQuasicoherent]
    [N.IsQuasicoherent] : (imageSubmodule p).toSheafOfModules.IsQuasicoherent :=
  isQuasicoherent_kernelSubmodule _

/-- A section lies in an infimum of submodules if and only if it lies in each of them. -/
theorem mem_iInf_submodule_obj {M : X.Modules} {I : Type w} (N : I → M.Submodule)
    (W : (Opens X)ᵒᵖ) (s : M.val.obj W) :
    s ∈ (⨅ i, N i).toSubmodule.obj W ↔ ∀ i, s ∈ (N i).toSubmodule.obj W := by
  rw [SheafOfModules.Submodule.toSubmodule_iInf, iInf, PresheafOfModules.Submodule.sInf_obj]
  simp [_root_.Submodule.mem_iInf]

/-- A section lies in the kernel of a morphism if and only if the morphism maps it to zero. -/
theorem mem_kernelSubmodule_iff {M N : X.Modules} (f : M ⟶ N) (W : X.Opens) (s : Γ(M, W)) :
    s ∈ (DCAG.Algebraization.kernelSubmodule f).toSubmodule.obj (op W) ↔
      (f.val.app (op W)) s = 0 := by
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj]
  exact Iff.rfl

/-- The sections of a submodule are the image of the sections of its inclusion. -/
theorem range_submodule_ι_app {M : X.Modules} (P : M.Submodule) (W : X.Opens) :
    LinearMap.range (P.ι.val.app (op W)).hom = P.toSubmodule.obj (op W) :=
  _root_.Submodule.range_subtype _

/-- Let `g` be a morphism that is an isomorphism on the sections over every open in `V`. Its
restriction along an open immersion with image in `V` is an isomorphism. -/
theorem isIso_restrictFunctor_map_of_range_le {Z : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    (f : Z ⟶ X) [IsOpenImmersion f] {V : X.Opens} (hf : Set.range f.base ⊆ (V : Set X))
    (h : ∀ W : X.Opens, W ≤ V → IsIso (g.app W)) :
    IsIso ((Scheme.Modules.restrictFunctor f).map g) := by
  apply isIso_of_isIso_app
  intro W
  change IsIso (g.app (f ''ᵁ W))
  refine h _ fun x hx ↦ ?_
  obtain ⟨y, -, rfl⟩ := hx
  exact hf ⟨y, rfl⟩

end AlgebraicGeometry
