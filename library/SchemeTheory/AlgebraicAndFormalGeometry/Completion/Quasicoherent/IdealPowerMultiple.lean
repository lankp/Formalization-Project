/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/IdealPowerMultiple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule

/-!
# The submodule `I ^ n F` is quasi-coherent

## Main results

* `DCAG.Algebraization.idealPowerMultiple_isQuasicoherent`: `I ^ n F` is quasi-coherent if `F` is.

## References

* [Stacks Project, Tag 02O9](https://stacks.math.columbia.edu/tag/02O9)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open TopologicalSpace

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ

/-- The sections `Γ(M, U)` are a module over the sections of `X.ringCatSheaf`. -/
local instance sectionsModuleΓPresheaf {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    Module (X.ringCatSheaf.obj.obj (op U)) Γ(M, U) :=
  inferInstanceAs (Module Γ(X, U) Γ(M, U))

/-- Let `P` be a submodule of `F` through which `a : T ⟶ F` factors. Then the image of `a` is in
`P`. -/
private lemma kernelSubmodule_cokernel_le {X : Scheme.{u}} {T F : X.Modules} (a : T ⟶ F)
    (P : F.Submodule) (e : T ⟶ P.toSheafOfModules) (he : e ≫ P.ι = a) :
    kernelSubmodule (cokernel.π (C := X.Modules) a) ≤ P := by
  let K := kernelSubmodule (cokernel.π (C := X.Modules) a)
  let fac : MonoFactorisation a :=
    { I := P.toSheafOfModules, m := P.ι, m_mono := inferInstance, e := e, fac := he }
  let h := (Abelian.imageStrongEpiMonoFactorisation a).toMonoIsImage
  let k : K.toSheafOfModules ⟶ P.toSheafOfModules :=
    (kernelSubmoduleIso (cokernel.π (C := X.Modules) a)).hom ≫ h.lift fac
  have hk : k ≫ P.ι = K.ι := (Category.assoc _ _ _).trans
    ((congrArg (fun g ↦ (kernelSubmoduleIso (cokernel.π (C := X.Modules) a)).hom ≫ g)
      (h.lift_fac fac)).trans (kernel.lift_ι (C := X.Modules) _ _ _))
  intro U m hm
  have hm' : ((k.val.app U).hom ⟨m, hm⟩).1 = m :=
    congrArg (fun f ↦ (f.val.app U).hom ⟨m, hm⟩) hk
  exact hm' ▸ ((k.val.app U).hom ⟨m, hm⟩).property

/-- The ideal sheaf of `I ^ n`, as a submodule of the structure sheaf. -/
private def powerKernel {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) :=
  kernelSubmodule (SheafOfModules.unitToPushforwardObjUnit (I ^ n).subschemeι.toRingCatSheafHom)

/-- On an affine open `U`, the sections of `powerKernel` are `I(U) ^ n`. -/
private lemma mem_powerKernel_affine {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)
    (U : X.affineOpens) (r : Γ(X, U)) :
    r ∈ (powerKernel I n).toSubmodule.obj (op U.1) ↔ r ∈ I.ideal U ^ n :=
  Iff.of_eq (congrArg (r ∈ ·) ((kernelSubmodule_obj_affine (I ^ n) U).trans
    (congrFun (Scheme.IdealSheafData.ideal_pow I n) U)))

/-- The product of a section of the ideal sheaf of `I ^ n` and one of `F` is in `I ^ n F`. -/
private lemma smul_mem_idealPowerMultiple {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)
    (F : X.Modules) (U : (Opens X)ᵒᵖ) (a : (powerKernel I n).toSheafOfModules.val.obj U)
    (m : F.val.obj U) :
    (show X.presheaf.obj U from a.1) • m ∈ (idealPowerMultiple I n F).toSubmodule.obj U := by
  let P := idealPowerMultiple I n F
  refine mem_submodule_of_affine P U.unop _ fun V i ↦ ?_
  have ha := (mem_powerKernel_affine I n V _).1
    ((powerKernel I n).toSubmodule.map_mem i.op a.property)
  exact Eq.mpr (congrArg (· ∈ P.toSubmodule.obj (op V.1)) (F.val.map_smul i.op a.1 m))
    ((idealPowerMultiple_le_iff I n F P).mp le_rfl V
      (Submodule.smul_mem_smul ha Submodule.mem_top))

/-- `I ^ n F` is in the image of the multiplication `J ⊗ F ⟶ F`, for the ideal sheaf `J` of `I ^ n`.
-/
private lemma idealPowerMultiple_le_kernelSubmodule {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (F : X.Modules) :
    idealPowerMultiple I n F ≤
      kernelSubmodule (cokernel.π (C := X.Modules) (idealAction (powerKernel I n) F)) := by
  let J := powerKernel I n
  let a := idealAction J F
  refine (idealPowerMultiple_le_iff I n F _).2 fun U ↦ Submodule.smul_le.mpr fun r hr m _ ↦ ?_
  have hrJ : r ∈ J.toSubmodule.obj (op U.1) := (mem_powerKernel_affine I n U r).2 hr
  let t := DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace
    J.toSheafOfModules F (op U.1) (⟨r, hrJ⟩ ⊗ₜ[Γ(X, U)] m)
  have ht : a.val.app (op U.1) t = r • m := idealAction_tmul J F _ ⟨r, hrJ⟩ m
  have hz : (cokernel.π (C := X.Modules) a).val.app (op U.1) (a.val.app (op U.1) t) = 0 :=
    congrArg (fun f ↦ (f.val.app (op U.1)).hom t) (cokernel.condition (C := X.Modules) a)
  rw [kernelSubmodule_toSubmodule_obj]
  rwa [ht] at hz

/-- The tensor product of quasi-coherent modules on a scheme is quasi-coherent. -/
private lemma tensor_isQuasicoherent {X : Scheme.{u}}
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.toRingedSpace.sheaf))
    [hF : F.IsQuasicoherent] [hG : G.IsQuasicoherent] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj F).obj G).IsQuasicoherent :=
  AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace F G

/-- If `F` is quasi-coherent, then so is `I ^ n F`. -/
instance idealPowerMultiple_isQuasicoherent {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (F : X.Modules) [hF : F.IsQuasicoherent] :
    (idealPowerMultiple I n F).toSheafOfModules.IsQuasicoherent := by
  let J := powerKernel I n
  have hJ : J.toSheafOfModules.IsQuasicoherent := idealKernel_isQuasicoherent (I ^ n)
  let P := idealPowerMultiple I n F
  let M : X.Modules := ((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj J.toSheafOfModules).obj F
  have : M.IsQuasicoherent :=
    tensor_isQuasicoherent J.toSheafOfModules F (hF := hJ) (hG := hF)
  let a : M ⟶ F := idealAction J F
  have h : kernelSubmodule (cokernel.π (C := X.Modules) a) = P :=
    (kernelSubmodule_cokernel_le a P
      (idealActionLift J F P (smul_mem_idealPowerMultiple I n F))
      (idealActionLift_fac J F P (smul_mem_idealPowerMultiple I n F))).antisymm
      (idealPowerMultiple_le_kernelSubmodule I n F)
  change P.toSheafOfModules.IsQuasicoherent
  rw [← h]
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((Abelian.imageIsoImage a).symm ≪≫
      (kernelSubmoduleIso (cokernel.π (C := X.Modules) a)).symm)
    (_root_.AlgebraicGeometry.isQuasicoherent_image a)

end DCAG.Algebraization

end
