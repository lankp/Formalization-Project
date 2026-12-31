/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SubmoduleKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.Divisors.Immersion

/-!
# The kernel of a morphism of sheaves of modules

The kernels of a morphism `f` of sheaves of modules on sections form a submodule of the source,
`DCAG.AlgebraicGeometry.RegularIdealSheaf.kernelSubmodule f`. It is the kernel of `f`.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.Submodule.asModules` and
  `AlgebraicGeometry.SheafOfModules.Submodule.ιModules`: a submodule of a module on a scheme `X` as
  an object of `X.Modules`, and its inclusion.
* `AlgebraicGeometry.SheafOfModules.Submodule.kernelIso`: the isomorphism of the submodule with the
  kernel, for modules on a scheme.

## Main results

* `DCAG.AlgebraicGeometry.isIso_kernelSubmodule_lift`: the map from the submodule to the kernel is
  an isomorphism.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

noncomputable section

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {R : CategoryTheory.Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}

/-- A morphism of sheaves of modules that is an isomorphism on sections is an isomorphism. -/
lemma isIso_of_isIso_val_app {f : M ⟶ N} (h : ∀ U, IsIso (f.val.app U)) : IsIso f := by
  rw [← isIso_iff_of_reflects_iso f (SheafOfModules.forget R),
    ← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf R.obj),
    NatTrans.isIso_iff_isIso_app]
  intro U
  have := h U
  exact Functor.map_isIso (forget₂ (ModuleCat _) AddCommGrpCat) (f.val.app U)

/-- The inclusion of `kernelSubmodule f`, followed by `f`, is zero. -/
lemma kernelSubmodule_ι_comp (f : M ⟶ N) : (kernelSubmodule f).ι ≫ f = 0 := by
  ext U s
  change (f.val.app U).hom (((kernelSubmodule f).ι.val.app U).hom s) = 0
  exact LinearMap.mem_ker.mp s.property

/-- The map from `kernelSubmodule f` to the kernel of `f` is an isomorphism. -/
lemma isIso_kernelSubmodule_lift (f : M ⟶ N) :
    IsIso (kernel.lift f (kernelSubmodule f).ι (kernelSubmodule_ι_comp f)) := by
  set K := kernelSubmodule f with hK
  set e := kernel.lift f K.ι (kernelSubmodule_ι_comp f) with he
  have heq : e ≫ kernel.ι f = K.ι := kernel.lift_ι f K.ι (kernelSubmodule_ι_comp f)
  apply isIso_of_isIso_val_app
  intro U
  let E := SheafOfModules.evaluation.{u} R U
  have hE : E.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let k : E.obj (kernel f) ≅ kernel (E.map f) := PreservesKernel.iso E f
  have hfac : E.map (kernel.ι f) = k.hom ≫ kernel.ι (E.map f) := by
    calc
      E.map (kernel.ι f) = 𝟙 _ ≫ E.map (kernel.ι f) := by simp
      _ = k.hom ≫ k.inv ≫ E.map (kernel.ι f) := by simp
      _ = k.hom ≫ kernel.ι (E.map f) := by rw [PreservesKernel.iso_inv_ι]
  have hmonoE : Mono (E.map (kernel.ι f)) := by rw [hfac]; infer_instance
  have hmono : Mono ((kernel.ι f).val.app U) := hmonoE
  have hinj : Function.Injective ((kernel.ι f).val.app U).hom :=
    (ModuleCat.mono_iff_injective _).1 hmono
  have happ : ∀ {A B C : SheafOfModules.{u} R} (a : A ⟶ B) (b : B ⟶ C) (x : ↑(A.val.obj U)),
      (b.val.app U).hom ((a.val.app U).hom x) = ((a ≫ b).val.app U).hom x := fun _ _ _ ↦ rfl
  have hcomp : ∀ x : ↑(K.toSheafOfModules.val.obj U),
      ((kernel.ι f).val.app U).hom ((e.val.app U).hom x) = x.val := fun x ↦ by
    rw [happ, heq]; rfl
  have hzero : ∀ y : ↑((kernel f).val.obj U),
      (f.val.app U).hom (((kernel.ι f).val.app U).hom y) = 0 := fun y ↦ by
    rw [happ, kernel.condition]; rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab ↦ Subtype.ext ?_,
    fun y ↦ ⟨⟨_, LinearMap.mem_ker.2 (hzero y)⟩, hinj (hcomp _)⟩⟩
  rw [← hcomp a, ← hcomp b, hab]

end

end DCAG.AlgebraicGeometry

namespace AlgebraicGeometry.SheafOfModules.Submodule

noncomputable section

open DCAG.AlgebraicGeometry

variable {X : Scheme.{u}} {M : X.Modules}

/-- A submodule of a module on a scheme `X`, as an object of `X.Modules`. It is reducible, so that
it has the instances of the sheaf of modules. -/
noncomputable abbrev asModules (N : SheafOfModules.Submodule M) : X.Modules :=
  N.toSheafOfModules

/-- The inclusion of a submodule of a module on a scheme `X`, as a morphism of `X.Modules`. -/
def ιModules (N : SheafOfModules.Submodule M) : N.asModules ⟶ M :=
  N.ι

/-- The inclusion `N.ιModules` on presheaves of modules. -/
@[simp]
lemma ιModules_val (N : SheafOfModules.Submodule M) :
    N.ιModules.val = N.toSubmodule.ι :=
  rfl

/-- The inclusion of a submodule of a module on a scheme is a monomorphism. -/
instance mono_ιModules (N : SheafOfModules.Submodule M) : Mono N.ιModules :=
  SheafOfModules.Submodule.instMonoι N

/-- A section of a submodule whose image in the module is zero is zero. -/
lemma eq_zero_of_ιModules_app_eq_zero (N : _root_.SheafOfModules.Submodule M)
    (W : X.Opens)
    (s : Γ(N.asModules, W)) (h : (N.ιModules).app W s = 0) : s = 0 :=
  Subtype.ext h

/-- The inclusion maps sections of `N.asModules` to sections in `N`. -/
lemma mem_of_ιModules_app (N : _root_.SheafOfModules.Submodule M) (W : X.Opens)
    (s : Γ(N.asModules, W)) : (N.ιModules).app W s ∈ N.toSubmodule.obj (op W) :=
  s.2

variable {F G : X.Modules}

/-- The inclusion of `kernelSubmodule f`, followed by `f`, is zero, for modules on a scheme. -/
lemma ιModules_kernelSubmodule_comp (f : F ⟶ G) :
    (kernelSubmodule f).ιModules ≫ f = 0 :=
  kernelSubmodule_ι_comp f

/-- The map from `kernelSubmodule f` to the kernel of `f` is an isomorphism, for modules on a
scheme. -/
lemma isIso_kernelLift (f : F ⟶ G) :
    IsIso (kernel.lift f (kernelSubmodule f).ιModules (ιModules_kernelSubmodule_comp f)) :=
  isIso_kernelSubmodule_lift f

/-- The submodule `kernelSubmodule f` is the kernel of the morphism `f` of modules on a scheme. -/
def kernelIso (f : F ⟶ G) : (kernelSubmodule f).asModules ≅ kernel f :=
  have := isIso_kernelLift f
  asIso (kernel.lift f (kernelSubmodule f).ιModules (ιModules_kernelSubmodule_comp f))

/-- The isomorphism `kernelIso f` is the map to the kernel given by the inclusion. -/
@[simp]
lemma kernelIso_hom (f : F ⟶ G) : (kernelIso f).hom =
    kernel.lift f (kernelSubmodule f).ιModules (ιModules_kernelSubmodule_comp f) :=
  rfl

end

end AlgebraicGeometry.SheafOfModules.Submodule
