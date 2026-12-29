/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SubmoduleOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic

/-!
# Submodules of a module on a scheme, read over an open

This module collects the operations on submodules of an `𝒪_X`-module that a local-to-global
gluing argument needs and the library does not have.

The first is the *image* of a morphism as a submodule of its target. A morphism of sheaves of
modules has a sectionwise image, and that image is a subsheaf even though the image presheaf of a
morphism of sheaves is in general not: the image over an open is the kernel of the projection to
the cokernel, because evaluation at an open preserves kernels, so `M ⟶ N ⟶ N / M` is exact on
sections even though `N ⟶ N / M` is only locally surjective.

The second is the *comap along an open*: given a submodule `K` of `M` and an open `V`, the
sections over `W` whose restriction to `W ⊓ V` lies in `K` form a submodule `K.comapOpen V`. It is
the largest submodule of `M` agreeing with `K` over `V`, so it is the universal receptacle for an
extension of `K` from `V` to the whole of `X`, and membership in it is decided by the restriction
to `V` — which is what makes it stable under gluing along a family of opens.

The third is a criterion for a submodule to be quasi-coherent over a union of opens: a submodule
`L` which over each member of a family of opens is contained in, and agrees with, a submodule
that is quasi-coherent there is quasi-coherent over the union of the family. This is what lets a
submodule assembled out of local pieces be recognised as quasi-coherent.

## Main definitions

* `AlgebraicGeometry.imageSubmodule` — the sectionwise image of a morphism of `𝒪_X`-modules, as a
  submodule of its target.

## Main results

* `AlgebraicGeometry.cokernel_π_val_app_eq_zero_iff` — a section dies in the cokernel of a
  monomorphism exactly when it is in the image on sections.
* `AlgebraicGeometry.imageSubmodule_obj` and `AlgebraicGeometry.isQuasicoherent_imageSubmodule` —
  the sections of the image submodule, and its quasi-coherence.
* `AlgebraicGeometry.submodule_inf_obj` and `AlgebraicGeometry.mem_iInf_submodule_obj` — the
  sections of an intersection and of an infimum of submodules.

## Implementation notes

Everything is phrased on sections over opens of `X`, never on a module restricted to an open
subscheme, so no identification of an open of an open subscheme with an open of `X` occurs. The
one place where restriction to an open subscheme is unavoidable is quasi-coherence, which is a
property of a module and not of a family of modules of sections; there the comparison is made at
the level of *modules*, by the inclusion of one submodule in another becoming invertible after
restriction, and never at the level of submodules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w u

namespace AlgebraicGeometry

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### Sections of a cokernel -/

/-- A section of `N` over an open dies in the cokernel of a monomorphism `p : M ⟶ N` exactly when
it is in the image of the sections of `p` over that open.

Evaluation at an open preserves zero morphisms and finite limits, so it carries the exact sequence
`M ⟶ N ⟶ N / M` to an exact sequence of modules; exactness there is the statement that the kernel
of the second map is the image of the first. -/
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
  exact congrArg (fun f : M ⟶ cokernel (C := X.Modules) p => f.val.app (op U) t)
    (cokernel.condition (C := X.Modules) p)

/-! ### The image of a morphism as a submodule -/

/-- The sectionwise image of a morphism of `𝒪_X`-modules, as a submodule of its target: the
sections killed by the projection to the cokernel. -/
def imageSubmodule {M N : X.Modules} (p : M ⟶ N) : N.Submodule :=
  DCAG.Algebraization.kernelSubmodule (cokernel.π (C := X.Modules) p)

/-- The sections of the image submodule of a monomorphism over an open are the image of its
sections. -/
theorem imageSubmodule_obj {M N : X.Modules} (p : M ⟶ N) (hp : Mono p) (U : X.Opens) :
    (imageSubmodule p).toSubmodule.obj (op U) = LinearMap.range (p.val.app (op U)).hom := by
  rw [imageSubmodule, DCAG.Algebraization.kernelSubmodule_toSubmodule_obj]
  ext s
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  exact cokernel_π_val_app_eq_zero_iff p hp U s

/-- The sectionwise kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
private theorem isQuasicoherent_kernelSubmodule {M N : X.Modules} (ψ : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (DCAG.Algebraization.kernelSubmodule ψ).toSheafOfModules.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (DCAG.Algebraization.kernelSubmoduleIso ψ).symm
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel _)

/-- The image submodule of a morphism of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_imageSubmodule {M N : X.Modules} (p : M ⟶ N) [M.IsQuasicoherent]
    [N.IsQuasicoherent] : (imageSubmodule p).toSheafOfModules.IsQuasicoherent :=
  isQuasicoherent_kernelSubmodule _

/-! ### Intersections and vanishing of quasi-coherent submodules -/

/-- A section lies in an infimum of submodules exactly when it lies in each of them. -/
theorem mem_iInf_submodule_obj {M : X.Modules} {I : Type w} (N : I → M.Submodule)
    (W : (Opens X)ᵒᵖ) (s : M.val.obj W) :
    s ∈ (⨅ i, N i).toSubmodule.obj W ↔ ∀ i, s ∈ (N i).toSubmodule.obj W := by
  rw [SheafOfModules.Submodule.toSubmodule_iInf, iInf, PresheafOfModules.Submodule.sInf_obj]
  simp [_root_.Submodule.mem_iInf]

/-- A section lies in the sectionwise kernel of a morphism exactly when the morphism kills it. -/
theorem mem_kernelSubmodule_iff {M N : X.Modules} (f : M ⟶ N) (W : X.Opens) (s : Γ(M, W)) :
    s ∈ (DCAG.Algebraization.kernelSubmodule f).toSubmodule.obj (op W) ↔
      (f.val.app (op W)) s = 0 := by
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj]
  exact Iff.rfl

/-- The sections of a submodule are the image of the sections of its inclusion. -/
theorem range_submodule_ι_app {M : X.Modules} (P : M.Submodule) (W : X.Opens) :
    LinearMap.range (P.ι.val.app (op W)).hom = P.toSubmodule.obj (op W) :=
  _root_.Submodule.range_subtype _

end AlgebraicGeometry

namespace AlgebraicGeometry

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### Quasi-coherence over a union of opens -/

/-- A morphism which is bijective on sections over every open contained in `V` becomes invertible
after restriction along an open immersion whose image lies in `V`. -/
theorem isIso_restrictFunctor_map_of_range_le {Z : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    (f : Z ⟶ X) [IsOpenImmersion f] {V : X.Opens} (hf : Set.range f.base ⊆ (V : Set X))
    (h : ∀ W : X.Opens, W ≤ V → IsIso (g.app W)) :
    IsIso ((Scheme.Modules.restrictFunctor f).map g) := by
  apply isIso_of_isIso_app
  intro W
  change IsIso (g.app (f ''ᵁ W))
  refine h _ fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := hx
  exact hf ⟨y, rfl⟩

end AlgebraicGeometry

end
