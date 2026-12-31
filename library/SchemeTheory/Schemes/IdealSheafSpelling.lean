/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafSpelling.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.MorphismsOfSchemes.Divisors.IdealSheafKernel

/-!
# The ideal sheaf of a morphism of schemes by kernels on sections

Let `i : Z ⟶ X` be a morphism of schemes.  A sheaf of ideals `J` of `𝒪_X` with `J(V) = ker (𝒪_X(V) →
𝒪_Z(i⁻¹ V))` for all open `V` is isomorphic to the kernel `DCAG.ClosedImmersion.idealSheaf` of `𝒪_X
⟶ i_* 𝒪_Z`.

## Main results

* `DCAG.Divisors.submoduleIsoIdealSheafOfKer`: the isomorphism.

## References

* [Stacks Project, Tag 01QQ](https://stacks.math.columbia.edu/tag/01QQ)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Divisors

variable {Z X : Scheme.{u}}

variable (J : (SheafOfModules.unit X.ringCatSheaf).Submodule)

/-- If the sections of `J` over every open `V` are the kernel of `i.app V`, the comparison of `J`
with the ideal sheaf of `i` is an isomorphism. -/
theorem isIso_toIdealSheafOfKer (i : Z ⟶ X)
    (hJ : ∀ V : X.Opens, RingHom.ker (i.app V).hom = J.obj (op V)) :
    IsIso (toIdealSheafOfKer J i fun V ↦ (hJ V).ge) := by
  have hmem : ∀ (V : X.Opens) (s : Γ(X, V)), s ∈ J.obj (op V) ↔ i.app V s = 0 := fun V s ↦ by
    rw [← hJ V]; exact RingHom.mem_ker
  set φ := toIdealSheafOfKer J i fun V ↦ (hJ V).ge with hφ
  have hfac : φ ≫ kernel.ι (structureModuleHom i) = J.ι := toIdealSheafOfKer_ι J i _
  have hmono : Mono φ := mono_of_mono_fac hfac
  have hepi : Epi φ := by
    refine DCAG.SheafOfModules.ComplexLocality.epi_of_isLocallySurjective φ
      (Presheaf.isLocallySurjective_of_surjective _ _ fun V y ↦ ?_)
    have hy : i.app V.unop ((kernel.ι (structureModuleHom i)).val.app V y) = 0 :=
      DCAG.SheafOfModules.ComplexLocality.app_kernel_ι_app (structureModuleHom i) V y
    refine ⟨⟨_, (hmem V.unop _).2 hy⟩, ?_⟩
    have key := congrArg (fun f : J.toSheafOfModules ⟶ SheafOfModules.unit X.ringCatSheaf ↦
      f.val.app V ⟨_, (hmem V.unop _).2 hy⟩) hfac
    exact DCAG.SheafOfModules.ComplexLocality.injective_kernel_ι_app
      (structureModuleHom i) V key
  exact isIso_of_mono_of_epi φ

/-- If the sections of `J` over every open `V` are the kernel of `i.app V`, then `J` is isomorphic
to the ideal sheaf of `i`. -/
def submoduleIsoIdealSheafOfKer (i : Z ⟶ X)
    (hJ : ∀ V : X.Opens, RingHom.ker (i.app V).hom = J.obj (op V)) :
    J.toSheafOfModules ≅ DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom :=
  @asIso _ _ _ _ _ (isIso_toIdealSheafOfKer J i hJ)

end DCAG.Divisors
