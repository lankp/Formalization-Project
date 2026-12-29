/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafSpelling.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import SchemeTheory.MorphismsOfSchemes.Divisors.QuasicoherentIdealSheafData.Equivalence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The two spellings of the ideal sheaf of a morphism of schemes

The ideal sheaf of a morphism `i : Z ⟶ X` of schemes is written in this development in two ways
that are *different objects*, not two names for one:

* as the **categorical kernel** of `𝒪_X ⟶ i_*𝒪_Z` in `CategoryTheory.SheafOfModules`, which is
  `DCAG.ClosedImmersion.idealSheaf` and is what `DCAG.Conormal.conormalSheaf` of Morphisms,
  Definition 01R2 pulls back; and
* as a **submodule of the structure sheaf given pointwise by `RingHom.ker`**, that is as a
  `(CategoryTheory.SheafOfModules.unit _).Submodule` whose ideal of sections over an open is the
  kernel of the ring map on sections.  This is the shape the sheaves of ideals of algebraic
  spaces are in — `AlgebraicGeometry.Space.definingIdealSheaf` of Stacks 03MB and
  `AlgebraicGeometry.Space.kernelIdealSheaf` — and the shape Stacks 01QQ states its third
  condition in.

This file identifies them, with no hypothesis on `i`.

## Main results

* `DCAG.Divisors.isIso_toIdealSheafOfKer` and
  `DCAG.Divisors.submoduleIsoIdealSheafOfKer`: any sheaf of ideals of `𝒪_X` whose ideal of
  sections over every open `V` is `RingHom.ker (i.app V)` is isomorphic to the ideal sheaf of `i`,
  compatibly with the inclusions (`DCAG.Divisors.submoduleIsoIdealSheafOfKer_hom_comp_ι`).

## References

* [Stacks Project, Tag 01QQ](https://stacks.math.columbia.edu/tag/01QQ)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Divisors

variable {Z X : Scheme.{u}}

/-! ### Sheaves of ideals presented pointwise by kernels -/

variable (J : (SheafOfModules.unit X.ringCatSheaf).Submodule)

/-- **A sheaf of ideals whose sections are the pointwise kernels of a morphism of schemes is its
ideal sheaf**, with no hypothesis on the morphism.  The comparison
`DCAG.Divisors.toIdealSheafOfKer` supplied by the universal property of the kernel is an
isomorphism. -/
theorem isIso_toIdealSheafOfKer (i : Z ⟶ X)
    (hJ : ∀ V : X.Opens, RingHom.ker (i.app V).hom = J.obj (op V)) :
    IsIso (toIdealSheafOfKer J i fun V => (hJ V).ge) := by
  have hmem : ∀ (V : X.Opens) (s : Γ(X, V)), s ∈ J.obj (op V) ↔ i.app V s = 0 := fun V s => by
    rw [← hJ V]; exact RingHom.mem_ker
  set φ := toIdealSheafOfKer J i fun V => (hJ V).ge with hφ
  have hfac : φ ≫ kernel.ι (structureModuleHom i) = J.ι := toIdealSheafOfKer_ι J i _
  have hmono : Mono φ := mono_of_mono_fac hfac
  have hepi : Epi φ := by
    refine DCAG.SheafOfModules.ComplexLocality.epi_of_isLocallySurjective φ
      (Presheaf.isLocallySurjective_of_surjective _ _ fun V y => ?_)
    have hy : i.app V.unop ((kernel.ι (structureModuleHom i)).val.app V y) = 0 :=
      DCAG.SheafOfModules.ComplexLocality.app_kernel_ι_app (structureModuleHom i) V y
    refine ⟨⟨_, (hmem V.unop _).2 hy⟩, ?_⟩
    have key := congrArg (fun f : J.toSheafOfModules ⟶ SheafOfModules.unit X.ringCatSheaf =>
      f.val.app V ⟨_, (hmem V.unop _).2 hy⟩) hfac
    exact DCAG.SheafOfModules.ComplexLocality.injective_kernel_ι_app
      (structureModuleHom i) V key
  exact isIso_of_mono_of_epi φ

/-- A sheaf of ideals of `𝒪_X` whose ideal of sections over every open is the kernel of the ring
map induced by `i` there is isomorphic, as a sheaf of `𝒪_X`-modules, to the ideal sheaf of `i`. -/
def submoduleIsoIdealSheafOfKer (i : Z ⟶ X)
    (hJ : ∀ V : X.Opens, RingHom.ker (i.app V).hom = J.obj (op V)) :
    J.toSheafOfModules ≅ DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom :=
  @asIso _ _ _ _ _ (isIso_toIdealSheafOfKer J i hJ)

end DCAG.Divisors

end
