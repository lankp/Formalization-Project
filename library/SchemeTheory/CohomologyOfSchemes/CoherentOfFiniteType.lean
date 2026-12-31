/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentOfFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Submodules and kernels of finite type on a locally Noetherian scheme

Let `X` be a locally Noetherian scheme.

* `CoherentOfFiniteType.isFiniteType_of_mono_of_isQuasicoherent`: a quasi-coherent submodule of a
  quasi-coherent module of finite type is of finite type.
* `DCAG.AlgebraicGeometry.CoherentOfFiniteType.isFiniteType_kernel_of_isQuasicoherent`: the kernel
  of a morphism from a module of finite type to a quasi-coherent module is of finite type.

## References

* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
-/
@[expose] public section

open CategoryTheory Limits TopologicalSpace SheafOfModules
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.CoherentOfFiniteType

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- A module on a locally Noetherian scheme is coherent if and only if it is quasi-coherent and of
finite type. -/
theorem isCoherent_iff_isQuasicoherent_and_isFiniteType (F : X.Modules) :
    _root_.SheafOfModules.IsCoherent F ↔ F.IsQuasicoherent ∧ F.IsFiniteType := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · exact ⟨@_root_.SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ F h,
      @_root_.SheafOfModules.IsCoherent.isFiniteType _ _ _ F h⟩
  · have := h₁
    have := h₂
    exact CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType F

/-- The kernel of a morphism from a module of finite type to a quasi-coherent module on a locally
Noetherian scheme is of finite type. -/
theorem isFiniteType_kernel_of_isQuasicoherent {M Q : X.Modules} [M.IsFiniteType]
    [Q.IsQuasicoherent] (ψ : M ⟶ Q) : (kernel ψ).IsFiniteType := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have hloc : ∀ i, ((kernel ψ).over (σ.X i)).IsFiniteType := fun i => by
    have hfin : Finite (σ.generators i).I := (hσ.isFiniteType i).finite
    have h1 : (kernel ((σ.generators i).π ≫ ψ.over (σ.X i))).IsFiniteType :=
      @CoherenceCriteria.isFiniteType_kernel_free X _ Q _ (σ.X i) (σ.generators i).I hfin _
    have h2 : (kernel (ψ.over (σ.X i))).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_kernel_of_epi_comp (σ.generators i).π _ h1
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      (M := kernel (ψ.over (σ.X i))) (N := (kernel ψ).over (σ.X i))
      (DCAG.SheafOfModules.overKernelIso ψ (σ.X i)).symm
  exact DCAG.SheafOfModules.LocalKernel.isFiniteType_of_coversTop (kernel ψ) σ.X
    σ.coversTop hloc

/-- A quasi-coherent submodule of a quasi-coherent module of finite type on a locally Noetherian
scheme is of finite type. -/
theorem isFiniteType_of_mono_of_isQuasicoherent {G F : X.Modules} [G.IsQuasicoherent]
    [F.IsQuasicoherent] [F.IsFiniteType] (ι : G ⟶ F) [Mono ι] : G.IsFiniteType := by
  have h1 : (kernel (cokernel.π ι)).IsFiniteType :=
    isFiniteType_kernel_of_isQuasicoherent (cokernel.π ι)
  have h2 : IsIso (Abelian.factorThruImage ι) := Abelian.isIso_factorThruImage ι
  exact @DCAG.SheafOfModules.isFiniteType_of_iso.{u} _ _ _ _ _ _ _ _ _
    (@asIso _ _ _ _ (Abelian.factorThruImage ι) h2).symm h1

end DCAG.AlgebraicGeometry.CoherentOfFiniteType

end
