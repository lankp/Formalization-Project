/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/ComparisonInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.StalkExactness
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# Kernels of quotients and primes of points in the support

## Main results

* `DCAG.Algebraization.kernelSubmodule_cokernel_π_ι`: the kernel of `F ⟶ F / N` is `N`.
* `DCAG.Algebraization.ideal_le_primeIdealOf_of_mem_support`: an ideal sheaf lies in the primes of
  the points of its support. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.Algebraization

/-- The kernel of the projection `F ⟶ F / N` is `N`. -/
theorem kernelSubmodule_cokernel_π_ι {X : Scheme.{u}} {F : X.Modules} (N : F.Submodule) :
    kernelSubmodule (cokernel.π (C := X.Modules) N.ι) = N := by
  have hmono : Mono (C := X.Modules) N.ι := AlgebraicGeometry.Scheme.Modules.mono_submodule_ι N
  have hker : IsLimit (KernelFork.ofι (f := cokernel.π (C := X.Modules) N.ι) N.ι
      (cokernel.condition (C := X.Modules) N.ι)) :=
    Abelian.monoIsKernelOfCokernel
      (CokernelCofork.ofπ (cokernel.π (C := X.Modules) N.ι)
        (cokernel.condition (C := X.Modules) N.ι))
      (cokernelIsCokernel (C := X.Modules) N.ι)
  let e : (N.toSheafOfModules : X.Modules) ≅
      kernel (C := X.Modules) (cokernel.π (C := X.Modules) N.ι) :=
    IsLimit.conePointUniqueUpToIso hker (limit.isLimit _)
  exact (submodule_eq_of_iso N _
    (e.trans (kernelSubmoduleIso (cokernel.π (C := X.Modules) N.ι)).symm)
    ((Category.assoc _ _ _).trans ((congrArg (fun g ↦ e.hom ≫ g)
      (kernelSubmoduleCorestrict_comp_ι (cokernel.π (C := X.Modules) N.ι))).trans
        (IsLimit.conePointUniqueUpToIso_hom_comp hker (limit.isLimit _)
          WalkingParallelPair.zero)))).symm

/-- A function on an affine open lies in the prime of a point `y` if `y` is not in its basic open.
-/
theorem mem_primeIdealOf_of_notMem_basicOpen {X : Scheme.{u}} (W : X.affineOpens) {y : X}
    (hy : y ∈ W.1) (f : Γ(X, W.1)) (h : y ∉ X.basicOpen f) :
    f ∈ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hf
  refine h ?_
  have h1 : W.2.primeIdealOf ⟨y, hy⟩ ∈ PrimeSpectrum.basicOpen f :=
    (PrimeSpectrum.mem_basicOpen f _).2 hf
  rw [← W.2.fromSpec_preimage_basicOpen] at h1
  have h2 : W.2.fromSpec (W.2.primeIdealOf ⟨y, hy⟩) ∈ X.basicOpen f := h1
  rwa [W.2.fromSpec_primeIdealOf ⟨y, hy⟩] at h2

/-- On an affine open, an ideal sheaf lies in the primes of the points of its support. -/
theorem ideal_le_primeIdealOf_of_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (W : X.affineOpens) {y : X} (hy : y ∈ W.1) (hyI : y ∈ I.support) :
    I.ideal W ≤ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hy, Scheme.mem_zeroLocus_iff] at hyI
  exact fun f hf ↦ mem_primeIdealOf_of_notMem_basicOpen W hy f (hyI f hf)

end DCAG.Algebraization
