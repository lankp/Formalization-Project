/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EilenbergWatts/DevissageNatTrans.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import SchemeTheory.LimitsOfSchemes.EilenbergWatts.Devissage

/-!
# Natural transformations of functors on modules that preserve colimits

## Main results

* `DCAG.EilenbergWatts.natTrans_ext_of_app_unit`: such a transformation is determined by its value
  at `R`.
* `DCAG.EilenbergWatts.isIso_app_of_isIso_app_unit`: it is an isomorphism if it is one at `R`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

universe u

namespace DCAG.EilenbergWatts

variable {R : Type u} [CommRing R] {D : Type*} [Category D]

/-- Two natural transformations out of a functor on `R`-modules that preserves colimits are equal if
they agree at `R`. -/
theorem natTrans_ext_of_app_unit {G₁ G₂ : ModuleCat.{u} R ⥤ D}
    [PreservesColimitsOfSize.{u, u} G₁] {α β : G₁ ⟶ G₂}
    (h : α.app (ModuleCat.of R R) = β.app (ModuleCat.of R R)) : α = β := by
  ext M
  have hc := isColimitOfPreserves G₁
    (colimit.isColimit (Discrete.functor fun _ : M ↦ ModuleCat.of R R))
  have hsum : α.app (∐ fun _ : M ↦ ModuleCat.of R R) =
      β.app (∐ fun _ : M ↦ ModuleCat.of R R) := by
    refine hc.hom_ext fun j ↦ ?_
    obtain ⟨m⟩ := j
    exact (α.naturality _).trans ((congrArg (· ≫ _) h).trans (β.naturality _).symm)
  have := PreservesColimitsOfSize.preservesFiniteColimits G₁
  rw [← cancel_epi (G₁.map (freeCover M)), α.naturality, β.naturality, hsum]

/-- A natural transformation between functors on `R`-modules that preserve colimits is an
isomorphism if it is one at `R`. -/
theorem isIso_app_of_isIso_app_unit {G₁ G₂ : ModuleCat.{u} R ⥤ D}
    [PreservesColimitsOfSize.{u, u} G₁] [PreservesColimitsOfSize.{u, u} G₂] (α : G₁ ⟶ G₂)
    [IsIso (α.app (ModuleCat.of R R))]
    (M : ModuleCat.{u} R) : IsIso (α.app M) := by
  have hsum : ∀ ι : Type u, IsIso (α.app (∐ fun _ : ι ↦ ModuleCat.of R R)) := fun ι ↦
    isIso_app_of_isColimit α (colimit.isColimit (Discrete.functor fun _ : ι ↦ ModuleCat.of R R))
      (fun j ↦ by
        obtain ⟨i⟩ := j
        exact (inferInstance : IsIso (α.app (ModuleCat.of R R))))
  have := PreservesColimitsOfSize.preservesFiniteColimits G₁
  have := PreservesColimitsOfSize.preservesFiniteColimits G₂
  have : Epi (freeCover (kernel (freeCover M))) := epi_freeCover _
  have hker : freeCover (kernel (freeCover M)) ≫ kernel.ι (freeCover M) =
      freeCover (kernel (freeCover M)) ≫ kernel.ι (freeCover M) := rfl
  have h0 : IsColimit (CokernelCofork.ofπ (freeCover M)
      (KernelFork.condition (KernelFork.ofι (kernel.ι (freeCover M))
        (kernel.condition (freeCover M))))) :=
    Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (freeCover M))
  have h1 := isCokernelEpiComp h0 (freeCover (kernel (freeCover M))) hker
  exact isIso_app_of_isColimit α h1 (fun j ↦ by
    cases j with
    | zero => exact hsum _
    | one => exact hsum _)

end DCAG.EilenbergWatts
