/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentCompletionFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import Preliminaries.Tags.StacksAttribute

/-!
# The completion functor `Coh(𝒪_F) ⟶ Coh(F, 𝓘)` on an algebraic space

Let `F` be an algebraic space over a scheme `S` and let `𝓘 ⊆ 𝒪_F` be a quasi-coherent sheaf of
ideals on its small étale ringed site. This file constructs the completion functor
`𝓖 ↦ 𝓖^∧ = (𝓖 / 𝓘 ^ (n + 1) 𝓖)_n` from coherent `𝒪_F`-modules to the category `Coh(F, 𝓘)` of
coherent `𝓘`-adic systems.

## Main results

* `AlgebraicGeometry.Space.isPowAnnihilated_idealPowerQuotient` and
  `AlgebraicGeometry.Space.idealPowerMultiple_idealPowerQuotient_eq_bot`: `𝓘 ^ k` annihilates
  `𝓖 / 𝓘 ^ k 𝓖`, equivalently `𝓘 ^ k (𝓖 / 𝓘 ^ k 𝓖) = 0`.

## References

* [Stacks Project, Tag 08B4](https://stacks.math.columbia.edu/tag/08B4)
* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 07UD](https://stacks.math.columbia.edu/tag/07UD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (𝓘 : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).Submodule)

/-! ### `𝓘 ^ k` annihilates `M / 𝓘 ^ k M` -/

/-- The ideal `𝓘 ^ k` annihilates `M / 𝓘 ^ k M`. -/
theorem isPowAnnihilated_idealPowerQuotient (k : ℕ) (M : Modules.{u, u} B S hS F hF) :
    IsPowAnnihilated B S hS F hF 𝓘 k (idealPowerQuotient B S hS F hF 𝓘 k M) := by
  have hz : cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι ≫
      cokernel.π (powAnnihilator B S hS F hF 𝓘 k
        (idealPowerQuotient B S hS F hF 𝓘 k M)).ι = 0 := by
    ext X y
    change (cokernel.π (powAnnihilator B S hS F hF 𝓘 k
        (idealPowerQuotient B S hS F hF 𝓘 k M)).ι).val.app X
      ((cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι).val.app X y) = 0
    refine (cokernel_π_app_eq_zero_iff B S hS F hF _ X _).mpr ?_
    intro V g r hr
    have h1 : (idealPowerQuotient B S hS F hF 𝓘 k M).val.restrictₛₗ g
          ((cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι).val.app X y)
        = (cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι).val.app (op V)
          (M.val.restrictₛₗ g y) :=
      (PresheafOfModules.naturality_apply
        (cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι).val g y).symm
    have h2 : r • (cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι).val.app (op V)
          (M.val.restrictₛₗ g y)
        = (cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι).val.app (op V)
          (r • M.val.restrictₛₗ g y) :=
      (((cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι).val.app
        (op V)).hom.map_smul r _).symm
    rw [h1, h2]
    refine (cokernel_π_app_eq_zero_iff B S hS F hF _ (op V) _).mpr ?_
    exact le_idealPowerMultiple_obj B S hS F hF 𝓘 k M V
      (Submodule.smul_mem_smul hr Submodule.mem_top)
  have h0 : cokernel.π (powAnnihilator B S hS F hF 𝓘 k
      (idealPowerQuotient B S hS F hF 𝓘 k M)).ι = 0 :=
    (cancel_epi (cokernel.π (idealPowerMultiple B S hS F hF 𝓘 k M).ι)).mp
      (by rw [hz, comp_zero])
  refine isPowAnnihilated_of_mem_powAnnihilator B S hS F hF 𝓘 k _ fun U x => ?_
  refine (cokernel_π_app_eq_zero_iff B S hS F hF _ (op U) x).mp ?_
  rw [h0]
  rfl

/-- The submodule `𝓘 ^ k (M / 𝓘 ^ k M)` of `M / 𝓘 ^ k M` is zero. -/
theorem idealPowerMultiple_idealPowerQuotient_eq_bot (k : ℕ)
    (M : Modules.{u, u} B S hS F hF) :
    idealPowerMultiple B S hS F hF 𝓘 k (idealPowerQuotient B S hS F hF 𝓘 k M) = ⊥ :=
  (idealPowerMultiple_eq_bot_iff B S hS F hF 𝓘 k _).mpr
    (isPowAnnihilated_idealPowerQuotient B S hS F hF 𝓘 k M)

end AlgebraicGeometry.Space

end
