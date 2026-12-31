/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/CoherentExtension/ArtinReesSeparation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local
public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees

/-!
# Submodules annihilated by a power of an ideal

Let `X` be a Noetherian scheme, `F` a coherent module, `I` a quasi-coherent ideal and `G ⊆ F` a
quasi-coherent submodule annihilated by `I ^ n`.

## Main results

* `AlgebraicGeometry.exists_idealPow_smul_inf_eq_bot`: there is an `m` with `I ^ m F ⊓ G = 0`.

## References

* [Stacks Project, Tag 01YA](https://stacks.math.columbia.edu/tag/01YA)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Let `F` be a coherent module on a Noetherian scheme, `I` a quasi-coherent ideal and `G ⊆ F` a
quasi-coherent submodule annihilated by `I ^ n`.  There is an `m` with `I ^ m F ⊓ G = 0` over every
affine open. -/
theorem exists_idealPow_smul_inf_eq_bot [IsNoetherian X] (F : X.Modules) [F.IsCoherent]
    (G : F.Submodule) [G.toSheafOfModules.IsQuasicoherent]
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule)
    [I.toSheafOfModules.IsQuasicoherent] (n : ℕ)
    (hG : ∀ U : X.affineOpens,
      (show Ideal Γ(X, U.1) from I.toSubmodule.obj (op U.1)) ^ n •
          (show Submodule Γ(X, U.1) Γ(F, U.1) from G.toSubmodule.obj (op U.1)) =
        ⊥) :
    ∃ m : ℕ, ∀ U : X.affineOpens,
      ((show Ideal Γ(X, U.1) from I.toSubmodule.obj (op U.1)) ^ m •
            (⊤ : Submodule Γ(X, U.1) Γ(F, U.1))) ⊓
          G.toSubmodule.obj (op U.1) =
        ⊥ := by
  obtain ⟨c, hc⟩ := exists_ideal_pow_smul_inf_eq F G I
  refine ⟨n + c, fun U ↦ ?_⟩
  have h := hc (n + c) (Nat.le_add_left c n) U
  rw [← h, Nat.add_sub_cancel]
  refine le_antisymm (le_trans (smul_mono_right _ inf_le_right) ?_) bot_le
  exact le_of_eq (hG U)

end AlgebraicGeometry
