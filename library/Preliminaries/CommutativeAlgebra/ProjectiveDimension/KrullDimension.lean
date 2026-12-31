/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ProjectiveDimension/KrullDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Depth.Dimension
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.ENatToNat
import Mathlib.Topology.Sheaves.Presheaf

public import Preliminaries.CommutativeAlgebra.ProjectiveDimension.AuslanderBuchsbaum

/-!
# Projective dimension and Krull dimension

## Main results

* `Module.projectiveDimension_le_ringKrullDim`: `pd(M) ≤ dim R` for a finite module `M` of finite
  projective dimension over a Noetherian local ring `R`.

## References

* [Stacks Project, Tag 00O4](https://stacks.math.columbia.edu/tag/00O4)
* [Stacks Project, Tag 00OB](https://stacks.math.columbia.edu/tag/00OB)
* [Stacks Project, Tag 090V](https://stacks.math.columbia.edu/tag/090V)
-/

@[expose] public section

universe v u

namespace DCAG.ProjectiveDimension.KrullBound

/-- The zero module has projective dimension `⊥`. -/
private lemma projectiveDimension_eq_bot_of_subsingleton (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] [Subsingleton M] : Module.projectiveDimension R M = ⊥ :=
  (CategoryTheory.projectiveDimension_eq_bot_iff _).2 (ModuleCat.isZero_of_subsingleton _)

/-- Let `M` be a finite module of finite projective dimension over a Noetherian local ring. Then
`pd_R M ≤ depth_𝔪(R)`. -/
private lemma projectiveDimension_le_depth_self {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.projectiveDimension R M ≠ ⊤) :
    Module.projectiveDimension R M ≤
      (Module.depth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) := by
  rcases subsingleton_or_nontrivial M with _ | _
  · simp [projectiveDimension_eq_bot_of_subsingleton R M]
  · calc Module.projectiveDimension R M
        ≤ Module.projectiveDimension R M +
          (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) :=
          WithBot.le_self_add WithBot.coe_ne_bot _
      _ = (Module.depth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) :=
          Module.projectiveDimension_add_depth_eq_depth_self M hM

/-- Let `(R, 𝔪)` be a Noetherian local ring and let `M` be a finite `R`-module of finite projective
dimension. Then `pd_R M ≤ dim R`. -/
@[stacks 00OB]
theorem _root_.Module.projectiveDimension_le_ringKrullDim {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    [IsLocalRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.projectiveDimension R M ≠ ⊤) :
    Module.projectiveDimension R M ≤ ringKrullDim R :=
  (projectiveDimension_le_depth_self M hM).trans (Module.depth_le_ringKrullDim R)

end DCAG.ProjectiveDimension.KrullBound
