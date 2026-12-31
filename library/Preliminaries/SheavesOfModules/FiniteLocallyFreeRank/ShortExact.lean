/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/ShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Free
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree

/-!
# The rank is additive in short exact sequences

## Main results

* `AlgebraicGeometry.SheafOfModules.nonempty_stalkLinearEquiv_fin`: the stalk of a finite locally
  free module of rank `r` is free on `r` elements.
* `AlgebraicGeometry.SheafOfModules.free_stalk_of_isFiniteLocallyFreeOfRank`: the stalk of a finite
  locally free module is free.
* `AlgebraicGeometry.SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank`: the stalk of a finite
  locally free module of rank `r` has rank `r`.
* `AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact`: Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be an exact
  sequence of finite locally free modules of ranks `r₁`, `r₂`, `r₃` on a nonempty scheme. Then `r₂ =
  r₁ + r₃`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open DCAG.SheafOfModules.FlatShortExact

namespace AlgebraicGeometry.SheafOfModules

universe u

variable {X : Scheme.{u}}

/-- The stalk of a finite locally free module of rank `r` is free on `r` elements. -/
theorem nonempty_stalkLinearEquiv_fin (F : X.Modules) (r : ℕ)
    [hF : IsFiniteLocallyFreeOfRank.{u, u, u} F r] (x : X) :
    letI := stalkModule (X := X.toRingedSpace) F x
    Nonempty (abStalk (X := X.toRingedSpace) F x ≃ₗ[X.presheaf.stalk x]
      (Fin r →₀ X.presheaf.stalk x)) := by
  let := stalkModule (X := X.toRingedSpace) F x
  obtain ⟨q, hq, hr⟩ := hF.exists_isFiniteLocallyFreeOfRankData
  have := hq
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff (X : Type u) q.X).mp q.coversTop).exists_mem x
  obtain ⟨e⟩ := DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv_of_isLocallyFreeData F q i hi
  exact ⟨e.trans (Finsupp.domLCongr (hr i).some)⟩

/-- The stalk of a finite locally free module is free. -/
theorem free_stalk_of_isFiniteLocallyFreeOfRank (F : X.Modules) (r : ℕ)
    [IsFiniteLocallyFreeOfRank.{u, u, u} F r] (x : X) :
    letI := stalkModule (X := X.toRingedSpace) F x
    Module.Free (X.presheaf.stalk x) (abStalk (X := X.toRingedSpace) F x) := by
  let := stalkModule (X := X.toRingedSpace) F x
  exact Module.Free.of_equiv (nonempty_stalkLinearEquiv_fin F r x).some.symm

/-- The stalk of a finite locally free module of rank `r` has rank `r`. -/
theorem rank_stalk_of_isFiniteLocallyFreeOfRank (F : X.Modules) (r : ℕ)
    [IsFiniteLocallyFreeOfRank.{u, u, u} F r] (x : X) :
    letI := stalkModule (X := X.toRingedSpace) F x
    Module.rank (X.presheaf.stalk x) (abStalk (X := X.toRingedSpace) F x) = r := by
  let := stalkModule (X := X.toRingedSpace) F x
  rw [(nonempty_stalkLinearEquiv_fin F r x).some.rank_eq]
  simp

/-- Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be an exact sequence of finite locally free modules of ranks `r₁`,
`r₂`, `r₃` on a nonempty scheme.  Then `r₂ = r₁ + r₃`. -/
theorem rank_add_of_shortExact (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (r₁ r₂ r₃ : ℕ)
    [IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ r₁]
    [IsFiniteLocallyFreeOfRank.{u, u, u} S.X₂ r₂]
    [IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ r₃] (x : X) :
    r₂ = r₁ + r₃ := by
  let R := X.presheaf.stalk x
  let := stalkModule (X := X.toRingedSpace) S.X₁ x
  let := stalkModule (X := X.toRingedSpace) S.X₂ x
  let := stalkModule (X := X.toRingedSpace) S.X₃ x
  have := free_stalk_of_isFiniteLocallyFreeOfRank S.X₁ r₁ x
  have := free_stalk_of_isFiniteLocallyFreeOfRank S.X₂ r₂ x
  have := free_stalk_of_isFiniteLocallyFreeOfRank S.X₃ r₃ x
  have : StrongRankCondition R := commRing_strongRankCondition R
  obtain ⟨f, g, hf, hfg, hg⟩ := stalkShortExact (X := X.toRingedSpace) S hS x
  let T : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext m
      exact congrFun hfg.comp_eq_zero m)
  have : Mono T.f := (ModuleCat.mono_iff_injective _).2 hf
  have : Epi T.g := (ModuleCat.epi_iff_surjective _).2 hg
  have hT : T.ShortExact := ShortComplex.ShortExact.mk
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).2 hfg)
  have he := ModuleCat.free_shortExact_rank_add hT
  change Module.rank R (abStalk (X := X.toRingedSpace) S.X₂ x) =
    Module.rank R (abStalk (X := X.toRingedSpace) S.X₁ x) +
      Module.rank R (abStalk (X := X.toRingedSpace) S.X₃ x) at he
  rw [rank_stalk_of_isFiniteLocallyFreeOfRank S.X₁ r₁ x,
    rank_stalk_of_isFiniteLocallyFreeOfRank S.X₂ r₂ x,
    rank_stalk_of_isFiniteLocallyFreeOfRank S.X₃ r₃ x] at he
  exact_mod_cast he

end AlgebraicGeometry.SheafOfModules

end
