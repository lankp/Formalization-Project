/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedModuleFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.DerivedCategories.RightDerivedDelta

/-!
# Finiteness of right derived functors with values in modules over a Noetherian ring

Let `Q` be an additive functor from an abelian category with enough injectives to modules over a
Noetherian ring, and let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence.

## Main results

* `DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_X₂`: `RⁿQ(X₂)` is finite if `RⁿQ(X₁)`
  and `RⁿQ(X₃)` are.
* `DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_X₃`: `RⁿQ(X₃)` is finite if `RⁿQ(X₂)`
  and `Rⁿ⁺¹Q(X₁)` are.
* `DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_succ_X₁`,
  `DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_zero_X₁`: `Rⁿ⁺¹Q(X₁)` is finite if
  `RⁿQ(X₃)` and `Rⁿ⁺¹Q(X₂)` are, and `R⁰Q(X₁)` is if `R⁰Q(X₂)` is.
* `DCAG.Cohomology.RightDerivedDelta.moduleFinite_rightDerived_of_retract`: if `X` is a retract of
  `Y` and `RⁿQ(Y)` is finite, then so is `RⁿQ(X)`.

## References

* [Stacks Project, Tag 08AN](https://stacks.math.columbia.edu/tag/08AN)
* [Stacks Project, Tag 08AR](https://stacks.math.columbia.edu/tag/08AR)
-/

@[expose] public section

open CategoryTheory Category Limits

universe v₁ v₂ u₁ u₂

namespace DCAG.Cohomology.RightDerivedDelta

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [EnoughInjectives B]
  {R : Type u₂} [CommRing R] [IsNoetherianRing R] (Q : B ⥤ ModuleCat.{v₂} R) [Q.Additive]

/-- If the outer terms of an exact sequence of modules over a Noetherian ring are finite, then so is
the middle term. -/
theorem moduleFinite_X₂_of_exact {T : ShortComplex (ModuleCat.{v₂} R)} (hT : T.Exact)
    (h₁ : Module.Finite R T.X₁) (h₃ : Module.Finite R T.X₃) : Module.Finite R T.X₂ := by
  have : IsNoetherian R T.X₁ := isNoetherian_of_isNoetherianRing_of_finite R T.X₁
  have : IsNoetherian R T.X₃ := isNoetherian_of_isNoetherianRing_of_finite R T.X₃
  have : IsNoetherian R T.X₂ :=
    isNoetherian_of_range_eq_ker T.f.hom T.g.hom
      ((ShortComplex.moduleCat_exact_iff_range_eq_ker T).1 hT)
  infer_instance

variable {S : ShortComplex B} (hS : S.ShortExact)

include hS in
/-- If `RⁿQ(X₁)` and `RⁿQ(X₃)` are finite, then so is `RⁿQ(X₂)`. -/
theorem moduleFinite_rightDerived_X₂ (n : ℕ)
    (h₁ : Module.Finite R ((Q.rightDerived n).obj S.X₁))
    (h₃ : Module.Finite R ((Q.rightDerived n).obj S.X₃)) :
    Module.Finite R ((Q.rightDerived n).obj S.X₂) := by
  obtain ⟨_, _, hwin⟩ := exists_delta_exact_composableArrows₅ hS Q
  exact moduleFinite_X₂_of_exact ((hwin n).exact 0) h₁ h₃

include hS in
/-- If `RⁿQ(X₂)` and `Rⁿ⁺¹Q(X₁)` are finite, then so is `RⁿQ(X₃)`. -/
theorem moduleFinite_rightDerived_X₃ (n : ℕ)
    (h₂ : Module.Finite R ((Q.rightDerived n).obj S.X₂))
    (h₁ : Module.Finite R ((Q.rightDerived (n + 1)).obj S.X₁)) :
    Module.Finite R ((Q.rightDerived n).obj S.X₃) := by
  obtain ⟨_, _, hwin⟩ := exists_delta_exact_composableArrows₅ hS Q
  exact moduleFinite_X₂_of_exact ((hwin n).exact 1) h₂ h₁

include hS in
/-- If `RⁿQ(X₃)` and `Rⁿ⁺¹Q(X₂)` are finite, then so is `Rⁿ⁺¹Q(X₁)`. -/
theorem moduleFinite_rightDerived_succ_X₁ (n : ℕ)
    (h₃ : Module.Finite R ((Q.rightDerived n).obj S.X₃))
    (h₂ : Module.Finite R ((Q.rightDerived (n + 1)).obj S.X₂)) :
    Module.Finite R ((Q.rightDerived (n + 1)).obj S.X₁) := by
  obtain ⟨_, _, hwin⟩ := exists_delta_exact_composableArrows₅ hS Q
  exact moduleFinite_X₂_of_exact ((hwin n).exact 2) h₃ h₂

include hS in
/-- If `R⁰Q(X₂)` is finite, then so is `R⁰Q(X₁)`. -/
theorem moduleFinite_rightDerived_zero_X₁
    (h₂ : Module.Finite R ((Q.rightDerived 0).obj S.X₂)) :
    Module.Finite R ((Q.rightDerived 0).obj S.X₁) := by
  obtain ⟨_, hmono, _⟩ := exists_delta_exact_composableArrows₅ hS Q
  have : IsNoetherian R ((Q.rightDerived 0).obj S.X₂) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  exact Module.Finite.of_injective ((Q.rightDerived 0).map S.f).hom
    ((ModuleCat.mono_iff_injective _).1 hmono)

omit [EnoughInjectives B] [IsNoetherianRing R] in
/-- If `X` is a retract of `Y` and `RⁿQ(Y)` is finite, then so is `RⁿQ(X)`. -/
theorem moduleFinite_rightDerived_of_retract [HasInjectiveResolutions B] {X Y : B} (i : X ⟶ Y)
    (r : Y ⟶ X) (hri : i ≫ r = 𝟙 X) (n : ℕ)
    (h : Module.Finite R ((Q.rightDerived n).obj Y)) :
    Module.Finite R ((Q.rightDerived n).obj X) :=
  Module.Finite.of_surjective ((Q.rightDerived n).map r).hom (fun x ↦
    ⟨((Q.rightDerived n).map i).hom x, by
      rw [← ModuleCat.comp_apply, ← Functor.map_comp, hri, CategoryTheory.Functor.map_id]
      rfl⟩)

end DCAG.Cohomology.RightDerivedDelta

end
