/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HighTwistDevissage/Cohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending

/-!
# Vanishing of cohomology on large twists

Let `P` be a property of modules on a scheme `X` and `T d`, `d : ℤ`, a family of functors of
modules.

## Main results

* `DCAG.HighTwistDevissage.exists_isZero_hgroup_twist_of_descending_devissage`: suppose that `Hᵖ(U,
  T d F) = 0` for `F` in `P` and `p > e`, and that every `F` in `P` is the quotient in a short exact
  sequence whose twists are exact, whose submodule is in `P` and whose middle term has twists
  without cohomology in positive degrees for large `d`.  Then `Hᵖ(U, T d F) = 0` for `p > 0` and
  large `d`.

## References

* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u w

namespace DCAG.HighTwistDevissage

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EnoughInjectives (SheafOfModules.{w} R)]

/-- For `p > 0`, the part of degree `p` of the cohomological `δ`-functor of the sections over `U`
vanishes at `F` if and only if `Hᵖ(U, F)` does. -/
theorem isZero_hgroup_iff_isZero_functor_obj {U : Opens X}
    {D : DeltaFunctor (SheafOfModules.{w} R) AddCommGrpCat}
    (hD : DCAG.CohomologyVanishing.IsCohomologyDeltaFunctor R U D) {p : ℕ} (hp : 0 < p)
    (F : SheafOfModules.{w} R) : IsZero ((D.functor p).obj F) ↔ IsZero (Hgroup R U p F) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by lia⟩
  exact ((hD.isoSucc m).app F).isZero_iff

variable [HasDerivedCategory (SheafOfModules.{w} R)] [HasDerivedCategory AddCommGrpCat.{w}]

/-- Suppose that `Hᵖ(U, T d F) = 0` for `F` in `P`, all `d` and `p > e`, and that every `F` in `P`
is the quotient in a short exact sequence whose twists are exact, whose submodule is in `P` and
whose middle term has twists without cohomology in positive degrees for large `d`.  Then `Hᵖ(U, T d
F) = 0` for `F` in `P`, `p > 0` and large `d`. -/
theorem exists_isZero_hgroup_twist_of_descending_devissage (U : Opens X)
    (T : ℤ → SheafOfModules.{w} R ⥤ SheafOfModules.{w} R)
    [∀ d : ℤ, (T d).PreservesZeroMorphisms] (P : SheafOfModules.{w} R → Prop) (e : ℕ)
    (hbound : ∀ p : ℕ, e < p → ∀ F : SheafOfModules.{w} R, P F → ∀ d : ℤ,
      IsZero (Hgroup R U p ((T d).obj F)))
    (step : ∀ F : SheafOfModules.{w} R, P F →
      ∃ S : ShortComplex (SheafOfModules.{w} R), S.X₃ = F ∧ P S.X₁ ∧
        (∀ d : ℤ, (S.map (T d)).ShortExact) ∧
        ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → ∀ m : ℕ, 0 < m →
          IsZero (Hgroup R U m ((T d).obj S.X₂)))
    (p : ℕ) (hp : 0 < p) (F : SheafOfModules.{w} R) (hF : P F) :
    ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → IsZero (Hgroup R U p ((T d).obj F)) := by
  have hD := DCAG.CohomologyVanishing.isCohomologyDeltaFunctorRightDerived R U
  obtain ⟨d₀, hd₀⟩ := exists_isZero_obj_twist_of_descending_devissage
    (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (secF R U)) T P e
    (fun q hq G hG d =>
      (isZero_hgroup_iff_isZero_functor_obj R hD (by lia) _).2 (hbound q hq G hG d))
    (fun G hG => by
      obtain ⟨S, hX₃, hP₁, hSE, d₂, hd₂⟩ := step G hG
      exact ⟨S, hX₃, hP₁, hSE, d₂, fun d hd m hm =>
        (isZero_hgroup_iff_isZero_functor_obj R hD hm _).2 (hd₂ d hd m hm)⟩)
    p hp F hF
  exact ⟨d₀, fun d hd => (isZero_hgroup_iff_isZero_functor_obj R hD hp _).1 (hd₀ d hd)⟩

end DCAG.HighTwistDevissage

end
