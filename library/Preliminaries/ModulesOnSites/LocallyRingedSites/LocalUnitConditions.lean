/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/LocalUnitConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local units on a ringed site

## References

* [Stacks Project, Tag 04ES](https://stacks.math.columbia.edu/tag/04ES)
-/

@[expose] public section

namespace DCAG.Sheaves.LocallyRingedSite

open CategoryTheory Opposite

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The ring `O(U)`. -/
abbrev sections (O : Sheaf J CommRingCat.{v}) (U : C) : Type v := O.1.obj (op U)

/-- The restriction of a section. -/
abbrev restrict (O : Sheaf J CommRingCat.{v}) {U V : C} (g : V ⟶ U)
    (f : sections O U) : sections O V := (O.1.map g.op) f

/-- The section `g` is a unit. -/
def Invertible (O : Sheaf J CommRingCat.{v}) {U : C} (g : sections O U) : Prop :=
  IsUnit g

/-- The sections `f i` generate the unit ideal. -/
def GeneratesUnitIdeal (O : Sheaf J CommRingCat.{v}) {U : C} {n : ℕ}
    (f : Fin n → sections O U) : Prop :=
  ∃ a : Fin n → sections O U, (∑ i, a i * f i) = 1

/-- The predicate `P` holds for all arrows of a covering sieve of `U`. -/
def LocallyOnCovering (J : GrothendieckTopology C) (U : C)
    (P : ⦃V : C⦄ → (V ⟶ U) → Prop) : Prop :=
  ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S.arrows g → P g

/-- For each section `f`, locally `f` or `1 - f` is a unit. -/
def IsLocallyUnitOrOneSub (O : Sheaf J CommRingCat.{v}) : Prop :=
  ∀ (U : C) (f : sections O U),
    LocallyOnCovering J U
      (fun {_} g ↦ Invertible O (restrict O g f) ∨ Invertible O (restrict O g (1 - f)))

/-- If finitely many sections generate the unit ideal, then locally one of them is a unit. -/
def HasLocalUnitOfGenerates (O : Sheaf J CommRingCat.{v}) : Prop :=
  ∀ (U : C) (n : ℕ), 0 < n → ∀ (f : Fin n → sections O U), GeneratesUnitIdeal O f →
    LocallyOnCovering J U
      (fun {_} g ↦ ∃ i : Fin n, Invertible O (restrict O g (f i)))

/-- Restriction respects composition. -/
theorem restrict_comp (O : Sheaf J CommRingCat.{v}) {U V W : C} (g : V ⟶ U)
    (g' : W ⟶ V) (f : sections O U) :
    restrict O (g' ≫ g) f = restrict O g' (restrict O g f) := by
  simp [restrict]

/-- Restriction is multiplicative. -/
theorem restrict_mul (O : Sheaf J CommRingCat.{v}) {U V : C} (g : V ⟶ U)
    (a b : sections O U) :
    restrict O g (a * b) = restrict O g a * restrict O g b := by
  simp [restrict]

/-- The restriction of a unit is a unit. -/
theorem isUnit_restrict (O : Sheaf J CommRingCat.{v}) {U V : C} (g : V ⟶ U)
    {f : sections O U} (h : IsUnit f) : IsUnit (restrict O g f) :=
  h.map (O.1.map g.op).hom

/-- A predicate that holds locally on the members of a covering holds locally. -/
theorem LocallyOnCovering.refine {U : C} (P : ⦃V : C⦄ → (V ⟶ U) → Prop)
    (S : Sieve U) (hS : S ∈ J U)
    (h : ∀ ⦃V : C⦄ (g : V ⟶ U), S.arrows g →
      LocallyOnCovering J V (fun {_} g' ↦ P (g' ≫ g))) :
    LocallyOnCovering J U P := by
  choose R hR hRP using h
  refine ⟨Sieve.bind S.arrows R, ?_, ?_⟩
  · exact J.bind_covering hS (fun _ _ H ↦ hR _ H)
  · rintro Z k hk
    obtain ⟨V, g', g, H, hg', rfl⟩ := hk
    exact hRP g H g' hg'

/-- If `P` implies `Q` and `P` holds locally, then so does `Q`. -/
theorem LocallyOnCovering.mono {U : C} {P Q : ⦃V : C⦄ → (V ⟶ U) → Prop}
    (h : LocallyOnCovering J U P)
    (hPQ : ∀ ⦃V : C⦄ (g : V ⟶ U), P g → Q g) :
    LocallyOnCovering J U Q := by
  obtain ⟨S, hS, hP⟩ := h
  exact ⟨S, hS, fun _ g hg ↦ hPQ g (hP g hg)⟩

/-- If `a₀ f₀ + a₁ f₁ = 1`, then locally `f₀` or `f₁` is a unit. -/
theorem locallyOnCovering_invertible_or (O : Sheaf J CommRingCat.{v}) (h1 : IsLocallyUnitOrOneSub O)
    {U : C} (f₀ f₁ a₀ a₁ : sections O U) (hgen : a₀ * f₀ + a₁ * f₁ = 1) :
    LocallyOnCovering J U
      (fun {_} g ↦ Invertible O (restrict O g f₀) ∨ Invertible O (restrict O g f₁)) := by
  refine (h1 U (a₀ * f₀)).mono ?_
  rintro V g (hf | hf)
  · rw [restrict_mul] at hf
    exact Or.inl (isUnit_of_mul_isUnit_right hf)
  · rw [show (1 : sections O U) - a₀ * f₀ = a₁ * f₁ by rw [← hgen]; ring,
      restrict_mul] at hf
    exact Or.inr (isUnit_of_mul_isUnit_right hf)

/-- If finitely many sections generate the unit ideal, then locally one of them is a unit. -/
theorem locallyOnCovering_exists_invertible (O : Sheaf J CommRingCat.{v})
    (h1 : IsLocallyUnitOrOneSub O) :
    ∀ (n : ℕ), 0 < n → ∀ (U : C) (f : Fin n → sections O U), GeneratesUnitIdeal O f →
      LocallyOnCovering J U
        (fun {_} g ↦ ∃ i : Fin n, Invertible O (restrict O g (f i))) := by
  intro n
  induction n with
  | zero => exact fun h ↦ absurd h (Nat.lt_irrefl 0)
  | succ m ih =>
    intro _ U f ⟨a, ha⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hf0 : a 0 * f 0 = 1 := by simpa [Fin.sum_univ_one] using ha
      exact ⟨⊤, J.top_mem U, fun V g _ ↦
        ⟨0, isUnit_restrict O g (IsUnit.of_mul_eq_one_right (a 0) hf0)⟩⟩
    · have hsum : a (Fin.last m) * f (Fin.last m) +
          1 * ∑ i : Fin m, a i.castSucc * f i.castSucc = 1 := by
        rw [Fin.sum_univ_castSucc] at ha
        rwa [one_mul, add_comm]
      obtain ⟨S, hS, hP⟩ := locallyOnCovering_invertible_or O h1 (f (Fin.last m))
        (∑ i : Fin m, a i.castSucc * f i.castSucc) (a (Fin.last m)) 1 hsum
      refine LocallyOnCovering.refine _ S hS fun V g hg ↦ ?_
      rcases hP g hg with hfl | hdl
      · exact ⟨⊤, J.top_mem V, fun W g' _ ↦
          ⟨Fin.last m, by rw [restrict_comp]; exact isUnit_restrict O g' hfl⟩⟩
      · have hgenV : GeneratesUnitIdeal O (fun i : Fin m ↦ restrict O g (f i.castSucc)) := by
          obtain ⟨u, hu⟩ := hdl
          refine ⟨fun i ↦ ↑u⁻¹ * restrict O g (a i.castSucc), ?_⟩
          have hsumV :
              ∑ i : Fin m, restrict O g (a i.castSucc) * restrict O g (f i.castSucc) = ↑u := by
            rw [hu]
            simp only [restrict, map_sum, map_mul]
          simp_rw [mul_assoc, ← Finset.mul_sum, hsumV, Units.inv_mul]
        refine (ih hm V _ hgenV).mono ?_
        exact fun W g' ⟨i, hi⟩ ↦ ⟨i.castSucc, by rw [restrict_comp]; exact hi⟩

/-- If for each `f` locally `f` or `1 - f` is a unit, then locally one of finitely many generators
of the unit ideal is a unit. -/
theorem hasLocalUnitOfGenerates_of_isLocallyUnitOrOneSub (O : Sheaf J CommRingCat.{v})
    (h1 : IsLocallyUnitOrOneSub O) : HasLocalUnitOfGenerates O :=
  fun U n hn f hgen ↦ locallyOnCovering_exists_invertible O h1 n hn U f hgen

end DCAG.Sheaves.LocallyRingedSite
