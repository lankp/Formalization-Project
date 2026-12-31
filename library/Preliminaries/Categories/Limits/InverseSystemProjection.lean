/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/
PushforwardBoundedCohomologicalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Projections of a limit or a derived limit of an inverse system

Let `⋯ ⟶ X₁ ⟶ X₀` be an inverse system.

## Main results

* `CategoryTheory.Functor.isEventuallyConstantTo_of_isIso_succ`: the system is eventually constant
  if the transition maps `Xₙ₊₁ ⟶ Xₙ` are isomorphisms for `n ≥ N`.
* `CategoryTheory.Limits.mono_map_comp_π_of_comp_eq_zero`: in a preadditive category, if the
  composite of `p : L ⟶ ∏ₙ Xₙ` with the difference map `(xₙ) ↦ (xₙ - f(xₙ₊₁))` vanishes, then a
  functor sends the projection `L ⟶ X_N` to a monomorphism as soon as it does so for `p` and for the
  transition maps beyond `N`.
-/

public section

namespace CategoryTheory

/-- An inverse system whose transition maps `F(n + 1) ⟶ F(n)` are isomorphisms for `n ≥ N` is
eventually constant with value `F(N)`. -/
theorem Functor.isEventuallyConstantTo_of_isIso_succ {C : Type*} [Category* C] (F : ℕᵒᵖ ⥤ C)
    (N : ℕ) (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op)) :
    F.IsEventuallyConstantTo (.op N) := by
  suffices H : ∀ (m : ℕ) (hm : N ≤ m), IsIso (F.map (homOfLE hm).op) from
    fun m f ↦ H m.unop (leOfHom f.unop)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact inferInstanceAs (IsIso (F.map (𝟙 _)))
  | succ m hm ih =>
    have := h m hm
    have : IsIso (F.map ((homOfLE (Nat.le_succ m)).op ≫ (homOfLE hm).op)) := by
      rw [F.map_comp]
      infer_instance
    exact this

namespace Limits

/-- Let `fₙ : Xₙ₊₁ ⟶ Xₙ` be an inverse system in a preadditive category, `p : L ⟶ ∏ₙ Xₙ` a map whose
composite with the difference map `(xₙ) ↦ (xₙ - fₙ(xₙ₊₁))` vanishes, and `G` a functor that
preserves the product.  If `G` sends `p` and the maps `fₙ` with `n ≥ N` to monomorphisms, then it
does so for the projection `L ⟶ X_N`. -/
theorem mono_map_comp_π_of_comp_eq_zero {D A : Type*} [Category* D] [Preadditive D]
    [Category* A] {X : ℕ → D} {f : ∀ n, X (n + 1) ⟶ X n} [HasProduct X] {L : D} (p : L ⟶ ∏ᶜ X)
    (hp : p ≫ (Pi.lift fun n ↦ Pi.π X n - Pi.π X (n + 1) ≫ f n) = 0) (G : D ⥤ A)
    [PreservesLimit (Discrete.functor X) G] [Mono (G.map p)] (N : ℕ)
    (hf : ∀ n, N ≤ n → Mono (G.map (f n))) : Mono (G.map (p ≫ Pi.π X N)) := by
  have hs (n : ℕ) : p ≫ Pi.π X n = (p ≫ Pi.π X (n + 1)) ≫ f n := by
    simpa [Preadditive.comp_sub, sub_eq_zero] using hp =≫ Pi.π X n
  refine ⟨fun g h e ↦ (cancel_mono (G.map p)).1
    ((isLimitOfPreserves G (productIsProduct X)).hom_ext fun ⟨n⟩ ↦ ?_)⟩
  suffices g ≫ G.map (p ≫ Pi.π X n) = h ≫ G.map (p ≫ Pi.π X n) by simpa using this
  rcases le_total N n with hn | hn
  · induction n, hn using Nat.le_induction with
    | base => exact e
    | succ n hn ih =>
      have := hf n hn
      rw [← cancel_mono (G.map (f n)), Category.assoc, Category.assoc, ← G.map_comp, ← hs, ih]
  · induction hn using Nat.decreasingInduction with
    | self => exact e
    | of_succ n hn ih => rw [hs, G.map_comp, reassoc_of% ih]

end Limits

end CategoryTheory
