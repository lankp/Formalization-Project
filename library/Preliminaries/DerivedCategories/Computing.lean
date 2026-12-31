/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Preliminaries.Categories.Localization.Saturated.Closure
public import Preliminaries.DerivedCategories.DefinedAt

/-!
# Objects that compute a right derived functor everywhere

Let `S` be a saturated multiplicative system. If each object has a morphism in `S` to an object of a
class `I`, and `F` inverts the morphisms of `S` between objects of `I`, then the right derived
functor of `F` is defined everywhere and the objects of `I` compute it.

## Main results

* `CategoryTheory.EssentiallyConstantInd.exists_isEssentiallyConstantWith_of_isIso_map`: a criterion
  for a filtered diagram to be essentially constant with the value at a given index.
* `DCAG.DerivedFunctor.Computing.rightDerived_everywhereDefined_and_computes`: the statement above.

## References

* [Stacks Project, Tag 06XN](https://stacks.math.columbia.edu/tag/06XN)
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

namespace EssentiallyConstantInd

/-- Let `M` be a filtered diagram and `i` an index such that each morphism `i ⟶ j` has a composite
`i ⟶ k` that `M` inverts. Then `M` is essentially constant with value `M.obj i`. -/
theorem exists_isEssentiallyConstantWith_of_isIso_map {J C : Type*} [Category* J] [IsFiltered J]
    [Category* C] (M : J ⥤ C) (i : J)
    (h : ∀ ⦃j : J⦄ (f : i ⟶ j), ∃ (k : J) (g : j ⟶ k), IsIso (M.map (f ≫ g))) :
    ∃ (c : Cocone M) (r : c.pt ⟶ M.obj i), IsEssentiallyConstantWith M c i r ∧
      IsIso (c.ι.app i) := by
  have exists_span (j : J) : ∃ (k : J) (a : i ⟶ k) (_ : j ⟶ k), IsIso (M.map a) := by
    obtain ⟨k, g, hg⟩ := h (IsFiltered.leftToMax i j)
    exact ⟨k, _, IsFiltered.rightToMax i j ≫ g, hg⟩
  choose k a u ha using exists_span
  have unique {j l : J} (b : i ⟶ l) (v : j ⟶ l) [IsIso (M.map b)] :
      M.map (u j) ≫ inv (M.map (a j)) = M.map v ≫ inv (M.map b) := by
    obtain ⟨m, p, q, h₁, h₂⟩ := IsFiltered.bowtie (a j) b (u j) v
    obtain ⟨n, g, hg⟩ := h (a j ≫ p)
    have hp : IsIso (M.map (p ≫ g)) := by
      rw [Category.assoc, M.map_comp] at hg
      exact IsIso.of_isIso_comp_left (M.map (a j)) _
    rw [IsIso.comp_inv_eq, ← cancel_mono (M.map (p ≫ g))]
    have h₁' : b ≫ q ≫ g = a j ≫ p ≫ g := by rw [← reassoc_of% h₁]
    have h₂' : u j ≫ p ≫ g = v ≫ q ≫ g := by rw [reassoc_of% h₂]
    rw [← M.map_comp, h₂', Category.assoc, Category.assoc, ← M.map_comp (a j), ← h₁', M.map_comp b,
      IsIso.inv_hom_id_assoc, M.map_comp]
  let c : Cocone M :=
    { pt := M.obj i
      ι := { app j := M.map (u j) ≫ inv (M.map (a j))
             naturality j j' f := by
              simpa using (unique (a j') (f ≫ u j')).symm } }
  have hc : c.ι.app i = 𝟙 _ := (unique (𝟙 i) (𝟙 i)).trans (by simp)
  refine ⟨c, 𝟙 _, ⟨(Category.id_comp _).trans hc, fun j ↦ ⟨k j, a j, u j, ?_⟩⟩, ?_⟩
  · simp [c]
  · rw [hc]
    infer_instance

end EssentiallyConstantInd

/-- If `S` is saturated with a left calculus of fractions, then `g` is in `S` whenever `f` and
`f ≫ g` are. -/
private lemma MorphismProperty.IsSaturatedMultiplicative.of_precomp {D : Type*} [Category* D]
    {S : MorphismProperty D} [S.HasLeftCalculusOfFractions] (hS : S.IsSaturatedMultiplicative)
    {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : S f) (hfg : S (f ≫ g)) : S g := by
  obtain ⟨φ, hφ⟩ := (MorphismProperty.RightFraction.mk (f ≫ g) hfg f).exists_leftFraction
  have hφ' : f ≫ φ.s = f ≫ g ≫ φ.f := hφ.trans (Category.assoc _ _ _)
  obtain ⟨W, t, ht, h⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext _ _ f hf hφ'
  refine hS.mem_of_comp_mem_comp f g (φ.f ≫ t) hfg ?_
  rw [← Category.assoc, ← h]
  exact S.comp_mem _ _ φ.hs ht

end CategoryTheory

namespace DCAG.DerivedFunctor.Computing

/-- Let `S` be a saturated multiplicative system with a left calculus of fractions and `F` a
functor. Let `I` be a set of objects such that each object has a morphism in `S` to an object of
`I`, and such that `F` inverts the morphisms of `S` between objects of `I`. Then the right derived
functor of `F` is defined everywhere, and each object of `I` computes it. -/
@[stacks 06XN "(1)"]
theorem rightDerived_everywhereDefined_and_computes
    {D : Type*} [Category* D] {D' : Type*} [Category* D'] (F : D ⥤ D') (S : MorphismProperty D)
    [S.HasLeftCalculusOfFractions]
    (hSat : S.IsSaturatedMultiplicative)
    (I : Set D)
    (h1 : ∀ X : D, ∃ (X' : D) (s : X ⟶ X'), S s ∧ X' ∈ I)
    (h2 : ∀ ⦃X X' : D⦄ (s : X ⟶ X'), S s → X ∈ I → X' ∈ I → IsIso (F.map s)) :
    F.IsRightDerivable S ∧ ∀ X ∈ I, F.ComputesRightDerived S X := by
  have key {X : D} (s : S.Under ⊤ X) (hs : s.right ∈ I) :=
    EssentiallyConstantInd.exists_isEssentiallyConstantWith_of_isIso_map
      (MorphismProperty.Under.forget S ⊤ X ⋙ Under.forget X ⋙ F) s fun t f ↦ by
        obtain ⟨Z, g, hg, hZ⟩ := h1 t.right
        have hfg : S (s.hom ≫ f.right ≫ g) := by
          rw [← Category.assoc, MorphismProperty.Under.w]
          exact S.comp_mem _ _ t.prop hg
        exact ⟨.mk ⊤ (t.hom ≫ g) (S.comp_mem _ _ t.prop hg), MorphismProperty.Under.homMk g rfl,
          h2 _ (hSat.of_precomp s.prop hfg) hs hZ⟩
  refine ⟨fun X ↦ ?_, fun X hX ↦ ?_⟩
  · obtain ⟨X', s, hs, hX'⟩ := h1 X
    obtain ⟨c, r, hc, -⟩ := key (.mk ⊤ s hs) hX'
    exact ⟨c, (F.isRightDerivedValueAt_iff S X c).2 ⟨_, r, hc⟩⟩
  · obtain ⟨c, r, hc, hi⟩ := key (.mk ⊤ (𝟙 X) (S.id_mem X)) hX
    exact (F.computesRightDerived_iff S X).2 ⟨c, ⟨_, r, hc⟩, hi⟩

end DCAG.DerivedFunctor.Computing
