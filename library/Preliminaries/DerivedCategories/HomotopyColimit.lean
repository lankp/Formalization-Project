/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/HomotopyColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Homotopy colimits in a pretriangulated category

Let `F : ℕ ⥤ D` be a sequence `K₀ ⟶ K₁ ⟶ ⋯` in a pretriangulated category whose coproduct exists. A
homotopy colimit of the sequence is an object `K` with a distinguished triangle
`∐ Kₙ ⟶ ∐ Kₙ ⟶ K ⟶ (∐ Kₙ)⟦1⟧` whose first morphism is `1 - fₙ` on `Kₙ`, for the transition map
`fₙ : Kₙ ⟶ Kₙ₊₁`. It exists, and it is unique up to an isomorphism that is not unique.

## Main definitions

* `CategoryTheory.Pretriangulated.IsHomotopyColimit`: the object `K` is a homotopy colimit of the
  sequence.
* `CategoryTheory.Pretriangulated.IsHomotopyColimitWith`: the object `K` is a homotopy colimit of
  the sequence with given coprojections `Kₙ ⟶ K`.

## Main results

* `CategoryTheory.Pretriangulated.IsHomotopyColimitWith.map`,
  `CategoryTheory.Pretriangulated.IsHomotopyColimit.map`: a triangulated functor that preserves the
  coproduct of the sequence preserves the homotopy colimits.

## References

* [Stacks Project, Tag 090Z](https://stacks.math.columbia.edu/tag/090Z)
* [Stacks Project, Tag 0CRH](https://stacks.math.columbia.edu/tag/0CRH)
-/

@[expose] public section

universe v u v' u'

namespace CategoryTheory.Pretriangulated

open Limits

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The object `K` is a homotopy colimit of the sequence `F : ℕ ⥤ D` whose coproduct exists: there
is a distinguished triangle `∐ Kₙ ⟶ ∐ Kₙ ⟶ K ⟶ (∐ Kₙ)⟦1⟧` whose first morphism is `1 - fₙ` on
`Kₙ = F.obj n`, for the transition map `fₙ : Kₙ ⟶ Kₙ₊₁`. -/
@[stacks 090Z]
def IsHomotopyColimit (F : ℕ ⥤ D) [HasCoproduct F.obj] (K : D) : Prop :=
  ∃ (p : ∐ F.obj ⟶ K) (q : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧),
    Triangle.mk (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) p q ∈ distTriang D

/-- The object `K` is a homotopy colimit of the sequence `F : ℕ ⥤ D` with the coprojections
`c n : Kₙ ⟶ K`: there is a triangle as in `IsHomotopyColimit` whose second morphism is `c n` on
`Kₙ`. -/
def IsHomotopyColimitWith (F : ℕ ⥤ D) [HasCoproduct F.obj] (K : D)
    (c : ∀ n, F.obj n ⟶ K) : Prop :=
  ∃ (p : ∐ F.obj ⟶ K) (q : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧),
    Triangle.mk (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) p q ∈ distTriang D ∧
    ∀ n, Sigma.ι F.obj n ≫ p = c n

/-- An object isomorphic to a homotopy colimit is one too, with the composites as coprojections. -/
theorem IsHomotopyColimitWith.of_iso {F : ℕ ⥤ D} [HasCoproduct F.obj] {K K' : D}
    {c : ∀ n, F.obj n ⟶ K} (h : IsHomotopyColimitWith F K c) (e : K ≅ K') :
    IsHomotopyColimitWith F K' (fun n ↦ c n ≫ e.hom) := by
  obtain ⟨p, q, hT, hc⟩ := h
  exact ⟨p ≫ e.hom, e.inv ≫ q, isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp)),
    fun n ↦ by rw [← Category.assoc, hc]⟩

/-! ### The image of a derived colimit under a triangulated functor -/

section Map

variable {E : Type u'} [Category.{v'} E] [Preadditive E]

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- The morphism `∐ G(Kₙ) ⟶ G(∐ Kₙ)` commutes with the endomorphism of `∐ G(Kₙ)` that is `1 - G(fₙ)`
on `G(Kₙ)` and the image under `G` of the endomorphism of `∐ Kₙ` that is `1 - fₙ` on `Kₙ`. -/
private lemma desc_oneSub_comp_sigmaComparison (F : ℕ ⥤ D) [HasCoproduct F.obj] (G : D ⥤ E)
    [G.Additive] [HasCoproduct fun n ↦ G.obj (F.obj n)] :
    (Sigma.desc fun n ↦ Sigma.ι (fun m ↦ G.obj (F.obj m)) n -
          G.map (F.map (homOfLE (Nat.le_succ n))) ≫
            Sigma.ι (fun m ↦ G.obj (F.obj m)) (n + 1)) ≫ sigmaComparison G F.obj =
      sigmaComparison G F.obj ≫ G.map (Sigma.desc fun n ↦ Sigma.ι F.obj n -
        F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) := by
  rw [sigmaComparison_map_desc]
  refine Sigma.hom_ext _ _ fun n ↦ ?_
  simp [Preadditive.sub_comp, ι_comp_sigmaComparison]

variable [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E]

/-- Let `G` be a triangulated functor that preserves the coproduct of the sequence. If `K` is a
homotopy colimit of the sequence with the coprojections `c n`, then `G(K)` is one of the image of
the sequence with the coprojections `G(c n)`. -/
theorem IsHomotopyColimitWith.map {F : ℕ ⥤ D} [HasCoproduct F.obj] {K : D}
    {c : ∀ n, F.obj n ⟶ K} (h : IsHomotopyColimitWith F K c) (G : D ⥤ E) [G.CommShift ℤ]
    [G.IsTriangulated] [HasCoproduct (F ⋙ G).obj]
    [PreservesColimit (Discrete.functor F.obj) G] :
    IsHomotopyColimitWith (F ⋙ G) (G.obj K) (fun n ↦ G.map (c n)) := by
  have : HasCoproduct fun n ↦ G.obj (F.obj n) := ‹HasCoproduct (F ⋙ G).obj›
  obtain ⟨p, q, hT, hc⟩ := h
  set e := asIso (sigmaComparison G F.obj)
  have hδ : ((G.map q ≫ (G.commShiftIso (1 : ℤ)).hom.app (∐ F.obj)) ≫
        (shiftFunctor E (1 : ℤ)).map e.inv) ≫ (shiftFunctor E (1 : ℤ)).map e.hom =
      𝟙 (G.obj K) ≫ G.map q ≫ (G.commShiftIso (1 : ℤ)).hom.app (∐ F.obj) := by
    rw [Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
    simp
  refine ⟨e.hom ≫ G.map p,
    (G.map q ≫ (G.commShiftIso (1 : ℤ)).hom.app (∐ F.obj)) ≫
      (shiftFunctor E (1 : ℤ)).map e.inv, ?_, fun n ↦ ?_⟩
  · exact isomorphic_distinguished _ (G.map_distinguished _ hT) _
      (Triangle.isoMk _ _ e e (Iso.refl _) (desc_oneSub_comp_sigmaComparison F G)
        (Category.comp_id _) hδ)
  · have hι : Sigma.ι (F ⋙ G).obj n ≫ sigmaComparison G F.obj = G.map (Sigma.ι F.obj n) :=
      ι_comp_sigmaComparison G F.obj n
    rw [← Category.assoc, show e.hom = sigmaComparison G F.obj from rfl, hι, ← G.map_comp, hc]

/-- Let `G` be a triangulated functor that preserves the coproduct of the sequence. If `K` is a
homotopy colimit of the sequence, then `G(K)` is one of the image of the sequence. -/
theorem IsHomotopyColimit.map {F : ℕ ⥤ D} [HasCoproduct F.obj] {K : D}
    (h : IsHomotopyColimit F K) (G : D ⥤ E) [G.CommShift ℤ] [G.IsTriangulated]
    [HasCoproduct (F ⋙ G).obj] [PreservesColimit (Discrete.functor F.obj) G] :
    IsHomotopyColimit (F ⋙ G) (G.obj K) := by
  obtain ⟨p, q, hT⟩ := h
  obtain ⟨p', q', hT', -⟩ := IsHomotopyColimitWith.map ⟨p, q, hT, fun _ ↦ rfl⟩ G
  exact ⟨p', q', hT'⟩

end Map

end CategoryTheory.Pretriangulated

end
