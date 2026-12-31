/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/HomotopyColimitCoprojections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.Tags.StacksAttribute

/-!
# Homotopy colimits with their coprojections

Let `K₀ ⟶ K₁ ⟶ ⋯` be a sequence in a pretriangulated category whose coproduct exists.

## Main definitions

* `CategoryTheory.Pretriangulated.IsHomotopyColimitWithCoprojections`: the object `K` with the
  morphisms `iₙ : Kₙ ⟶ K` and `c : K ⟶ (∐ Kₙ)⟦1⟧` is a homotopy colimit of the sequence.

## Main results

* `CategoryTheory.Pretriangulated.exists_isHomotopyColimitWithCoprojections`: a homotopy colimit
  exists.
* `CategoryTheory.Pretriangulated.exists_iso_of_isHomotopyColimitWithCoprojections`: two homotopy
  colimits are isomorphic, compatibly with the morphisms `iₙ` and `c`. The isomorphism is not
  unique.

## References

* [Stacks Project, Tag 0CRH](https://stacks.math.columbia.edu/tag/0CRH)
* [Stacks Project, Tag 090Z](https://stacks.math.columbia.edu/tag/090Z)
* [Stacks Project, Tag 014A](https://stacks.math.columbia.edu/tag/014A)
-/

@[expose] public section

universe v u

namespace CategoryTheory.Pretriangulated

open Limits

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The object `K` with the morphisms `iₙ : Kₙ ⟶ K` and `c : K ⟶ (∐ Kₙ)⟦1⟧` is a homotopy colimit of
the sequence `K₀ ⟶ K₁ ⟶ ⋯` with transition maps `fₙ`: one has `fₙ ≫ iₙ₊₁ = iₙ`, and
`∐ Kₙ ⟶ ∐ Kₙ ⟶ K ⟶ (∐ Kₙ)⟦1⟧` is a distinguished triangle, where the first morphism is `1 - fₙ` on
`Kₙ` and the second is given by the `iₙ`. -/
def IsHomotopyColimitWithCoprojections (F : ℕ ⥤ D) [HasCoproduct F.obj] (K : D)
    (i : ∀ n : ℕ, F.obj n ⟶ K) (c : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧) : Prop :=
  (∀ n : ℕ, F.map (homOfLE (Nat.le_succ n)) ≫ i (n + 1) = i n) ∧
    Triangle.mk (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) (Sigma.desc i) c ∈ distTriang D

namespace IsHomotopyColimitWithCoprojections

variable {F : ℕ ⥤ D} [HasCoproduct F.obj] {K : D} {i : ∀ n : ℕ, F.obj n ⟶ K}
  {c : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧}

/-- The distinguished triangle of a homotopy colimit. -/
theorem mem_distTriang (h : IsHomotopyColimitWithCoprojections F K i c) :
    Triangle.mk (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) (Sigma.desc i) c ∈
      distTriang D :=
  h.2

/-- The coprojections of a homotopy colimit are compatible with the transition maps. -/
theorem map_comp_ι (h : IsHomotopyColimitWithCoprojections F K i c) (n : ℕ) :
    F.map (homOfLE (Nat.le_succ n)) ≫ i (n + 1) = i n :=
  h.1 n

end IsHomotopyColimitWithCoprojections

/-- If the triangle `∐ Kₙ ⟶ ∐ Kₙ ⟶ K ⟶ (∐ Kₙ)⟦1⟧` given by the transition maps, the `iₙ` and `c` is
distinguished, then `K` is a homotopy colimit with the coprojections `iₙ`. -/
theorem isHomotopyColimitWithCoprojections_of_distTriang {F : ℕ ⥤ D} [HasCoproduct F.obj] {K : D}
    (i : ∀ n : ℕ, F.obj n ⟶ K) (c : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) (Sigma.desc i) c ∈
      distTriang D) :
    IsHomotopyColimitWithCoprojections F K i c := by
  refine ⟨fun n ↦ ?_, hT⟩
  have hz := comp_distTriang_mor_zero₁₂ _ hT
  have hz' := congrArg (fun f ↦ Sigma.ι F.obj n ≫ f) hz
  simp only [Triangle.mk_mor₁, Triangle.mk_mor₂, comp_zero] at hz'
  rw [← Category.assoc, Sigma.ι_comp_desc, Preadditive.sub_comp, Category.assoc, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc] at hz'
  exact (sub_eq_zero.mp hz').symm

/-- A distinguished triangle with the second morphism `p : ∐ Kₙ ⟶ K` makes `K` a homotopy colimit
with the restrictions of `p` as coprojections. -/
private theorem isHomotopyColimitWithCoprojections_of_distTriang_comp {F : ℕ ⥤ D}
    [HasCoproduct F.obj] {K : D} (p : (∐ F.obj) ⟶ K) (c : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) p c ∈ distTriang D) :
    IsHomotopyColimitWithCoprojections F K (fun n ↦ Sigma.ι F.obj n ≫ p) c := by
  refine isHomotopyColimitWithCoprojections_of_distTriang _ _ ?_
  rwa [show (Sigma.desc fun n ↦ Sigma.ι F.obj n ≫ p) = p from
    Sigma.hom_ext _ _ fun n ↦ Sigma.ι_comp_desc _ _]

/-- A sequence whose coproduct exists has a homotopy colimit. -/
theorem exists_isHomotopyColimitWithCoprojections (F : ℕ ⥤ D) [HasCoproduct F.obj] :
    ∃ (K : D) (i : ∀ n : ℕ, F.obj n ⟶ K) (c : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧),
      IsHomotopyColimitWithCoprojections F K i c := by
  obtain ⟨K, p, c, hT⟩ := distinguished_cocone_triangle
    (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1))
  exact ⟨K, _, c, isHomotopyColimitWithCoprojections_of_distTriang_comp _ _ hT⟩

/-- Let `(K, iₙ, c)` and `(K', i'ₙ, c')` be homotopy colimits of the same sequence. Then there is an
isomorphism `φ : K ≅ K'` with `iₙ ≫ φ = i'ₙ` for all `n` and `φ ≫ c' = c`. -/
@[stacks 0CRH]
theorem exists_iso_of_isHomotopyColimitWithCoprojections {F : ℕ ⥤ D} [HasCoproduct F.obj]
    {K : D} {i : ∀ n : ℕ, F.obj n ⟶ K} {c : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧}
    (h : IsHomotopyColimitWithCoprojections F K i c)
    {K' : D} {i' : ∀ n : ℕ, F.obj n ⟶ K'} {c' : K' ⟶ (∐ F.obj)⟦(1 : ℤ)⟧}
    (h' : IsHomotopyColimitWithCoprojections F K' i' c') :
    ∃ φ : K ≅ K', (∀ n : ℕ, i n ≫ φ.hom = i' n) ∧ φ.hom ≫ c' = c := by
  obtain ⟨ψ, hψ₂, hψ₃⟩ := complete_distinguished_triangle_morphism
    (Triangle.mk _ (Sigma.desc i) c) (Triangle.mk _ (Sigma.desc i') c')
    h.mem_distTriang h'.mem_distTriang (𝟙 _) (𝟙 _) (by simp)
  have hdesc : Sigma.desc i ≫ ψ = Sigma.desc i' := by
    simpa only [Triangle.mk_mor₂, Category.id_comp] using hψ₂
  have hc : ψ ≫ c' = c := by
    refine Eq.symm ?_
    simpa only [Triangle.mk_mor₃, CategoryTheory.Functor.map_id, Category.comp_id] using hψ₃
  have hiso : IsIso ψ :=
    isIso₃_of_isIso₁₂
      (Triangle.homMk (Triangle.mk _ (Sigma.desc i) c) (Triangle.mk _ (Sigma.desc i') c')
        (𝟙 _) (𝟙 _) ψ (by simp) hψ₂ hψ₃)
      h.mem_distTriang h'.mem_distTriang
      (by simp only [Triangle.homMk_hom₁]; infer_instance)
      (by simp only [Triangle.homMk_hom₂]; infer_instance)
  refine ⟨@asIso _ _ _ _ ψ hiso, fun n ↦ ?_, hc⟩
  calc i n ≫ ψ = (Sigma.ι F.obj n ≫ Sigma.desc i) ≫ ψ := by rw [Sigma.ι_comp_desc]
    _ = Sigma.ι F.obj n ≫ Sigma.desc i' := by rw [Category.assoc, hdesc]
    _ = i' n := Sigma.ι_comp_desc _ _

end CategoryTheory.Pretriangulated

end
