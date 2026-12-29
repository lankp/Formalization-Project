/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/InverseSystemModuleCat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.CofilteredSystem
public import Preliminaries.HomologicalAlgebra.Abelian.InverseSystem

/-!
# The Mittag-Leffler condition for an inverse system of modules, in terms of ranges

For an inverse system of modules `F : ℕᵒᵖ ⥤ ModuleCat A` the lattice of subobjects of
`F.obj (op i)` is order isomorphic to the lattice of submodules, by
`ModuleCat.subobjectModule`, and that isomorphism carries the categorical transition image
`transitionImage F i k h` to the range of the transition map. Consequently the Mittag-Leffler
condition of Stacks Tag 02N0, which is a statement about subobjects, is equivalent to the
elementary statement that the ranges of the transition maps `F.obj (op k) → F.obj (op i)`
stabilize as `k` grows.

This file records that dictionary and the resulting criterion, which is how the condition is
verified in practice: one exhibits, for each `i`, a bound `b i` beyond which every transition
map into `F.obj (op i)` has one and the same range.

## Main results

* `subobjectModule_transitionImage` — the order isomorphism `ModuleCat.subobjectModule` sends
  the transition image `transitionImage F i k h` to `LinearMap.range` of the transition map.
* `isMittagLefflerCategorical_of_forall_exists_range_eq` — stabilization of the ranges of the
  transition maps implies the Mittag-Leffler condition.
* `isMittagLefflerCategorical_of_range_eq_of_le` and
  `isMittagLefflerCategorical_of_range_eq_submodule` — the same criterion phrased with an
  explicit bound `b : ℕ → ℕ`, the latter taking the stabilized value as a given family of
  submodules.

## References

* [Stacks Project, Tag 02N0](https://stacks.math.columbia.edu/tag/02N0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

/-- The image of a transition map of an inverse system of modules, read as a submodule through
the lattice isomorphism `ModuleCat.subobjectModule`, is the range of the corresponding linear
map. -/
theorem subobjectModule_transitionImage {A : Type u} [Ring A] {F : ℕᵒᵖ ⥤ ModuleCat.{v} A}
    (i k : ℕ) (h : i ≤ k) :
    ModuleCat.subobjectModule (F.obj (op i)) (transitionImage F i k h) =
      LinearMap.range (F.map (homOfLE h).op).hom := by
  have heq :
      Subobject.mk (image.ι (F.map (homOfLE h).op)) =
        Subobject.mk (ModuleCat.ofHom (F.map (homOfLE h).op).hom.range.subtype) :=
    Subobject.mk_eq_mk_of_comm _ _ (ModuleCat.imageIsoRange _)
      (ModuleCat.imageIsoRange_hom_subtype _)
  rw [transitionImage, heq]
  exact (ModuleCat.subobjectModule (F.obj (op i))).apply_symm_apply _

/-- The transition images `transitionImage F i k hk` and `transitionImage F i l hl` agree
exactly when the ranges of the corresponding transition maps agree. -/
private theorem transitionImage_eq_iff_range_eq {A : Type u} [Ring A]
    {F : ℕᵒᵖ ⥤ ModuleCat.{v} A} {i k l : ℕ} (hk : i ≤ k) (hl : i ≤ l) :
    transitionImage F i k hk = transitionImage F i l hl ↔
      LinearMap.range (F.map (homOfLE hk).op).hom =
        LinearMap.range (F.map (homOfLE hl).op).hom := by
  rw [← (ModuleCat.subobjectModule (F.obj (op i))).injective.eq_iff,
    subobjectModule_transitionImage, subobjectModule_transitionImage]

/-- **A range criterion for the Mittag-Leffler condition.** If for every `i` the ranges of the
transition maps `F.obj (op k) → F.obj (op i)` are eventually constant in `k`, then the inverse
system of modules `F` satisfies the Mittag-Leffler condition of Stacks Tag 02N0. -/
theorem isMittagLefflerCategorical_of_forall_exists_range_eq {A : Type u} [Ring A]
    (F : ℕᵒᵖ ⥤ ModuleCat.{v} A)
    (h : ∀ i : ℕ, ∃ c : ℕ, ∃ hic : i ≤ c, ∀ k : ℕ, ∀ hck : c ≤ k,
      LinearMap.range (F.map (homOfLE (hic.trans hck)).op).hom =
        LinearMap.range (F.map (homOfLE hic).op).hom) :
    IsMittagLefflerCategorical F := by
  intro i
  obtain ⟨c, hic, hstab⟩ := h i
  refine ⟨c, hic, fun k hck => ?_⟩
  exact (transitionImage_eq_iff_range_eq _ _).2 (hstab k hck)

/-- **A range criterion for the Mittag-Leffler condition, with an explicit bound.** If `b i` is
a bound beyond which every transition map into `F.obj (op i)` has the same range as the one
from `F.obj (op (b i))`, then `F` satisfies the Mittag-Leffler condition. -/
theorem isMittagLefflerCategorical_of_range_eq_of_le {A : Type u} [Ring A]
    (F : ℕᵒᵖ ⥤ ModuleCat.{v} A) (b : ℕ → ℕ) (hb : ∀ i, i ≤ b i)
    (h : ∀ i k, b i ≤ k → ∀ hik : i ≤ k,
      LinearMap.range (F.map (homOfLE hik).op).hom =
        LinearMap.range (F.map (homOfLE (hb i)).op).hom) :
    IsMittagLefflerCategorical F :=
  isMittagLefflerCategorical_of_forall_exists_range_eq F fun i =>
    ⟨b i, hb i, fun k hck => h i k hck _⟩

/-- **A range criterion for the Mittag-Leffler condition, with the stabilized value named.** If
every transition map `F.obj (op k) → F.obj (op i)` with `k ≥ b i` has range the given submodule
`N i`, then `F` satisfies the Mittag-Leffler condition. -/
theorem isMittagLefflerCategorical_of_range_eq_submodule {A : Type u} [Ring A]
    (F : ℕᵒᵖ ⥤ ModuleCat.{v} A) (b : ℕ → ℕ) (hb : ∀ i, i ≤ b i)
    (N : ∀ i : ℕ, Submodule A (F.obj (op i)))
    (h : ∀ i k, b i ≤ k → ∀ hik : i ≤ k, LinearMap.range (F.map (homOfLE hik).op).hom = N i) :
    IsMittagLefflerCategorical F :=
  isMittagLefflerCategorical_of_range_eq_of_le F b hb fun i k hbk hik => by
    rw [h i k hbk hik, h i (b i) le_rfl (hb i)]

end
