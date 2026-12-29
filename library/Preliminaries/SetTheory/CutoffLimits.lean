/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/CutoffLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.Categories.Limits.SizeCutoff
public import Preliminaries.SetTheory.Cardinal.ClosurePoint
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.EssentiallySmall

/-!
# A cutoff category of schemes with countable limits and colimits

Stacks 000J: for a set `S₀` of schemes there is a cutoff `Sch_α ⊆ Sch` which contains `S₀`, contains
a copy of every scheme of size at most `Bound(size S)` for `S ∈ Sch_α`, and in which a countable
diagram has a limit (a colimit) if and only if it has one in `Sch`, the comparison morphism being an
isomorphism.

Here `Sch_α` is the full subcategory `AlgebraicGeometry.SchemeBelow κ` of schemes of size below a
cardinal `κ` satisfying the conditions of Stacks 000J, `AlgebraicGeometry.IsBigSchemeCutoff κ`.
Such a cardinal is obtained as in the proof of 000J: an uncountable strong limit cardinal of
uncountable cofinality closed under the operations bounding the sizes of the countable limits and
colimits that exist in `Sch` of diagrams in a smaller cutoff, and under the sizes of witnesses that
a cone or cocone in a smaller cutoff is not a limit or colimit in `Sch`
(`CategoryTheory.Limits.sizeCutoffBound`, which uses that the countable categories and the
diagrams in a cutoff form a set up to isomorphism). The second closure gives the direction "a
limit in `Sch_α` is a limit in `Sch`", which Stacks comment #608 notes the proof in the Stacks
project does not address. A set of representatives of the schemes below such a cutoff is then a
category of Stacks 000J in the sense of `AlgebraicGeometry.IsBigSchemeCategory`.

## Main results

* `AlgebraicGeometry.isBigSchemeCutoff_of_forall_lt`: a cardinal closed under
  `CategoryTheory.Limits.sizeCutoffBound` satisfies the conditions of Stacks 000J.
* `AlgebraicGeometry.exists_isBigSchemeCutoff_gt`,
  `AlgebraicGeometry.exists_isBigSchemeCutoff_gt_of_lt_cof`,
  `AlgebraicGeometry.exists_isBigSchemeCutoff_gt_cof_eq`,
  `AlgebraicGeometry.exists_isBigSchemeCutoff_gt_cof_eq_aleph_one`: such cardinals exist above
  every cardinal, with cofinality above any given cardinal, of any prescribed uncountable regular
  cofinality, and in particular of cofinality `ℵ₁`.
* `AlgebraicGeometry.exists_schemeBelow_countable_limits_colimits`: Stacks 000J.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Order
open scoped Ordinal

universe w v u

namespace AlgebraicGeometry

/-- The schemes of size below `μ` form an essentially small property, for every cardinal `μ`. -/
instance essentiallySmall_sizeLT_size (μ : Cardinal.{u}) :
    ObjectProperty.EssentiallySmall.{u} (sizeLT Scheme.size μ) :=
  have _ : ObjectProperty.EssentiallySmall.{u}
      (schemeSizeBelow (Order.succ (max μ Cardinal.aleph0.{u}))) :=
    essentiallySmall_schemeSizeBelow _ ((le_max_right _ _).trans (Order.le_succ _))
  ObjectProperty.EssentiallySmall.of_le
    (Q := schemeSizeBelow (Order.succ (max μ Cardinal.aleph0.{u}))) fun _ hX =>
      lt_of_lt_of_le hX ((le_max_left _ _).trans (Order.le_succ _))

/-- A strong limit cardinal of uncountable cofinality closed under the bound of
`CategoryTheory.Limits.sizeCutoffBound` for the size of schemes satisfies the conditions of
Stacks 000J (`AlgebraicGeometry.IsBigSchemeCutoff`). -/
theorem isBigSchemeCutoff_of_forall_lt {κ : Cardinal.{u}} (hsl : IsStrongPrelimit κ)
    (hcof : ℵ₀ < κ.ord.cof) (hν : ∀ μ < κ, sizeCutoffBound Scheme.size μ < κ) :
    IsBigSchemeCutoff κ := by
  have hsucc : ∀ μ < κ, succ μ < κ := fun μ hμ => (succ_le_of_lt (cantor μ)).trans_lt (hsl hμ)
  have H : ∀ (J : Type) [SmallCategory J] [CountableCategory J] (F : J ⥤ SchemeBelow κ), _ :=
    fun J _ _ F => sizeCutoff_of_forall_lt (fun e => Scheme.size_congr e) hsucc hcof hν J
      (F ⋙ schemeBelowInclusion κ) fun j => (F.obj j).2
  refine ⟨hsl, hcof, fun J _ _ F => ?_, fun J _ _ F _ _ => ?_, fun J _ _ F => ?_,
    fun J _ _ F _ _ => ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := H J F
    exact ((schemeSizeBelow κ).hasLimit_iff_and_isIso_limit_post F h1 h2).1
  · obtain ⟨h1, h2, -, -⟩ := H J F
    exact ((schemeSizeBelow κ).hasLimit_iff_and_isIso_limit_post F h1 h2).2
  · obtain ⟨-, -, h3, h4⟩ := H J F
    exact ((schemeSizeBelow κ).hasColimit_iff_and_isIso_colimit_post F h3 h4).1
  · obtain ⟨-, -, h3, h4⟩ := H J F
    exact ((schemeSizeBelow κ).hasColimit_iff_and_isIso_colimit_post F h3 h4).2

/-- Above every cardinal there is a cardinal satisfying the conditions of Stacks 000J
(`AlgebraicGeometry.IsBigSchemeCutoff`), of any prescribed uncountable regular cofinality `c`,
together with a strictly increasing family of cardinals below it, indexed by the ordinals below
`c`, whose values are cofinal in it. -/
theorem exists_isBigSchemeCutoff_gt_cof_eq (μ₀ : Cardinal.{u}) {c : Cardinal.{u}}
    (hc : c.IsRegular) (hc₀ : ℵ₀ < c) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ ∧ κ.ord.cof = c ∧
      ∃ f : Set.Iio c.ord → Cardinal.{u}, StrictMono f ∧ (∀ a, f a < κ) ∧
        ∀ μ < κ, ∃ a, μ < f a := by
  obtain ⟨κ, hμκ, hsl, hcof, hclosed, f, hf, hfκ, hfcof⟩ :=
    exists_isStrongPrelimit_gt_forall_lt_cof_eq (sizeCutoffBound Scheme.size) μ₀ hc
  exact ⟨κ, hμκ, isBigSchemeCutoff_of_forall_lt hsl (hcof ▸ hc₀) hclosed, hcof, f, hf, hfκ,
    hfcof⟩

/-- Above every cardinal there is a cardinal satisfying the conditions of Stacks 000J
(`AlgebraicGeometry.IsBigSchemeCutoff`), of cofinality `ℵ₁`, together with a strictly increasing
family of cardinals below it indexed by `ω₁` whose values are cofinal in it. -/
theorem exists_isBigSchemeCutoff_gt_cof_eq_aleph_one (μ₀ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ ∧ κ.ord.cof = ℵ₁ ∧
      ∃ f : Set.Iio (ω₁ : Ordinal.{u}) → Cardinal.{u}, StrictMono f ∧ (∀ a, f a < κ) ∧
        ∀ μ < κ, ∃ a, μ < f a := by
  have := exists_isBigSchemeCutoff_gt_cof_eq μ₀ isRegular_aleph_one aleph0_lt_aleph_one
  rwa [Cardinal.ord_aleph] at this

/-- Above every cardinal there is a cardinal satisfying the conditions of Stacks 000J
(`AlgebraicGeometry.IsBigSchemeCutoff`) whose cofinality exceeds a prescribed cardinal. -/
theorem exists_isBigSchemeCutoff_gt_of_lt_cof (μ₀ lam : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ ∧ lam < κ.ord.cof := by
  obtain ⟨κ, hμκ, hκ, hcof, -⟩ := exists_isBigSchemeCutoff_gt_cof_eq μ₀
    (isRegular_succ (le_max_right lam ℵ₀)) ((le_max_right lam ℵ₀).trans_lt (lt_succ _))
  exact ⟨κ, hμκ, hκ, hcof ▸ (le_max_left lam ℵ₀).trans_lt (lt_succ _)⟩

/-- Above every cardinal there is a cardinal satisfying the conditions of Stacks 000J
(`AlgebraicGeometry.IsBigSchemeCutoff`). -/
theorem exists_isBigSchemeCutoff_gt (μ₀ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ :=
  let ⟨κ, hμκ, hκ, _⟩ := exists_isBigSchemeCutoff_gt_cof_eq_aleph_one μ₀
  ⟨κ, hμκ, hκ⟩

/-- **Stacks 000J.** Let `S₀` be a set of schemes. There is a cardinal `κ` satisfying the
conditions of Stacks 000J (`AlgebraicGeometry.IsBigSchemeCutoff`) such that every scheme of `S₀`
has size below `κ`, so that the full subcategory `Sch_κ = SchemeBelow κ` of schemes of size below
`κ` has the following properties.
1. `S₀ ⊆ Ob(Sch_κ)`.
2. For any `S ∈ Ob(Sch_κ)` and any scheme `T` with `size(T) ≤ Bound(size(S))` there is
   `S' ∈ Ob(Sch_κ)` with `T ≅ S'` (`AlgebraicGeometry.IsBigSchemeCutoff.exists_iso_of_size_le`).
3. For any countable category `I` and any functor `F : I ⥤ Sch_κ`, the limit of `F` exists in
   `Sch_κ` if and only if the limit of `F` exists in `Sch`, and in this case the natural morphism
   between them is an isomorphism.
4. The same holds for colimits. -/
@[stacks 000J]
theorem exists_schemeBelow_countable_limits_colimits (S₀ : Set Scheme.{u}) [Small.{u} S₀] :
    ∃ κ : Cardinal.{u}, IsBigSchemeCutoff κ ∧ ∀ S ∈ S₀, schemeSizeBelow κ S := by
  obtain ⟨κ, hμκ, hκ⟩ := exists_isBigSchemeCutoff_gt (⨆ S : S₀, (S : Scheme.{u}).size)
  exact ⟨κ, hκ, fun S hS => (le_ciSup (f := fun S : S₀ => (S : Scheme.{u}).size)
    Cardinal.bddAbove_of_small ⟨S, hS⟩).trans_lt hμκ⟩

end AlgebraicGeometry
