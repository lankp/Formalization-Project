/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/CutoffLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.Categories.Limits.SizeCutoff
public import Preliminaries.SetTheory.Cardinal.ClosurePoint
public import Preliminaries.SetTheory.EssentiallySmall
public import Preliminaries.SetTheory.OpenCover

/-!
# Categories of schemes of bounded size with countable limits and colimits

For a set of schemes there is a cardinal `κ` such that the category `SchemeBelow κ` of schemes of
size below `κ` contains the set and has the countable limits and colimits that exist for schemes.

## Main results

* `AlgebraicGeometry.isBigSchemeCutoff_of_forall_lt`: a criterion for `IsBigSchemeCutoff κ`.
* `AlgebraicGeometry.exists_isBigSchemeCutoff_gt`: such cardinals exist above every cardinal; the
  statements after it prescribe the cofinality.
* `AlgebraicGeometry.exists_schemeBelow_countable_limits_colimits`: the category of schemes for a
  given set of schemes.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Order
open scoped Ordinal

universe w v u

namespace AlgebraicGeometry

/-- The schemes of size below a cardinal form an essentially small class. -/
instance essentiallySmall_sizeLT_size (μ : Cardinal.{u}) :
    ObjectProperty.EssentiallySmall.{u} (sizeLT Scheme.size μ) :=
  have _ : ObjectProperty.EssentiallySmall.{u}
      (schemeSizeBelow (Order.succ (max μ Cardinal.aleph0.{u}))) :=
    essentiallySmall_schemeSizeBelow _ ((le_max_right _ _).trans (Order.le_succ _))
  ObjectProperty.EssentiallySmall.of_le
    (Q := schemeSizeBelow (Order.succ (max μ Cardinal.aleph0.{u}))) fun _ hX ↦
      lt_of_lt_of_le hX ((le_max_left _ _).trans (Order.le_succ _))

/-- A strong limit cardinal of uncountable cofinality that is closed under `sizeCutoffBound` for
the size of schemes satisfies `IsBigSchemeCutoff`. -/
theorem isBigSchemeCutoff_of_forall_lt {κ : Cardinal.{u}} (hsl : IsStrongPrelimit κ)
    (hcof : ℵ₀ < κ.ord.cof) (hν : ∀ μ < κ, sizeCutoffBound Scheme.size μ < κ) :
    IsBigSchemeCutoff κ := by
  have hsucc : ∀ μ < κ, succ μ < κ := fun μ hμ ↦ (succ_le_of_lt (cantor μ)).trans_lt (hsl hμ)
  have H : ∀ (J : Type) [SmallCategory J] [CountableCategory J] (F : J ⥤ SchemeBelow κ), _ :=
    fun J _ _ F ↦ sizeCutoff_of_forall_lt (fun e ↦ Scheme.size_congr e) hsucc hcof hν J
      (F ⋙ schemeBelowInclusion κ) fun j ↦ (F.obj j).2
  refine ⟨hsl, hcof, fun J _ _ F ↦ ?_, fun J _ _ F _ _ ↦ ?_, fun J _ _ F ↦ ?_,
    fun J _ _ F _ _ ↦ ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := H J F
    exact ((schemeSizeBelow κ).hasLimit_iff_and_isIso_limit_post F h1 h2).1
  · obtain ⟨h1, h2, -, -⟩ := H J F
    exact ((schemeSizeBelow κ).hasLimit_iff_and_isIso_limit_post F h1 h2).2
  · obtain ⟨-, -, h3, h4⟩ := H J F
    exact ((schemeSizeBelow κ).hasColimit_iff_and_isIso_colimit_post F h3 h4).1
  · obtain ⟨-, -, h3, h4⟩ := H J F
    exact ((schemeSizeBelow κ).hasColimit_iff_and_isIso_colimit_post F h3 h4).2

/-- Let `c` be an uncountable regular cardinal. Above every cardinal there is a cardinal `κ` with
`IsBigSchemeCutoff κ` and cofinality `c`, which is the supremum of a strictly increasing family of
smaller cardinals indexed by the ordinals below `c`. -/
theorem exists_isBigSchemeCutoff_gt_cof_eq (μ₀ : Cardinal.{u}) {c : Cardinal.{u}}
    (hc : c.IsRegular) (hc₀ : ℵ₀ < c) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ ∧ κ.ord.cof = c ∧
      ∃ f : Set.Iio c.ord → Cardinal.{u}, StrictMono f ∧ (∀ a, f a < κ) ∧
        ∀ μ < κ, ∃ a, μ < f a := by
  obtain ⟨κ, hμκ, hsl, hcof, hclosed, f, hf, hfκ, hfcof⟩ :=
    exists_isStrongPrelimit_gt_forall_lt_cof_eq (sizeCutoffBound Scheme.size) μ₀ hc
  exact ⟨κ, hμκ, isBigSchemeCutoff_of_forall_lt hsl (hcof ▸ hc₀) hclosed, hcof, f, hf, hfκ,
    hfcof⟩

/-- Above every cardinal there is a cardinal `κ` with `IsBigSchemeCutoff κ` and cofinality `ℵ₁`,
which is the supremum of a strictly increasing family of smaller cardinals indexed by `ω₁`. -/
theorem exists_isBigSchemeCutoff_gt_cof_eq_aleph_one (μ₀ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ ∧ κ.ord.cof = ℵ₁ ∧
      ∃ f : Set.Iio (ω₁ : Ordinal.{u}) → Cardinal.{u}, StrictMono f ∧ (∀ a, f a < κ) ∧
        ∀ μ < κ, ∃ a, μ < f a := by
  have := exists_isBigSchemeCutoff_gt_cof_eq μ₀ isRegular_aleph_one aleph0_lt_aleph_one
  rwa [Cardinal.ord_aleph] at this

/-- Above every cardinal there is a cardinal `κ` with `IsBigSchemeCutoff κ` whose cofinality
exceeds a given cardinal. -/
theorem exists_isBigSchemeCutoff_gt_of_lt_cof (μ₀ lam : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ ∧ lam < κ.ord.cof := by
  obtain ⟨κ, hμκ, hκ, hcof, -⟩ := exists_isBigSchemeCutoff_gt_cof_eq μ₀
    (isRegular_succ (le_max_right lam ℵ₀)) ((le_max_right lam ℵ₀).trans_lt (lt_succ _))
  exact ⟨κ, hμκ, hκ, hcof ▸ (le_max_left lam ℵ₀).trans_lt (lt_succ _)⟩

/-- Above every cardinal there is a cardinal `κ` with `IsBigSchemeCutoff κ`. -/
theorem exists_isBigSchemeCutoff_gt (μ₀ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsBigSchemeCutoff κ :=
  let ⟨κ, hμκ, hκ, _⟩ := exists_isBigSchemeCutoff_gt_cof_eq_aleph_one μ₀
  ⟨κ, hμκ, hκ⟩

/-- Let `S₀` be a set of schemes. There is a cardinal `κ` with `IsBigSchemeCutoff κ` such that
every scheme of `S₀` has size below `κ`. The category `SchemeBelow κ` then has the following
properties.
1. It contains `S₀`.
2. If `S` belongs to it, then every scheme of size at most `Bound(size S)` is isomorphic to one of
its objects (`IsBigSchemeCutoff.exists_iso_of_size_le`).
3. A countable diagram in it has a limit if and only if it has one in the category of schemes, and
the two limits are isomorphic by the natural morphism.
4. The same holds for colimits. -/
@[stacks 000J]
theorem exists_schemeBelow_countable_limits_colimits (S₀ : Set Scheme.{u}) [Small.{u} S₀] :
    ∃ κ : Cardinal.{u}, IsBigSchemeCutoff κ ∧ ∀ S ∈ S₀, schemeSizeBelow κ S := by
  obtain ⟨κ, hμκ, hκ⟩ := exists_isBigSchemeCutoff_gt (⨆ S : S₀, (S : Scheme.{u}).size)
  exact ⟨κ, hκ, fun S hS ↦ (le_ciSup (f := fun S : S₀ ↦ (S : Scheme.{u}).size)
    Cardinal.bddAbove_of_small ⟨S, hS⟩).trans_lt hμκ⟩

end AlgebraicGeometry
