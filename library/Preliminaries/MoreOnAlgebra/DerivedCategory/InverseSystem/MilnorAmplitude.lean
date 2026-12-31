/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/MilnorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorTriangleShortExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
import Mathlib.Algebra.Category.Grp.AB

/-!
# Upper bounds of derived limits under the Mittag-Leffler condition

Let `K` be a derived limit of an inverse system `(Kₙ)` in the derived category of abelian groups,
with all `Kₙ` in degrees `≤ d`. In general `K` is in degrees `≤ d + 1`. If the systems of cohomology
groups are Mittag-Leffler, `K` is in degrees `≤ d`.

## Main results

* `DCAG.DerivedLimit.isMittagLeffler_of_eventually_surjective`: a system whose transition maps are
  surjective from some index on is Mittag-Leffler.
* `DCAG.DerivedLimit.isLE_of_isDerivedLimit_of_isMittagLeffler`: the statement above.

## References

* [Stacks Project, Tag 07KW](https://stacks.math.columbia.edu/tag/07KW)
* [Stacks Project, Tag 07KY](https://stacks.math.columbia.edu/tag/07KY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w m

namespace DCAG.DerivedLimit

attribute [local instance] HasDerivedCategory.standard

/-- The transition maps of an inverse system compose. -/
private theorem map_homOfLE_op_eq_comp (X : ℕᵒᵖ ⥤ Type w) {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (h : a ≤ c) : X.map (homOfLE h).op = X.map (homOfLE h₂).op ≫ X.map (homOfLE h₁).op := by
  rw [← X.map_comp]
  exact congrArg X.map (Subsingleton.elim _ _)

/-- If the successive transition maps are surjective from the index `n₀` on, then all transition
maps from there on are. -/
private theorem surjective_map_of_eventually_surjective {X : ℕᵒᵖ ⥤ Type w} (n₀ : ℕ)
    (hs : ∀ n : ℕ, n₀ ≤ n → Function.Surjective (X.map (homOfLE (Nat.le_succ n)).op))
    (a b : ℕ) (ha : n₀ ≤ a) (hab : a ≤ b) :
    Function.Surjective (X.map (homOfLE hab).op) := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h : (homOfLE (le_refl a)).op = 𝟙 (Opposite.op a) := Subsingleton.elim _ _
      rw [h, X.map_id]
      exact Function.surjective_id
  | succ b hab ih =>
      rw [map_homOfLE_op_eq_comp X hab (Nat.le_succ b)]
      exact ih.comp (hs b (ha.trans hab))

/-- An inverse system of sets whose successive transition maps are surjective from some index on is
Mittag-Leffler. -/
theorem isMittagLeffler_of_eventually_surjective {X : ℕᵒᵖ ⥤ Type w} (n₀ : ℕ)
    (hs : ∀ n : ℕ, n₀ ≤ n → Function.Surjective (X.map (homOfLE (Nat.le_succ n)).op)) :
    X.IsMittagLeffler := by
  intro j
  refine ⟨Opposite.op (max j.unop n₀), (homOfLE (le_max_left j.unop n₀)).op, ?_⟩
  intro k g
  have hjk : j.unop ≤ k.unop := leOfHom g.unop
  have hg : g = (homOfLE hjk).op := Subsingleton.elim _ _
  rcases le_total k.unop (max j.unop n₀) with hle | hle
  · rw [hg, map_homOfLE_op_eq_comp X hjk hle]
    rintro y ⟨x, rfl⟩
    exact ⟨X.map (homOfLE hle).op x, by simp⟩
  · rw [hg, map_homOfLE_op_eq_comp X (le_max_left j.unop n₀) hle hjk]
    rintro y ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := surjective_map_of_eventually_surjective n₀ hs
      (max j.unop n₀) k.unop (le_max_right j.unop n₀) hle x
    exact ⟨z, by simp [hz]⟩

/-- Let `K` be a derived limit of an inverse system `(Kₙ)` in the derived category of abelian
groups. If all `Kₙ` are in degrees `≤ d` and the systems `H^i(Kₙ)` are Mittag-Leffler, then `K` is
in degrees `≤ d`. -/
theorem isLE_of_isDerivedLimit_of_isMittagLeffler
    (E : ℕᵒᵖ ⥤ DerivedCategory AddCommGrpCat.{m}) [HasProduct fun n : ℕ ↦ E.obj ⟨n⟩]
    (L : DerivedCategory AddCommGrpCat.{m}) (hL : IsDerivedLimit E L) (d : ℤ)
    (hE : ∀ n : ℕ, (E.obj ⟨n⟩).IsLE d)
    (hML : ∀ i : ℤ, ((E ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{m} i) ⋙
      forget AddCommGrpCat.{m}).IsMittagLeffler) :
    L.IsLE d := by
  obtain ⟨a, b, hT⟩ := hL
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have hmil := DerivedCategory.exists_milnor_shortExact_of_distTriang E L a b hT i
  dsimp only at hmil
  obtain ⟨e, inc, prj, w, -, -, -, hSE⟩ := hmil
  have hcok := (Preadditive.epi_iff_isZero_cokernel _).1
    (Rlim.epi_delta_of_isMittagLeffler.{m} _ (hML (i - 1)))
  rw [Rlim.delta_eq_lift] at hcok
  have hlim : IsZero (limit (E ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{m} i)) := by
    rw [IsZero.iff_id_eq_zero]
    refine limit.hom_ext fun n ↦ ?_
    have := hE n.unop
    exact (DerivedCategory.isZero_of_isLE (E.obj ⟨n.unop⟩) d i hi).eq_of_tgt _ _
  have : Epi inc := hSE.exact.epi_f (hlim.eq_of_tgt prj 0)
  rw [IsZero.iff_id_eq_zero, ← cancel_epi inc, comp_zero, Category.comp_id]
  exact hcok.eq_of_src _ _

end DCAG.DerivedLimit
