/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfect
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Order.CompletePartialOrder
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic

/-!
# Induction on quasi-compact opens relative to a family of opens

The induction principle [Stacks, Tag 08DR] for a quasi-separated scheme `X` needs affine opens only
from a family of opens that contains every open below one of its members and an affine neighbourhood
of each point.  For a morphism `X₀ ⟶ S₀`, in particular for that of a relative descent situation
(`AlgebraicGeometry.RelativeDescentSituation`), the opens of `X₀` lying over an affine open of `S₀`
are such a family.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.IsAffineOpenOverAffine`: the open `V₀` of `X₀` lies
  over an affine open of `S₀`.

## Main results

* `DCAG.AlgebraicGeometry.CompactOpenInduction.of_isCompact_of_basis`: the induction principle
  relative to a family of opens.
* `AlgebraicGeometry.RelativeDescentSituation.exists_isAffineOpen_isAffineOpenOverAffine`: every
  point of `X₀` has an affine open neighbourhood lying over an affine open of `S₀`.

## References

* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v u

namespace DCAG.AlgebraicGeometry.CompactOpenInduction

/-! ### The induction principle relative to a family of opens -/

variable {X : Scheme.{u}} {P Q : X.Opens → Prop}
  (hbot : Q ⊥)
  (hmono : ∀ V W : X.Opens, V ≤ W → Q W → Q V)
  (hcover : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ Q V ∧ x ∈ V)
  (h₁ : ∀ V : X.Opens, IsAffineOpen V → Q V → P V)
  (h₂ : ∀ U V : X.Opens, IsCompact (U : Set X) → IsAffineOpen V → Q V →
    P U → P V → P (U ⊓ V) → P (U ⊔ V))

include hmono hcover in
/-- If the family `Q` of opens is downward closed and has an affine neighbourhood of each point, its
affine members form a basis of the topology. -/
theorem exists_isAffineOpen_mem_le_of_basis (U : X.Opens) (x : X) (hx : x ∈ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ Q V ∧ x ∈ V ∧ V ≤ U := by
  obtain ⟨W, hWaff, hWQ, hxW⟩ := hcover x
  obtain ⟨f, hf, hxf⟩ := hWaff.exists_basicOpen_le (V := U) ⟨x, hx⟩ hxW
  exact ⟨X.basicOpen f, hWaff.basicOpen f, hmono _ _ (X.basicOpen_le f) hWQ, hxf, hf⟩

/-- A finite union of quasi-compact opens is quasi-compact. -/
private theorem isCompact_iSup_finset {ι : Type*} (V : ι → X.Opens)
    (hV : ∀ i, IsCompact (V i : Set X)) (s : Finset ι) :
    IsCompact ((⨆ i ∈ s, V i : X.Opens) : Set X) := by
  simp only [Opens.coe_iSup]
  exact s.finite_toSet.isCompact_biUnion fun i _ ↦ hV i

/-- A quasi-compact open `S` is a finite union of members of any family of opens `F x ≤ S` with
`x ∈ F x`. -/
private theorem exists_finset_iSup_eq_of_isCompact {S : X.Opens} (hS : IsCompact (S : Set X))
    (F : S → X.Opens) (hmem : ∀ x, (x : X) ∈ F x) (hle : ∀ x, F x ≤ S) :
    ∃ s : Finset S, S = ⨆ i ∈ s, F i := by
  classical
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun x : S ↦ (F x : Set X))
    (fun x ↦ (F x).isOpen) (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  refine ⟨s, le_antisymm (fun x hx ↦ ?_) (iSup_le fun i ↦ iSup_le fun _ ↦ hle i)⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Opens.mem_iSup.2 ⟨i, Opens.mem_iSup.2 ⟨hi, hxi⟩⟩

/-- Induction on the number of members of a finite union of opens, where the step may use the
property for all families `V d'`. -/
private theorem of_finset_iSup_of_step {δ ι : Type*} [DecidableEq ι] (V : δ → ι → X.Opens)
    (h0 : P ⊥)
    (hstep : ∀ (d : δ) (s : Finset ι) (a : ι), a ∈ s → (∀ d', P (⨆ i ∈ s.erase a, V d' i)) →
      P ((⨆ i ∈ s.erase a, V d i) ⊔ V d a)) :
    ∀ (n : ℕ) (s : Finset ι) (d : δ), s.card ≤ n → P (⨆ i ∈ s, V d i) := by
  intro n
  induction n with
  | zero =>
    intro s d hs
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    simpa using h0
  | succ n ih =>
    intro s d hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simpa using h0
    · have hcard : (s.erase a).card ≤ n := by
        rw [Finset.card_erase_of_mem ha]
        lia
      have key : (⨆ i ∈ s, V d i) = (⨆ i ∈ s.erase a, V d i) ⊔ V d a := by
        conv_lhs => rw [← Finset.insert_erase ha]
        rw [Finset.iSup_insert, sup_comm]
      rw [key]
      exact hstep d s a ha fun d' ↦ ih _ d' hcard

include hbot hmono h₁ h₂ in
/-- Suppose that `Q` holds for the empty open and for every open below one with `Q`, that `P` holds
for the affine opens in `Q`, and that it holds for `U ∪ V`, with `U` quasi-compact and `V` affine in
`Q`, if it holds for `U`, `V` and `U ∩ V` (compare [Stacks, Tag 08DR]).  Then `P` holds for each
finite union of basic opens of an affine open in `Q`. -/
theorem of_iSup_basicOpen_of_basis {W : X.Opens} (hW : IsAffineOpen W) (hWQ : Q W) {ι : Type*} :
    ∀ (n : ℕ) (s : Finset ι) (g : ι → Γ(X, W)), s.card ≤ n →
      P (⨆ i ∈ s, X.basicOpen (g i)) := by
  classical
  intro n s g hs
  refine of_finset_iSup_of_step (fun (g : ι → Γ(X, W)) i ↦ X.basicOpen (g i))
    (h₁ ⊥ (isAffineOpen_bot X) hbot) ?_ n s g hs
  intro g s a _ ih
  refine h₂ _ _ (isCompact_iSup_finset _ (fun i ↦ (hW.basicOpen (g i)).isCompact) _)
    (hW.basicOpen _) (hmono _ _ (X.basicOpen_le _) hWQ) (ih g)
    (h₁ _ (hW.basicOpen _) (hmono _ _ (X.basicOpen_le _) hWQ)) ?_
  have e : (⨆ i ∈ s.erase a, X.basicOpen (g i)) ⊓ X.basicOpen (g a)
      = ⨆ i ∈ s.erase a, X.basicOpen (g i * g a) := by
    simp only [iSup_inf_eq, ← Scheme.basicOpen_mul]
  rw [e]
  exact ih _

include hbot hmono h₁ h₂ in
/-- Under the assumptions of `of_iSup_basicOpen_of_basis`, the property `P` holds for each
quasi-compact open contained in an affine open in `Q`. -/
theorem of_le_isAffineOpen_of_basis {W : X.Opens} (hW : IsAffineOpen W) (hWQ : Q W)
    (S : X.Opens) (hS : IsCompact (S : Set X)) (hSW : S ≤ W) : P S := by
  choose F hF₁ hF₂ using fun x : S ↦ hW.exists_basicOpen_le (V := S) x (hSW x.2)
  obtain ⟨s, hs⟩ := exists_finset_iSup_eq_of_isCompact hS (fun x ↦ X.basicOpen (F x)) hF₂ hF₁
  rw [hs]
  exact of_iSup_basicOpen_of_basis hbot hmono h₁ h₂ hW hWQ s.card s F le_rfl

include hbot hmono h₁ h₂ in
/-- Under the assumptions of `of_iSup_basicOpen_of_basis`, on a quasi-separated scheme the property
`P` holds for each finite union of affine opens in `Q`. -/
theorem of_finset_iSup_of_basis [QuasiSeparatedSpace X] {ι : Type*} (V : ι → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hVQ : ∀ i, Q (V i)) :
    ∀ (n : ℕ) (s : Finset ι), s.card ≤ n → P (⨆ i ∈ s, V i) := by
  classical
  intro n s hs
  refine of_finset_iSup_of_step (fun _ : Unit ↦ V) (h₁ ⊥ (isAffineOpen_bot X) hbot) ?_ n s () hs
  intro _ s a _ ih
  have hUc := isCompact_iSup_finset V (fun i ↦ (hVaff i).isCompact) (s.erase a)
  have hinf : IsCompact (((⨆ i ∈ s.erase a, V i : X.Opens) ⊓ V a : X.Opens) : Set X) := by
    rw [Opens.coe_inf]
    exact QuasiSeparatedSpace.inter_isCompact
      ((⨆ i ∈ s.erase a, V i : X.Opens) : Set X) ((V a : X.Opens) : Set X)
      (⨆ i ∈ s.erase a, V i : X.Opens).isOpen hUc (V a).isOpen (hVaff a).isCompact
  exact h₂ _ _ hUc (hVaff a) (hVQ a) (ih ()) (h₁ _ (hVaff a) (hVQ a))
    (of_le_isAffineOpen_of_basis hbot hmono h₁ h₂ (hVaff a) (hVQ a) _ hinf inf_le_right)

include hbot hmono hcover h₁ h₂ in
/-- **[Stacks, Tag 08DR] relative to a family of opens.**  Let `X` be a quasi-separated scheme and
`Q` a downward-closed family of its opens, containing `⊥`, such that every point has an affine open
neighbourhood in `Q`. If `P` holds for the affine opens in `Q`, and `P (U ⊔ V)` holds whenever `U`
is a quasi-compact open, `V` an affine open in `Q` and `P U`, `P V`, `P (U ⊓ V)` hold, then `P`
holds for every quasi-compact open of `X`. -/
theorem of_isCompact_of_basis [QuasiSeparatedSpace X] (S : X.Opens)
    (hS : IsCompact (S : Set X)) : P S := by
  choose F hFaff hFQ hFmem hFle using
    fun x : S ↦ exists_isAffineOpen_mem_le_of_basis hmono hcover S x x.2
  obtain ⟨s, hs⟩ := exists_finset_iSup_eq_of_isCompact hS F hFmem hFle
  rw [hs]
  exact of_finset_iSup_of_basis hbot hmono h₁ h₂ F hFaff hFQ s.card s le_rfl

end DCAG.AlgebraicGeometry.CompactOpenInduction

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)

/-! ### Opens lying over an affine open of the base -/

/-- The open `V₀` of `X₀` lies over an affine open of `S₀`: it is contained in the preimage of
one. -/
def IsAffineOpenOverAffine (V₀ : D.X₀.left.Opens) : Prop :=
  ∃ W₀ : (D.descent.system.obj (op D.descent.base)).Opens,
    IsAffineOpen W₀ ∧ V₀ ≤ D.X₀.hom ⁻¹ᵁ W₀

/-- The empty open lies over an affine open of `S₀`. -/
theorem isAffineOpenOverAffine_bot : D.IsAffineOpenOverAffine ⊥ :=
  ⟨⊥, isAffineOpen_bot _, bot_le⟩

/-- An open contained in one that lies over an affine open of `S₀` lies over an affine open too. -/
theorem isAffineOpenOverAffine_mono {V₀ U₀ : D.X₀.left.Opens} (h : V₀ ≤ U₀)
    (hU₀ : D.IsAffineOpenOverAffine U₀) : D.IsAffineOpenOverAffine V₀ :=
  let ⟨W₀, hW₀, hle⟩ := hU₀
  ⟨W₀, hW₀, h.trans hle⟩

/-- **Every point of `X₀` has an affine open neighbourhood lying over an affine open of `S₀`.** -/
theorem exists_isAffineOpen_isAffineOpenOverAffine (x : D.X₀.left) :
    ∃ V₀ : D.X₀.left.Opens, IsAffineOpen V₀ ∧ D.IsAffineOpenOverAffine V₀ ∧ x ∈ V₀ := by
  have base := (Scheme.isBasis_affineOpens
      (D.descent.system.obj (op D.descent.base))).exists_subset_of_mem_open
    (Set.mem_univ (D.X₀.hom.base x)) isOpen_univ
  obtain ⟨-, ⟨W₀, hW₀, rfl⟩, hxW₀, -⟩ := base
  obtain ⟨-, ⟨V₀, hV₀, rfl⟩, hxV₀, hV₀W₀⟩ :=
    (Scheme.isBasis_affineOpens D.X₀.left).exists_subset_of_mem_open
      (show x ∈ (D.X₀.hom ⁻¹ᵁ W₀ : D.X₀.left.Opens) from hxW₀) (D.X₀.hom ⁻¹ᵁ W₀).2
  exact ⟨V₀, hV₀, ⟨W₀, hW₀, hV₀W₀⟩, hxV₀⟩

end AlgebraicGeometry.RelativeDescentSituation

end
