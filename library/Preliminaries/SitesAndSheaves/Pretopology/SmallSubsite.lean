/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Pretopology/SmallSubsite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coverings with a bounded index set

A site in the sense of the Stacks Project is a category `C` with a class `IsCov` of families of
morphisms with fixed target that satisfies the axioms for isomorphisms, composition and base
change. For a suitable cardinal `κ` the coverings with at most `κ` members form a site too,
contain a given small set of coverings, and represent every covering up to combinatorial
equivalence. These coverings need not form a set.

## Main definitions

* `Covering C`: an object of `C` with a family of morphisms to it.
* `Covering.CombEquiv`: combinatorial equivalence.
* `IsoCond`, `CompositionCond`, `BaseChangeCond` and `IsSite`: the three axioms and their
  conjunction.
* `CovBounded IsCov κ`: the coverings with at most `κ` members.

## Main results

* `exists_covBounded_isSite`: the bounded coverings form a site that represents every covering.

## References

* [Stacks Project, Tag 000X](https://stacks.math.columbia.edu/tag/000X)
* [Stacks Project, Tag 00VH](https://stacks.math.columbia.edu/tag/00VH)
* [Stacks Project, Tag 00VU](https://stacks.math.columbia.edu/tag/00VU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v w

/-- An object of `C` with a family of morphisms to it. It is an abbreviation, so that the
projections and constructors of the pair apply. -/
abbrev Covering (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) :=
  (U : C) × PreZeroHypercover.{w} U

variable {C : Type u} [Category.{v} C]

namespace Covering

/-- Two coverings are combinatorially equivalent if their targets agree and the families are
combinatorially equivalent. -/
def CombEquiv (𝒰 𝒱 : Covering.{u, v, w} C) : Prop :=
  ∃ h : 𝒰.1 = 𝒱.1, PreZeroHypercover.CombinatoriallyEquivalent (h ▸ 𝒰.2) 𝒱.2

/-- Combinatorial equivalence of coverings is symmetric. -/
lemma CombEquiv.symm {𝒰 𝒱 : Covering.{u, v, w} C} (h : CombEquiv 𝒰 𝒱) : CombEquiv 𝒱 𝒰 := by
  obtain ⟨U, E⟩ := 𝒰
  obtain ⟨W, F⟩ := 𝒱
  obtain ⟨h, hE⟩ := h
  obtain rfl : U = W := h
  exact ⟨rfl, hE.symm⟩

end Covering

/-- The isomorphism axiom: for every isomorphism `f : V ⟶ U` the family `{f}` is a covering. -/
@[sga "3 IV 4.2.5"]
def IsoCond (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  ∀ {U V : C} (f : V ⟶ U) [IsIso f], IsCov ⟨U, PreZeroHypercover.singleton.{w} f⟩

/-- The composition axiom: if `{Uᵢ ⟶ U}` and `{Vᵢⱼ ⟶ Uᵢ}`, for every `i`, are coverings, then so is
`{Vᵢⱼ ⟶ U}`. -/
@[sga "3 IV 4.2.5", sga "4 VI 8.3.7"]
def CompositionCond (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  ∀ 𝒰 : Covering C, IsCov 𝒰 →
  ∀ 𝒱 : 𝒰.2.I₀ → Covering C, (∀ i, IsCov (𝒱 i)) →
  ∀ h : ∀ i, (𝒱 i).1 = 𝒰.2.X i,
    IsCov ⟨𝒰.1, 𝒰.2.bind fun i ↦ (𝒱 i).2.pushforward (eqToHom (h i))⟩

/-- The base change axiom: for a covering `{Uᵢ ⟶ U}` and a morphism `V ⟶ U` the fibre products `Uᵢ
×_U V` exist and `{Uᵢ ×_U V ⟶ V}` is a covering. -/
@[sga "3 IV 4.2.5", sga "4 II 1.3"]
def BaseChangeCond (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  ∀ 𝒰 : Covering C, IsCov 𝒰 →
  ∀ (V : C) (g : V ⟶ 𝒰.1),
    ∃ (P : 𝒰.2.I₀ → C) (π₁ : ∀ i, P i ⟶ 𝒰.2.X i) (π₂ : ∀ i, P i ⟶ V),
      (∀ i, IsPullback (π₁ i) (π₂ i) (𝒰.2.f i) g) ∧ IsCov ⟨V, ⟨𝒰.2.I₀, P, π₂⟩⟩

/-- A class of coverings is a site if it satisfies the axioms for isomorphisms, composition and base
change. A family may repeat a morphism, and only the fibre products of the base change axiom are
assumed to exist. -/
@[sga "4 II 1.3", sga "3 IV 4.2.5",
  stacks 00VH "Stacks' definition of a site: no fibre products beyond those of axiom (3).",
  stacks 03NH]
def IsSite (IsCov : Covering.{u, v, w} C → Prop) : Prop :=
  IsoCond IsCov ∧ CompositionCond IsCov ∧ BaseChangeCond IsCov

/-- The coverings in `IsCov` whose index set has cardinality at most `κ`. -/
def CovBounded (IsCov : Covering.{u, v, w} C → Prop) (κ : Cardinal.{w}) (𝒰 : Covering C) : Prop :=
  IsCov 𝒰 ∧ #𝒰.2.I₀ ≤ κ

/-- The index sets of a small set of coverings have bounded cardinality. -/
private lemma sup_cov0_card (Cov₀ : Set (Covering C)) [Small.{max u v} Cov₀] :
    ∃ κ₀ : Cardinal.{max u v}, ∀ 𝒰 ∈ Cov₀, #𝒰.2.I₀ ≤ κ₀ := by
  refine ⟨sum fun s : Shrink Cov₀ ↦ #((equivShrink Cov₀).symm s).val.2.I₀, fun 𝒰 h𝒰 ↦ ?_⟩
  have h := le_sum (fun s : Shrink Cov₀ ↦ #((equivShrink Cov₀).symm s).val.2.I₀)
    (equivShrink Cov₀ ⟨𝒰, h𝒰⟩)
  rwa [Equiv.symm_apply_apply] at h

/-- For an infinite cardinal `κ`, a disjoint union of at most `κ` sets of cardinality at most `κ`
has cardinality at most `κ`. -/
private lemma sigma_card_le_of_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {I : Type u} (hI : #I ≤ κ)
    {J : I → Type u} (hJ : ∀ i, #(J i) ≤ κ) : #(Σ i, J i) ≤ κ :=
  calc #(Σ i, J i) = sum fun i ↦ #(J i) := mk_sigma J
    _ ≤ #I * κ := (sum_le_sum _ _ hJ).trans (by simp [sum_const])
    _ ≤ κ * κ := mul_le_mul' hI le_rfl
    _ = κ := mul_eq_self hκ

/-- For infinite `κ` the coverings with at most `κ` members satisfy the isomorphism axiom. -/
private lemma covBounded_isoCond {IsCov : Covering C → Prop} (hIso : IsoCond IsCov)
    {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ) : IsoCond (CovBounded IsCov κ) :=
  fun f _ ↦ ⟨hIso f, mk_punit.trans_le (one_le_aleph0.trans hκ)⟩

/-- For infinite `κ` the coverings with at most `κ` members satisfy the composition axiom. -/
private lemma covBounded_compositionCond {IsCov : Covering C → Prop}
    (hComp : CompositionCond IsCov) {κ : Cardinal.{max u v}} (hκ : ℵ₀ ≤ κ) :
    CompositionCond (CovBounded IsCov κ) := by
  intro 𝒰 ⟨h𝒰_cov, h𝒰_card⟩ 𝒱 h𝒱 htargets
  choose h𝒱_cov h𝒱_card using h𝒱
  exact ⟨hComp 𝒰 h𝒰_cov 𝒱 h𝒱_cov htargets, sigma_card_le_of_le hκ h𝒰_card h𝒱_card⟩

/-- The coverings with at most `κ` members satisfy the base change axiom. -/
private lemma covBounded_baseChangeCond {IsCov : Covering C → Prop}
    (hBC : BaseChangeCond IsCov) {κ : Cardinal.{max u v}} :
    BaseChangeCond (CovBounded IsCov κ) := by
  intro 𝒰 ⟨h𝒰_cov, h𝒰_card⟩ V g
  obtain ⟨P, π₁, π₂, hpb, hcov⟩ := hBC 𝒰 h𝒰_cov V g
  exact ⟨P, π₁, π₂, hpb, hcov, h𝒰_card⟩

/-- If every covering is combinatorially equivalent to one with at most `κ_rep ≤ κ` members, then it
is combinatorially equivalent to one in `CovBounded IsCov κ`. -/
private lemma exists_bounded_combequiv_rep {IsCov : Covering C → Prop}
    {κ_rep κ : Cardinal.{max u v}} (hle : κ_rep ≤ κ)
    (hκ_rep : ∀ 𝒰 : Covering C, IsCov 𝒰 →
      ∃ 𝒰' : Covering C, IsCov 𝒰' ∧ #𝒰'.2.I₀ ≤ κ_rep ∧ Covering.CombEquiv 𝒰 𝒰')
    (𝒰 : Covering C) (h𝒰 : IsCov 𝒰) :
    ∃ 𝒰' : Covering C, CovBounded IsCov κ 𝒰' ∧ Covering.CombEquiv 𝒰 𝒰' := by
  obtain ⟨𝒰', hcov, hcard, hequiv⟩ := hκ_rep 𝒰 h𝒰
  exact ⟨𝒰', ⟨hcov, hcard.trans hle⟩, hequiv⟩

/-- The target of a covering with the set of its members. -/
private def arrowSet (𝒰 : Covering C) : Σ U : C, Set (Σ V : C, V ⟶ U) :=
  ⟨𝒰.1, Set.range fun i ↦ (⟨𝒰.2.X i, 𝒰.2.f i⟩ : Σ V : C, V ⟶ 𝒰.1)⟩

/-- If the pairs `(x, p)` and `(y, q)` of a source and a morphism to `U` are equal, then `x = y` and
`p` is `q` up to this equality. -/
private lemma sigma_hom_eq {U x y : C} {p : x ⟶ U} {q : y ⟶ U}
    (h : (⟨x, p⟩ : Σ V : C, V ⟶ U) = ⟨y, q⟩) : ∃ e : x = y, p = eqToHom e ≫ q := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
  exact ⟨rfl, by simpa using eq_of_heq h2⟩

/-- Two coverings with the same target and the same set of members are combinatorially equivalent.
-/
private lemma combEquiv_of_arrowSet_eq (𝒰 𝒱 : Covering C) (heq : arrowSet 𝒰 = arrowSet 𝒱) :
    Covering.CombEquiv 𝒰 𝒱 := by
  obtain ⟨U, E⟩ := 𝒰
  obtain ⟨W, F⟩ := 𝒱
  simp only [arrowSet] at heq
  obtain rfl : U = W := congr_arg Sigma.fst heq
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
  refine ⟨rfl, ?_, ?_⟩
  · choose a ha using fun i ↦ heq.subset ⟨i, rfl⟩
    choose hsrc hhom using fun i ↦ sigma_hom_eq (ha i).symm
    exact ⟨a, hsrc, hhom⟩
  · choose b hb using fun j ↦ heq.symm.subset ⟨j, rfl⟩
    choose hsrc hhom using fun j ↦ sigma_hom_eq (hb j).symm
    exact ⟨b, hsrc, hhom⟩

/-- There is a cardinal `κ_rep` such that every covering is combinatorially equivalent to one with
at most `κ_rep` members. -/
private lemma exists_rep_bound (IsCov : Covering C → Prop) :
    ∃ κ_rep : Cardinal.{max u v}, ∀ 𝒰 : Covering C, IsCov 𝒰 →
      ∃ 𝒰' : Covering C, IsCov 𝒰' ∧ #𝒰'.2.I₀ ≤ κ_rep ∧ Covering.CombEquiv 𝒰 𝒰' := by
  classical
  let repSize : (Σ U : C, Set (Σ V : C, V ⟶ U)) → Cardinal.{max u v} := fun c ↦
    if h : ∃ 𝒰 : Covering C, IsCov 𝒰 ∧ arrowSet 𝒰 = c then #(Classical.choose h).2.I₀ else 0
  refine ⟨sum repSize, fun 𝒰 h𝒰 ↦ ?_⟩
  have hclass : ∃ 𝒱 : Covering C, IsCov 𝒱 ∧ arrowSet 𝒱 = arrowSet 𝒰 := ⟨𝒰, h𝒰, rfl⟩
  obtain ⟨hcov, hclass_eq⟩ := Classical.choose_spec hclass
  exact ⟨Classical.choose hclass, hcov, (dite_eq_left hclass).symm.trans_le (le_sum repSize _),
    (combEquiv_of_arrowSet_eq (Classical.choose hclass) 𝒰 hclass_eq).symm⟩

/-- Let `IsCov` be a site and `Cov₀` a small set of its coverings. Then there is a cardinal `κ` such
that the coverings with at most `κ` members contain `Cov₀`, form a site, and represent every
covering up to combinatorial equivalence. The limit ordinal `α` is arbitrary. -/
@[stacks 000X "with a class of coverings in place of a set"]
theorem exists_covBounded_isSite
    {C : Type u} [Category.{v} C]
    (IsCov : Covering.{u, v, max u v} C → Prop)
    (hSite : IsSite IsCov)
    (Cov₀ : Set (Covering.{u, v, max u v} C))
    [hSmall : Small.{max u v} Cov₀]
    (hCov₀ : ∀ 𝒰 ∈ Cov₀, IsCov 𝒰) :
    ∃ (κ : Cardinal.{max u v}) (α : Ordinal.{max u v}),
      Order.IsSuccLimit α ∧
      (∀ 𝒰 ∈ Cov₀, CovBounded IsCov κ 𝒰) ∧
      IsSite (CovBounded IsCov κ) ∧
      (∀ 𝒰 : Covering C, IsCov 𝒰 →
        ∃ 𝒰' : Covering C,
          CovBounded IsCov κ 𝒰' ∧ Covering.CombEquiv 𝒰 𝒰') := by
  obtain ⟨κ₀, hκ₀⟩ := sup_cov0_card Cov₀
  obtain ⟨κ_rep, hκ_rep⟩ := exists_rep_bound IsCov
  obtain ⟨hIso, hComp, hBC⟩ := hSite
  have hκ : ℵ₀ ≤ ℵ₀ ⊔ κ₀ ⊔ κ_rep := le_sup_left.trans le_sup_left
  exact ⟨ℵ₀ ⊔ κ₀ ⊔ κ_rep, Ordinal.omega0, Ordinal.isSuccLimit_omega0,
    fun 𝒰 h𝒰 ↦ ⟨hCov₀ 𝒰 h𝒰, (hκ₀ 𝒰 h𝒰).trans (le_sup_of_le_left le_sup_right)⟩,
    ⟨covBounded_isoCond hIso hκ, covBounded_compositionCond hComp hκ,
      covBounded_baseChangeCond hBC⟩,
    exists_bounded_combequiv_rep le_sup_right hκ_rep⟩
