/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/InverseSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Presheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Mittag-Leffler condition for inverse systems

## Main definitions

* `DirInvSystem`: inverse systems of sets, with `DirInvSystem.limit` and
  `DirInvSystem.IsMittagLeffler`.
* `addInvLimit`, `IsMittagLefflerSystem`: the limit of an inverse system of abelian groups and the
  Mittag-Leffler condition for it.
* `IsExactSeq`: short exact sequences of inverse systems of abelian groups.

## Main results

* `DirInvSystem.nonempty_limit_of_isMittagLeffler`: a countable Mittag-Leffler system of nonempty
  sets has nonempty limit.
* `invLimit_map_surjective`: let `0 → A → B → C → 0` be an exact sequence of countable systems with
  `A` Mittag-Leffler. Then `lim B → lim C` is surjective.

## References

* [Stacks Project, Tag 0597](https://stacks.math.columbia.edu/tag/0597)
-/

@[expose] public section

section

variable {I : Type*} [Preorder I]

/-- An inverse system of sets over a preordered set `I`: sets `A i` and maps `A j → A i` for
`i ≤ j`, compatible with composition. -/
@[ega "0 8.1.9" "special case"]
structure DirInvSystem (A : I → Type*) where
  /-- The transition map `A j → A i` associated to a relation `i ≤ j`. -/
  φ : ∀ ⦃i j : I⦄, i ≤ j → A j → A i
  /-- The transition map for `i ≤ i` is the identity. -/
  φ_self : ∀ (i : I) (x : A i), φ (le_refl i) x = x
  /-- Functoriality: `φ_{ki} = φ_{ji} ∘ φ_{kj}` whenever `i ≤ j ≤ k`. -/
  φ_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : A k),
    φ hij (φ hjk x) = φ (hij.trans hjk) x

/-- The limit of an inverse system: the families `(a i)` such that `A j → A i` maps `a j` to
`a i`. -/
@[ega "0 8.1.9" "partial"]
def DirInvSystem.limit {A : I → Type*} (S : DirInvSystem A) : Set (∀ i, A i) :=
  {a | ∀ ⦃i j : I⦄ (h : i ≤ j), S.φ h (a j) = a i}

/-- An inverse system is *Mittag-Leffler* if for every `i` there is `j ≥ i` such that `A k → A i`
and `A j → A i` have the same image for all `k ≥ j`. -/
@[ega "0 13.1.2", ega "0 13.1.3", ega "III 4.1.7", sga "4½ Rapport 4.11"]
def DirInvSystem.IsMittagLeffler {A : I → Type*} (S : DirInvSystem A) : Prop :=
  ∀ i : I, ∃ j, ∃ h : i ≤ j, ∀ k, ∀ hk : j ≤ k,
    Set.range (S.φ (h.trans hk)) = Set.range (S.φ h)

/-- A countable nonempty directed preorder admits a monotone cofinal sequence. -/
theorem exists_monotone_cofinal_nat [Countable I] [Nonempty I] [IsDirected I (· ≤ ·)] :
    ∃ c : ℕ → I, Monotone c ∧ ∀ i, ∃ n, i ≤ c n := by
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let c : ℕ → I := fun n ↦
    Nat.rec (e 0) (fun n cn ↦ (directed_of (· ≤ ·) cn (e (n + 1))).choose) n
  have hce : ∀ n, e n ≤ c n
    | 0 => le_rfl
    | m + 1 => (directed_of (· ≤ ·) (c m) (e (m + 1))).choose_spec.right
  refine ⟨c, monotone_nat_of_le_succ fun n ↦
    (directed_of (· ≤ ·) (c n) (e (n + 1))).choose_spec.left, fun i ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he i
  exact ⟨n, hce n⟩

namespace DirInvSystem

variable {A : I → Type*} (S : DirInvSystem A)

/-- An element of `A i` is *stable* if it lies in the image of `A j → A i` for every `j ≥ i`. -/
@[ega "0 13.1.3"]
def Stable {i : I} (x : A i) : Prop :=
  ∀ ⦃j : I⦄ (h : i ≤ j), x ∈ Set.range (S.φ h)

/-- For `i ≤ j ≤ k` the image of `A k → A i` lies in that of `A j → A i`. -/
theorem range_mono {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    Set.range (S.φ (hij.trans hjk)) ⊆ Set.range (S.φ hij) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨S.φ hjk x, S.φ_comp hij hjk x⟩

/-- If the images of `A k → A i` agree for `k ≥ j₁`, they consist of the stable elements. -/
@[ega "0 13.1.2" "special case", ega "0 13.1.3" "partial"]
theorem stable_eq_range {i j₁ : I} (h : i ≤ j₁)
    (hstab : ∀ k, ∀ hk : j₁ ≤ k, Set.range (S.φ (h.trans hk)) = Set.range (S.φ h))
    [IsDirected I (· ≤ ·)] :
    {x : A i | S.Stable x} = Set.range (S.φ h) := by
  refine Set.ext fun x ↦ ⟨fun hx ↦ hx h, fun hx j hj ↦ ?_⟩
  obtain ⟨k, hjk, hj₁k⟩ := directed_of (· ≤ ·) j j₁
  exact S.range_mono hj hjk (by rwa [hstab k hj₁k])

/-- An index from which on the images in `A i` agree. -/
noncomputable def stab (hML : S.IsMittagLeffler) (i : I) : I :=
  (hML i).choose

/-- The index `stab i` is at least `i`. -/
theorem le_stab (hML : S.IsMittagLeffler) (i : I) : i ≤ S.stab hML i :=
  (hML i).choose_spec.choose

/-- For `k ≥ stab i` the image of `A k → A i` is that of `A (stab i) → A i`. -/
theorem stab_spec (hML : S.IsMittagLeffler) (i : I) :
    ∀ k, ∀ hk : S.stab hML i ≤ k,
      Set.range (S.φ ((S.le_stab hML i).trans hk)) = Set.range (S.φ (S.le_stab hML i)) :=
  (hML i).choose_spec.choose_spec

/-- The stable elements of `A i` are the image of `A (stab i) → A i`. -/
@[ega "0 13.1.2" "special case", ega "0 13.1.3" "under (ML)"]
theorem stable_eq_range_stab (hML : S.IsMittagLeffler) (i : I) [IsDirected I (· ≤ ·)] :
    {x : A i | S.Stable x} = Set.range (S.φ (S.le_stab hML i)) :=
  S.stable_eq_range (S.le_stab hML i) (S.stab_spec hML i)

/-- A Mittag-Leffler system of nonempty sets has stable elements at every index. -/
theorem stable_nonempty (hML : S.IsMittagLeffler) (hne : ∀ i, Nonempty (A i))
    (i : I) [IsDirected I (· ≤ ·)] :
    ∃ x : A i, S.Stable x := by
  obtain ⟨z⟩ := hne (S.stab hML i)
  exact ⟨_, (S.stable_eq_range_stab hML i).ge ⟨z, rfl⟩⟩

/-- In a Mittag-Leffler system every stable element of `A i` comes from a stable element of
`A j`. -/
@[ega "0 13.1.2" "special case", ega "0 13.1.3" "under (ML)", ega "0 13.4.2" "partial"]
theorem stable_surjective (hML : S.IsMittagLeffler) {i j : I} (hij : i ≤ j)
    {x : A i} (hx : S.Stable x) [IsDirected I (· ≤ ·)] :
    ∃ y : A j, S.Stable y ∧ S.φ hij y = x := by
  obtain ⟨z, rfl⟩ := hx (hij.trans (S.le_stab hML j))
  exact ⟨S.φ (S.le_stab hML j) z, (S.stable_eq_range_stab hML j).ge ⟨z, rfl⟩,
    S.φ_comp _ _ z⟩

/-- A Mittag-Leffler system of nonempty sets with a monotone cofinal sequence of indices has
nonempty limit. -/
theorem nonempty_limit_of_monotone_cofinal (hML : S.IsMittagLeffler)
    (hne : ∀ i, Nonempty (A i)) [IsDirected I (· ≤ ·)] {c : ℕ → I} (hc : Monotone c)
    (hcof : ∀ i, ∃ n, i ≤ c n) : S.limit.Nonempty := by
  obtain ⟨b₀, hb₀⟩ := S.stable_nonempty hML hne (c 0)
  let g : (n : ℕ) → {x : A (c n) // S.Stable x} :=
    fun n ↦ Nat.rec ⟨b₀, hb₀⟩
      (fun n gn ↦ ⟨(S.stable_surjective hML (hc n.le_succ) gn.property).choose,
        (S.stable_surjective hML (hc n.le_succ) gn.property).choose_spec.left⟩) n
  have hglink : ∀ n, S.φ (hc n.le_succ) (g (n + 1)).val = (g n).val := fun n ↦
    (S.stable_surjective hML (hc n.le_succ) (g n).property).choose_spec.right
  have hgchain : ∀ {m n : ℕ} (h : m ≤ n), S.φ (hc h) (g n).val = (g m).val := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact S.φ_self _ _
    | succ k hmk ih => rw [← ih, ← hglink k, S.φ_comp]
  have hwd : ∀ (i : I) (m n : ℕ) (hm : i ≤ c m) (hn : i ≤ c n),
      S.φ hm (g m).val = S.φ hn (g n).val := fun i m n hm hn ↦ by
    rw [← hgchain (le_max_left m n), ← hgchain (le_max_right m n), S.φ_comp, S.φ_comp]
  refine ⟨fun i ↦ S.φ (hcof i).choose_spec (g (hcof i).choose).val, fun i j hij ↦ ?_⟩
  obtain ⟨n, hjn⟩ := hcof j
  beta_reduce
  rw [hwd i _ n (hcof i).choose_spec (hij.trans hjn), hwd j _ n (hcof j).choose_spec hjn,
    S.φ_comp hij hjn]

end DirInvSystem

/-- **Stacks 0597.** A Mittag-Leffler system of nonempty sets over a countable directed set has
nonempty limit. -/
@[stacks 0597, sga "4 I App.Lemma3" "more general"]
theorem DirInvSystem.nonempty_limit_of_isMittagLeffler
    [Countable I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {A : I → Type*} (S : DirInvSystem A)
    (hML : S.IsMittagLeffler) (hne : ∀ i, Nonempty (A i)) :
    S.limit.Nonempty :=
  let ⟨_, hc, hcof⟩ := exists_monotone_cofinal_nat (I := I)
  S.nonempty_limit_of_monotone_cofinal hML hne hc hcof

end

open Function

section Defs

variable {I : Type*} [Preorder I]

/-- The limit of an inverse system of abelian groups, as a subgroup of the product. -/
@[ega "0 13.1.1"]
def addInvLimit (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (φ : ⦃i j : I⦄ → i ≤ j → (A j →+ A i)) : AddSubgroup (∀ i, A i) where
  carrier := {a | ∀ ⦃i j : I⦄ (h : i ≤ j), φ h (a j) = a i}
  zero_mem' := by
    intro i j h
    simp
  add_mem' := by
    intro a b ha hb i j h
    simp [ha h, hb h]
  neg_mem' := by
    intro a ha i j h
    simp [ha h]

variable (A : I → Type*) [∀ i, AddCommGroup (A i)]
  (φ : ⦃i j : I⦄ → i ≤ j → (A j →+ A i))
variable (B : I → Type*) [∀ i, AddCommGroup (B i)]
  (ψ : ⦃i j : I⦄ → i ≤ j → (B j →+ B i))

/-- The maps `f i : A i → B i` form a morphism of inverse systems. -/
def IsInverseSystemMorphism (f : ⦃i : I⦄ → (A i →+ B i)) : Prop :=
  ∀ ⦃i j : I⦄ (h : i ≤ j), (f (i := i)).comp (φ h) = (ψ h).comp (f (i := j))

/-- The map `lim A → lim B` induced by a morphism of inverse systems. -/
@[ega "0 13.1.1"]
def addInvLimit.map (f : ⦃i : I⦄ → (A i →+ B i)) (hf : IsInverseSystemMorphism A φ B ψ f) :
    addInvLimit A φ →+ addInvLimit B ψ where
  toFun a := ⟨fun i ↦ f ((a : ∀ i, A i) i), by
    intro i j h
    simpa [a.property h] using (DFunLike.congr_fun (hf h) ((a : ∀ i, A i) j)).symm⟩
  map_zero' := by
    ext i
    simp
  map_add' a b := by
    ext i
    simp

/-- An inverse system of abelian groups is *Mittag-Leffler* if for every `i` there is `j ≥ i` such
that `A k → A i` and `A j → A i` have the same image for all `k ≥ j`. -/
@[ega "0 13.1.2", ega "III 4.1.7", sga "4½ Rapport 4.11"]
def IsMittagLefflerSystem : Prop :=
  ∀ i : I, ∃ (j : I) (h : i ≤ j),
    ∀ ⦃k : I⦄ (hjk : j ≤ k), Set.range (φ (le_trans h hjk)) = Set.range (φ h)

end Defs

section Helpers

variable {I : Type*} [Preorder I]
variable {A : I → Type*} [∀ i, AddCommGroup (A i)]
  {φ : ⦃i j : I⦄ → i ≤ j → (A j →+ A i)}
variable {B : I → Type*} [∀ i, AddCommGroup (B i)]
  {ψ : ⦃i j : I⦄ → i ≤ j → (B j →+ B i)}
variable {C : I → Type*} [∀ i, AddCommGroup (C i)]
  {χ : ⦃i j : I⦄ → i ≤ j → (C j →+ C i)}

/-- A morphism of inverse systems commutes with the transition maps. -/
private theorem IsInverseSystemMorphism.map_apply {f : ⦃i : I⦄ → (A i →+ B i)}
    (hf : IsInverseSystemMorphism A φ B ψ f) ⦃i j : I⦄ (h : i ≤ j) (a : A j) :
    f (φ h a) = ψ h (f a) := by
  simpa using DFunLike.congr_fun (hf h) a

/-- The `i`-th coordinate of `lim f a` is `f_i (a i)`. -/
@[simp] theorem addInvLimit.map_coe (f : ⦃i : I⦄ → (A i →+ B i))
    (hf : IsInverseSystemMorphism A φ B ψ f)
    (a : addInvLimit A φ) (i : I) :
    ((addInvLimit.map A φ B ψ f hf a : ∀ i, B i) i) = f ((a : ∀ i, A i) i) := rfl

end Helpers

section Surjectivity

variable {I : Type*} [Preorder I]
variable {A : I → Type*} [∀ i, AddCommGroup (A i)]
  {φ : ⦃i j : I⦄ → i ≤ j → (A j →+ A i)}
variable {B : I → Type*} [∀ i, AddCommGroup (B i)]
  {ψ : ⦃i j : I⦄ → i ≤ j → (B j →+ B i)}
variable {C : I → Type*} [∀ i, AddCommGroup (C i)]
  {χ : ⦃i j : I⦄ → i ≤ j → (C j →+ C i)}

/-- Let `A → B → C` be an exact sequence of inverse systems with `B i → C i` surjective, and let
`c ∈ lim C`. If `A k → A i` and `A j → A i` have the same image, `i ≤ j ≤ k`, then every `d ∈ B j`
over `c j` has the same image in `B i` as some `e ∈ B k` over `c k`. -/
theorem exists_fiber_lift_of_range_eq
    (hψ : InverseSystem (fun _ _ h ↦ (ψ h : _ → _)))
    {f : ⦃i : I⦄ → (A i →+ B i)} {g : ⦃i : I⦄ → (B i →+ C i)}
    (hf_mor : IsInverseSystemMorphism A φ B ψ f)
    (hg_mor : IsInverseSystemMorphism B ψ C χ g)
    (h_exact : ∀ i, (f (i := i)).range = (g (i := i)).ker)
    (hg_surj : ∀ i, Function.Surjective (g (i := i)))
    (c : addInvLimit C χ) {i j k : I} (h : i ≤ j) (hjk : j ≤ k)
    (hstab : Set.range (φ (h.trans hjk)) = Set.range (φ h))
    (d : B j) (hd : g d = (c : ∀ i, C i) j) :
    ∃ e : B k, g e = (c : ∀ i, C i) k ∧ ψ (h.trans hjk) e = ψ h d := by
  have hc : ∀ ⦃i j : I⦄ (h : i ≤ j), χ h ((c : ∀ i, C i) j) = (c : ∀ i, C i) i := c.property
  obtain ⟨b₀, hb₀⟩ := hg_surj k ((c : ∀ i, C i) k)
  have hgb : g (ψ hjk b₀) = (c : ∀ i, C i) j := by
    rw [hg_mor.map_apply, hb₀, hc hjk]
  obtain ⟨a, ha⟩ : d - ψ hjk b₀ ∈ (f (i := j)).range := by
    rw [h_exact j, AddMonoidHom.mem_ker, map_sub, hd, hgb, sub_self]
  obtain ⟨a', ha'⟩ : φ h a ∈ Set.range (φ (h.trans hjk)) := hstab ▸ ⟨a, rfl⟩
  have e₂ : ψ (h.trans hjk) b₀ = ψ h (ψ hjk b₀) := (hψ.map_map h hjk b₀).symm
  refine ⟨b₀ + f a', by
    rw [map_add, hb₀, AddMonoidHom.mem_ker.mp ((h_exact k).le ⟨a', rfl⟩), add_zero], ?_⟩
  rw [map_add, ← hf_mor.map_apply, ha', hf_mor.map_apply, ha, map_sub, e₂]
  abel

/-- Let `A → B → C` be an exact sequence of countable inverse systems with `B i → C i` surjective
and `A` Mittag-Leffler. Every element of `lim C` comes from a compatible family in `B`. -/
@[ega "0 13.2.2" "partial"]
theorem mittagLeffler_section
    [IsDirected I (· ≤ ·)] [Nonempty I] [Countable I]
    (hψ : InverseSystem (fun _ _ h ↦ (ψ h : _ → _)))
    {f : ⦃i : I⦄ → (A i →+ B i)} {g : ⦃i : I⦄ → (B i →+ C i)}
    (hf_mor : IsInverseSystemMorphism A φ B ψ f)
    (hg_mor : IsInverseSystemMorphism B ψ C χ g)
    (h_exact : ∀ i, (f (i := i)).range = (g (i := i)).ker)
    (hg_surj : ∀ i, Function.Surjective (g (i := i)))
    (hML : IsMittagLefflerSystem A φ)
    (c : addInvLimit C χ) :
    ∃ b : ∀ i, B i, (∀ ⦃i j : I⦄ (h : i ≤ j), ψ h (b j) = b i) ∧
      (∀ i, g (b i) = (c : ∀ i, C i) i) := by
  have hc : ∀ ⦃i j : I⦄ (h : i ≤ j), χ h ((c : ∀ i, C i) j) = (c : ∀ i, C i) i := c.property
  let E : I → Type _ := fun i ↦ {b : B i // g b = (c : ∀ i, C i) i}
  let tE : ⦃i j : I⦄ → i ≤ j → E j → E i := fun _ _ h e ↦
    ⟨ψ h e.1, by rw [hg_mor.map_apply, e.2, hc]⟩
  have htE_comp ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (e : E k) :
      tE hij (tE hjk e) = tE (hij.trans hjk) e :=
    Subtype.ext (hψ.map_map hij hjk e.1)
  have hEML : ∀ i : I, ∃ (j : I) (h : i ≤ j),
      ∀ k, ∀ hjk : j ≤ k, Set.range (tE (le_trans h hjk)) = Set.range (tE h) := by
    intro i
    obtain ⟨j, h, hstab⟩ := hML i
    refine ⟨j, h, fun k hjk ↦ le_antisymm ?_ ?_⟩
    · rintro _ ⟨e, rfl⟩
      exact ⟨tE hjk e, htE_comp h hjk e⟩
    · rintro _ ⟨d, rfl⟩
      obtain ⟨e, he, he'⟩ := exists_fiber_lift_of_range_eq hψ hf_mor hg_mor h_exact hg_surj c h
        hjk (hstab hjk) d.1 d.2
      exact ⟨⟨e, he⟩, Subtype.ext he'⟩
  obtain ⟨s, hs⟩ := DirInvSystem.nonempty_limit_of_isMittagLeffler
    ⟨tE, fun i e ↦ Subtype.ext (hψ.map_self e.1), htE_comp⟩ hEML
    fun i ↦ (hg_surj i ((c : ∀ i, C i) i)).elim fun b hb ↦ ⟨⟨b, hb⟩⟩
  exact ⟨fun i ↦ (s i).1, fun _ _ h ↦ congrArg Subtype.val (hs h), fun i ↦ (s i).2⟩

end Surjectivity

section Exactness

variable {I : Type*} [Preorder I]
variable {A : I → Type*} [∀ i, AddCommGroup (A i)]
  {φ : ⦃i j : I⦄ → i ≤ j → (A j →+ A i)}
variable {B : I → Type*} [∀ i, AddCommGroup (B i)]
  {ψ : ⦃i j : I⦄ → i ≤ j → (B j →+ B i)}
variable {C : I → Type*} [∀ i, AddCommGroup (C i)]
  {χ : ⦃i j : I⦄ → i ≤ j → (C j →+ C i)}

/-- The sequence `0 → A → B → C → 0` of morphisms of inverse systems is exact at every index. -/
structure IsExactSeq
    (f : ⦃i : I⦄ → (A i →+ B i)) (g : ⦃i : I⦄ → (B i →+ C i)) : Prop where
  /-- `f` is a morphism of inverse systems. -/
  hf_mor : IsInverseSystemMorphism A φ B ψ f
  /-- `g` is a morphism of inverse systems. -/
  hg_mor : IsInverseSystemMorphism B ψ C χ g
  /-- Each `f_i` is injective. -/
  hf_inj : ∀ i, Function.Injective (f (i := i))
  /-- Exactness in the middle: `range f_i = ker g_i`. -/
  h_exact : ∀ i, (f (i := i)).range = (g (i := i)).ker
  /-- Each `g_i` is surjective. -/
  hg_surj : ∀ i, Function.Surjective (g (i := i))

end Exactness

/-- Let `0 → A → B → C → 0` be an exact sequence of countable inverse systems of abelian groups with
`A` Mittag-Leffler. Then `lim B → lim C` is surjective. -/
@[ega "0 13.2.2" "partial", ega "III 4.1.7.21" "partial"]
theorem invLimit_map_surjective
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] [Countable I]
    {A : I → Type*} [∀ i, AddCommGroup (A i)]
    {φ : ⦃i j : I⦄ → i ≤ j → (A j →+ A i)}
    {B : I → Type*} [∀ i, AddCommGroup (B i)]
    {ψ : ⦃i j : I⦄ → i ≤ j → (B j →+ B i)}
    (hψ : InverseSystem (fun _ _ h ↦ (ψ h : _ → _)))
    {C : I → Type*} [∀ i, AddCommGroup (C i)]
    {χ : ⦃i j : I⦄ → i ≤ j → (C j →+ C i)}
    {f : ⦃i : I⦄ → (A i →+ B i)} {g : ⦃i : I⦄ → (B i →+ C i)}
    (hexact : IsExactSeq (φ := φ) (ψ := ψ) (χ := χ) f g)
    (hML : IsMittagLefflerSystem A φ) :
    Function.Surjective (addInvLimit.map B ψ C χ g hexact.hg_mor) :=
  fun c ↦
    have ⟨b, hb, hgb⟩ := mittagLeffler_section hψ hexact.hf_mor hexact.hg_mor hexact.h_exact
      hexact.hg_surj hML c
    ⟨⟨b, hb⟩, Subtype.ext (funext hgb)⟩
