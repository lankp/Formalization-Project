/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/
DescentAndFreeze.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; another proof, with pushouts and
eventually constant colimits; names.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Data.ENat.Lattice
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Preliminaries.HomologicalAlgebra.Double
import Preliminaries.HomologicalAlgebra.SerreClass
public import Preliminaries.Tags.StacksAttribute

/-!
# Resolutions by objects of dimension zero

Let `d` be a function on the objects of an abelian category with values in `ℕ∞` that behaves like
the cohomological dimension of a left exact functor.  A complex `K` with `n + d (Kⁿ) → -∞` for
`n → -∞` has a quasi-isomorphism to a complex whose terms have `d = 0`.

## Main definitions

* `DCAG.BoundedCohomologicalDimension`: the hypotheses on `d`.
* `DCAG.BoundedCohomologicalDimension.TendsToNegInfty`: the hypothesis on `K`.

## Main results

* `DCAG.BoundedCohomologicalDimension.exists_quasiIso_forall_eq_zero`: the resolution.
* `CochainComplex.exists_quasiIso_isPushout`: a monomorphism `Kⁿ ⟶ M` extends to a
  quasi-isomorphism from `K` that changes only the degrees `n` and `n + 1`.
* `CochainComplex.exists_quasiIso_of_sequence`: the limit of a sequence of quasi-isomorphisms,
  almost all of which are isomorphisms in each degree.

## References

* [Stacks Project, Tag 07K6](https://stacks.math.columbia.edu/tag/07K6)
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

variable {A : Type*} [Category A] [Abelian A]

/-- In a pushout square the sequence `0 → X₁ → X₂ ⊞ X₃ → X₄ → 0` is short exact if `X₁ ⟶ X₃` is a
monomorphism. -/
private lemma shortExact_of_isPushout {X₁ X₂ X₃ X₄ : A} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃} {f : X₂ ⟶ X₄}
    {g : X₃ ⟶ X₄} (h : IsPushout p q f g) [Mono q] : h.shortComplex.ShortExact where
  exact := h.exact_shortComplex
  mono_f := by
    have : Mono (h.shortComplex.f ≫ biprod.snd) :=
      (biprod.lift_snd p (-q)).symm ▸ inferInstanceAs (Mono (-q))
    exact mono_of_mono _ biprod.snd
  epi_g := h.epi_shortComplex_g

/-- The sequence `0 → Y → X ⊞ Y → X → 0` is short exact. -/
private lemma shortExact_inr_fst (X Y : A) :
    (ShortComplex.mk (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst biprod.inr_fst).ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := biprod.snd, s := biprod.inl, id := by rw [add_comm]; exact biprod.total }

/-- In a pushout square `X₂ ⟶ X₄` is the restriction of `X₂ ⊞ X₃ ⟶ X₄`. -/
private lemma inl_comp_shortComplex_g {X₁ X₂ X₃ X₄ : A} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃} {f : X₂ ⟶ X₄}
    {g : X₃ ⟶ X₄} (h : IsPushout p q f g) : biprod.inl ≫ h.shortComplex.g = f :=
  biprod.inl_desc _ _

namespace CochainComplex

/-- The pushout of an acyclic complex along a monomorphism to an acyclic complex is a
quasi-isomorphism. -/
private lemma quasiIso_inl_of_isPushout {D D' K L : CochainComplex A ℤ} {p : D ⟶ K} {q : D ⟶ D'}
    {f : K ⟶ L} {g : D' ⟶ L} (h : IsPushout p q f g) [Mono q] (hD : D.Acyclic)
    (hD' : D'.Acyclic) : QuasiIso f := by
  have h₁ : QuasiIso h.shortComplex.g := quasiIso_g_of_acyclic (shortExact_of_isPushout h) hD
  have h₂ : QuasiIso (biprod.fst : K ⊞ D' ⟶ K) :=
    quasiIso_g_of_acyclic (shortExact_inr_fst K D') hD'
  have h₃ : QuasiIso ((biprod.inl : K ⟶ K ⊞ D') ≫ biprod.fst) :=
    (biprod.inl_fst (X := K) (Y := D')).symm ▸ inferInstanceAs (QuasiIso (𝟙 K))
  have h₄ := quasiIso_of_comp_right (biprod.inl : K ⟶ K ⊞ D') biprod.fst
  exact inl_comp_shortComplex_g h ▸ quasiIso_comp (hφ := h₄) (hφ' := h₁)

/-- A monomorphism `X ⟶ Y` gives a monomorphism from the complex `X ⟶ X` to `Y ⟶ Y`. -/
private lemma mono_doubleHom_id {i j : ℤ} (hr : (ComplexShape.up ℤ).Rel i j) (hij : i ≠ j) {X Y : A}
    (f : X ⟶ Y) [Mono f] : Mono (doubleHom (f := 𝟙 X) (g := 𝟙 Y) hr hij f f (by simp)) :=
  mono_of_mono_f _ fun m ↦ by
    by_cases h₀ : m = i
    · subst h₀
      rw [doubleHom, mkHomFromDouble_f₀]
      infer_instance
    by_cases h₁ : m = j
    · subst h₁
      rw [doubleHom, mkHomFromDouble_f₁]
      infer_instance
    exact ⟨fun _ _ _ ↦ (isZero_double_X _ hr m h₀ h₁).eq_of_tgt _ _⟩

/-- A monomorphism `ι : Kⁿ ⟶ M` extends to a quasi-isomorphism `f : K ⟶ L` with `Lⁿ = M` and
`Lⁿ⁺¹` the pushout of `Kⁿ⁺¹` and `M`, which is an isomorphism in the other degrees. -/
theorem exists_quasiIso_isPushout (K : CochainComplex A ℤ) (n : ℤ) {M : A} (ι : K.X n ⟶ M)
    [Mono ι] :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L) (e : M ≅ L.X n), QuasiIso f ∧
      IsPushout (K.d n (n + 1)) ι (f.f (n + 1)) (e.hom ≫ L.d n (n + 1)) ∧
      ∀ m, m ≠ n → m ≠ n + 1 → IsIso (f.f m) := by
  have hr : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  have hn : n ≠ n + 1 := by lia
  let p : double (𝟙 (K.X n)) hr ⟶ K :=
    mkHomFromDouble hr hn (𝟙 _) (K.d n (n + 1)) (by simp) (by simp)
  let q : double (𝟙 (K.X n)) hr ⟶ double (𝟙 M) hr := doubleHom hr hn ι ι (by simp)
  have hq : Mono q := mono_doubleHom_id hr hn ι
  have h := IsPushout.of_hasPushout p q
  have hX (m : ℤ) := h.map (eval A (.up ℤ) m)
  have hp : IsIso ((eval A (.up ℤ) n).map p) := by
    rw [eval_map, mkHomFromDouble_f₀]
    infer_instance
  have : IsIso ((pushout.inr p q).f n) := (hX n).isIso_inr_of_isIso
  refine ⟨pushout p q, pushout.inl p q,
    (doubleXIso₀ (𝟙 M) hr).symm ≪≫ asIso ((pushout.inr p q).f n),
    quasiIso_inl_of_isPushout h (acyclic_double_id _ hr hn) (acyclic_double_id _ hr hn),
    (hX (n + 1)).of_iso (doubleXIso₁ (𝟙 (K.X n)) hr hn) (Iso.refl _) (doubleXIso₁ (𝟙 M) hr hn)
      (Iso.refl _) ?_ ?_ ?_ ?_, fun m h₀ h₁ ↦ ?_⟩
  · simp [p]
  · simp [q, doubleHom]
  · simp
  · simp [double_d _ hr hn]
  · have : IsIso ((eval A (.up ℤ) m).map q) :=
      (isZero_double_X (𝟙 (K.X n)) hr m h₀ h₁).isIso (isZero_double_X (𝟙 M) hr m h₀ h₁) _
    exact (hX m).isIso_inl_of_isIso

/-- A functor `F` on `ℕ` is constant from `s` on if the maps `F k ⟶ F (k + 1)` for `k ≥ s` are
isomorphisms. -/
private lemma isEventuallyConstantFrom_of_isIso {C : Type*} [Category C] {F : ℕ ⥤ C} {s : ℕ}
    (hF : ∀ k, s ≤ k → IsIso (F.map (homOfLE (Nat.le_succ k)))) : F.IsEventuallyConstantFrom s := by
  intro t φ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom φ)
  induction j with
  | zero => exact inferInstanceAs (IsIso (F.map (𝟙 s)))
  | succ j ih =>
    have := ih (homOfLE (Nat.le_add_right s j))
    have := hF _ (Nat.le_add_right s j)
    rw [Subsingleton.elim φ (homOfLE (Nat.le_add_right s j) ≫ homOfLE (Nat.le_succ (s + j))),
      F.map_comp]
    infer_instance

section Sequence

variable {F : ℕ → CochainComplex A ℤ} (g : ∀ k, F k ⟶ F (k + 1))

/-- The maps from the first complex of a sequence of quasi-isomorphisms are quasi-isomorphisms. -/
private lemma quasiIso_ofSequence_map (hg : ∀ k, QuasiIso (g k)) (k : ℕ) :
    QuasiIso ((Functor.ofSequence g).map (homOfLE (Nat.zero_le k))) := by
  induction k with
  | zero => exact inferInstanceAs (QuasiIso ((Functor.ofSequence g).map (𝟙 0)))
  | succ k ih =>
    rw [← homOfLE_comp (Nat.zero_le k) (Nat.le_succ k), Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ]
    exact quasiIso_comp (hφ := ih) (hφ' := hg k)

/-- A sequence of quasi-isomorphisms of which almost all are isomorphisms in each degree has a
colimit, to which the first complex maps by a quasi-isomorphism.  In each degree the colimit is
reached. -/
private lemma exists_cocone_ofSequence (hg : ∀ k, QuasiIso (g k))
    (hg' : ∀ m : ℤ, ∃ s, ∀ k, s ≤ k → IsIso ((g k).f m)) :
    ∃ c : Cocone (Functor.ofSequence g), QuasiIso (c.ι.app 0) ∧
      ∀ (m : ℤ) (s : ℕ), (∀ k, s ≤ k → IsIso ((g k).f m)) → IsIso ((c.ι.app s).f m) := by
  have hev (m : ℤ) (s : ℕ) (hs : ∀ k, s ≤ k → IsIso ((g k).f m)) :
      (Functor.ofSequence g ⋙ eval A (.up ℤ) m).IsEventuallyConstantFrom s :=
    isEventuallyConstantFrom_of_isIso fun k hk ↦ by
      rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
      exact hs k hk
  have (m : ℤ) := (hev m _ (hg' m).choose_spec).hasColimit
  let c := colimit.cocone (Functor.ofSequence g)
  have hc (m : ℤ) (s : ℕ) (hs : ∀ k, s ≤ k → IsIso ((g k).f m)) : IsIso ((c.ι.app s).f m) :=
    (hev m s hs).isIso_ι_of_isColimit
      (isColimitOfPreserves (eval A (.up ℤ) m) (colimit.isColimit (Functor.ofSequence g)))
  refine ⟨c, ⟨fun i ↦ ?_⟩, hc⟩
  choose s hs using hg'
  let t := max (s (i - 1)) (max (s i) (s (i + 1)))
  have ht : QuasiIsoAt (c.ι.app t) i := by
    rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
    let φ := (shortComplexFunctor' A (.up ℤ) (i - 1) i (i + 1)).map (c.ι.app t)
    have : IsIso φ.τ₁ := hc (i - 1) t fun k hk ↦ hs _ k (by lia)
    have : IsIso φ.τ₂ := hc i t fun k hk ↦ hs _ k (by lia)
    have : IsIso φ.τ₃ := hc (i + 1) t fun k hk ↦ hs _ k (by lia)
    exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ
  have h := quasiIso_ofSequence_map g hg t
  exact c.w (homOfLE (Nat.zero_le t)) ▸ quasiIsoAt_comp _ _ i

end Sequence

/-- Let `Q k` be conditions on complexes such that `K` satisfies `Q 0` and each complex with `Q k`
has a quasi-isomorphism to one with `Q (k + 1)` that is an isomorphism in the degrees `m` with
`R k m`.  If for each `m` almost all `k` have `R k m`, there is a quasi-isomorphism `f : K ⟶ L` such
that `L` agrees in each degree with complexes that satisfy `Q k`, for almost all `k`. -/
theorem exists_quasiIso_of_sequence {K : CochainComplex A ℤ} (Q : ℕ → CochainComplex A ℤ → Prop)
    (R : ℕ → ℤ → Prop) (h₀ : Q 0 K)
    (hQ : ∀ k L, Q k L → ∃ (L' : CochainComplex A ℤ) (f : L ⟶ L'), QuasiIso f ∧ Q (k + 1) L' ∧
      ∀ m, R k m → IsIso (f.f m))
    (hR : ∀ m, ∃ s, ∀ k, s ≤ k → R k m) :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧
      (∀ m, (∀ k, R k m) → IsIso (f.f m)) ∧
      ∀ m, ∃ s, ∀ k, s ≤ k → ∃ L', Q k L' ∧ Nonempty (L'.X m ≅ L.X m) := by
  choose L' f hf hL' hiso using hQ
  let F : ∀ k, {L // Q k L} := fun k ↦
    Nat.rec ⟨K, h₀⟩ (fun k L ↦ ⟨L' k L.1 L.2, hL' k L.1 L.2⟩) k
  let g (k : ℕ) : (F k).1 ⟶ (F (k + 1)).1 := f k (F k).1 (F k).2
  have hg (k : ℕ) : QuasiIso (g k) := hf k _ _
  have hgR (k : ℕ) (m : ℤ) (h : R k m) : IsIso ((g k).f m) := hiso k _ _ m h
  obtain ⟨c, hc, hc'⟩ := exists_cocone_ofSequence g hg fun m ↦
    (hR m).imp fun s hs k hk ↦ hgR k m (hs k hk)
  refine ⟨c.pt, c.ι.app 0, hc, fun m hm ↦ hc' m 0 fun k _ ↦ hgR k m (hm k), fun m ↦ ?_⟩
  obtain ⟨s, hs⟩ := hR m
  refine ⟨s, fun k hk ↦ ⟨(F k).1, (F k).2, ?_⟩⟩
  have := hc' m k fun l hl ↦ hgR l m (hs l (hk.trans hl))
  exact ⟨@asIso _ _ _ _ ((c.ι.app k).f m) this⟩

end CochainComplex

namespace DCAG

/-- A function `d` on the objects of an abelian category with values in `ℕ∞` satisfies the
hypotheses of *bounded cohomological dimension* if every object embeds into one with `d = 0`,
`d (X ⊞ Y) ≤ max (d X) (d Y)`, and `d X₃ ≤ max (d X₁ - 1) (d X₂)` for every short exact sequence
`0 → X₁ → X₂ → X₃ → 0`. -/
structure BoundedCohomologicalDimension (d : A → ℕ∞) : Prop where
  /-- Every object embeds into an object with `d = 0`. -/
  embed : ∀ X : A, ∃ (B : A) (i : X ⟶ B), Mono i ∧ d B = 0
  /-- `d (X ⊞ Y)` is at most the maximum of `d X` and `d Y`. -/
  biprod_le : ∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y)
  /-- For a short exact sequence, `d X₃ ≤ max (d X₁ - 1) (d X₂)`. -/
  shortExact_le : ∀ S : ShortComplex A, S.ShortExact → d S.X₃ ≤ max (d S.X₁ - 1) (d S.X₂)

namespace BoundedCohomologicalDimension

/-- The condition `n + d (Kⁿ) → -∞` for `n → -∞`: for every `N` and all sufficiently small `n`,
`d (Kⁿ)` is a natural number `m` with `n + m ≤ N`. -/
def TendsToNegInfty (d : A → ℕ∞) (K : CochainComplex A ℤ) : Prop :=
  ∀ N : ℤ, ∃ n₀ : ℤ, ∀ n : ℤ, n ≤ n₀ → ∃ m : ℕ, d (K.X n) = (m : ℕ∞) ∧ n + (m : ℤ) ≤ N

variable {d : A → ℕ∞} (hd : BoundedCohomologicalDimension d)
include hd

/-- Isomorphic objects have the same value of `d`. -/
lemma eq_of_iso {X Y : A} (e : X ≅ Y) : d X = d Y := by
  have h₀ {Z : A} (hZ : IsZero Z) : d Z = 0 := by
    obtain ⟨B, -, -, hB⟩ := hd.embed Z
    have h := hd.shortExact_le (.mk (𝟙 B) (0 : B ⟶ Z) (by simp))
      { exact := (ShortComplex.exact_iff_epi _ rfl).2 inferInstance, epi_g := hZ.epi _ }
    simpa [hB] using h
  have hle {X Y : A} (e : X ≅ Y) : d Y ≤ d X := by
    have h := hd.shortExact_le (.mk (0 : ⊥_ A ⟶ X) e.hom (by simp))
      { exact := (ShortComplex.exact_iff_mono _ rfl).2 inferInstance,
        mono_f := initialIsInitial.isZero.mono _ }
    simpa [h₀ initialIsInitial.isZero] using h
  exact (hle e.symm).antisymm (hle e)

/-- The term `Kⁿ` can be replaced by one with `d = 0`: this changes only the degrees `n` and
`n + 1`, and the new value of `d` in degree `n + 1` is at most `d (Kⁿ) - 1` or `d (Kⁿ⁺¹)`. -/
private lemma exists_replacement (K : CochainComplex A ℤ) (n : ℤ) :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧ d (L.X n) = 0 ∧
      d (L.X (n + 1)) ≤ max (d (K.X n) - 1) (d (K.X (n + 1))) ∧
      ∀ m, m ≠ n → m ≠ n + 1 → IsIso (f.f m) := by
  obtain ⟨M, ι, hι, hM⟩ := hd.embed (K.X n)
  obtain ⟨L, f, e, hf, h, hiso⟩ := K.exists_quasiIso_isPushout n ι
  refine ⟨L, f, hf, (hd.eq_of_iso e).symm.trans hM, ?_, hiso⟩
  exact (hd.shortExact_le h.shortComplex (shortExact_of_isPushout h)).trans
    (max_le_max le_rfl ((hd.biprod_le _ _).trans (by simp [hM])))

/-- If `d` is zero in the degrees above `n` and at most `k` in degree `n`, then `Kⁿ, …, Kⁿ⁺ᵏ` can be
replaced such that `d` is zero in the degrees from `n` on. -/
private lemma exists_replacement_of_le (k : ℕ) (K : CochainComplex A ℤ) (n : ℤ)
    (hk : d (K.X n) ≤ k) (hK : ∀ m, n < m → d (K.X m) = 0) :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧ (∀ m, n ≤ m → d (L.X m) = 0) ∧
      ∀ m, m < n ∨ n + k < m → IsIso (f.f m) := by
  induction k generalizing K n with
  | zero =>
    refine ⟨K, 𝟙 K, inferInstance, fun m hm ↦ ?_, fun m _ ↦ inferInstance⟩
    obtain rfl | h := hm.eq_or_lt
    · simpa using hk
    · exact hK m h
  | succ k ih =>
    obtain ⟨L, f, hf, hn, hn', hL⟩ := hd.exists_replacement K n
    obtain ⟨L', f', hf', h, hL'⟩ := ih L (n + 1)
      (hn'.trans (by simpa [hK (n + 1) (by lia)] using hk)) fun m hm ↦ by
        have := hL m (by lia) (by lia)
        rw [← hd.eq_of_iso (asIso (f.f m)), hK m (by lia)]
    refine ⟨L', f ≫ f', quasiIso_comp _ _, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · obtain rfl | h' := hm.eq_or_lt
      · have := hL' n (.inl (by lia))
        rw [← hd.eq_of_iso (asIso (f'.f n)), hn]
      · exact h m h'
    · have := hL m (by lia) (by push_cast at hm; lia)
      have := hL' m (by push_cast at hm; lia)
      rw [comp_f]
      infer_instance

/-- The terms in the degrees from `a` on can be replaced by terms with `d = 0`. -/
private lemma exists_replacement_above (K : CochainComplex A ℤ) (a : ℤ) :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧ (∀ m, a ≤ m → d (L.X m) = 0) ∧
      ∀ m, m < a → IsIso (f.f m) := by
  obtain ⟨L, f, hf, hiso, hL⟩ := CochainComplex.exists_quasiIso_of_sequence (K := K)
    (fun k L ↦ ∀ m, a ≤ m → m < a + k → d (L.X m) = 0) (fun k m ↦ m ≠ a + k ∧ m ≠ a + k + 1)
    (fun m h h' ↦ by lia)
    (fun k L hL ↦ by
      obtain ⟨L', f, hf, h₀, -, h⟩ := hd.exists_replacement L (a + k)
      refine ⟨L', f, hf, fun m hm hm' ↦ ?_, fun m hm ↦ h m hm.1 hm.2⟩
      by_cases h' : m = a + k
      · rwa [h']
      · have := h m h' (by push_cast at hm'; lia)
        rw [← hd.eq_of_iso (asIso (f.f m)), hL m hm (by push_cast at hm'; lia)])
    (fun m ↦ ⟨(m - a).toNat + 1, fun k hk ↦ by lia⟩)
  refine ⟨L, f, hf, fun m hm ↦ ?_, fun m hm ↦ hiso m fun k ↦ by lia⟩
  obtain ⟨s, hs⟩ := hL m
  obtain ⟨L', hL', ⟨e⟩⟩ := hs (max s ((m - a).toNat + 1)) (le_max_left _ _)
  rw [← hd.eq_of_iso e, hL' m hm (by lia)]

/-- Let `d` satisfy the hypotheses of bounded cohomological dimension, and let `K` be a complex with
`n + d (Kⁿ) → -∞` for `n → -∞`.  Then there is a quasi-isomorphism `f : K ⟶ L` with `d (Lⁿ) = 0` for
all `n`. -/
@[stacks 07K6]
theorem exists_quasiIso_forall_eq_zero (K : CochainComplex A ℤ) (hK : TendsToNegInfty d K) :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L), QuasiIso f ∧ ∀ n : ℤ, d (L.X n) = 0 := by
  obtain ⟨a, ha⟩ := hK 0
  have hfin (n : ℤ) (hn : n ≤ a) : ((d (K.X n)).toNat : ℕ∞) = d (K.X n) := by
    obtain ⟨m, hm, -⟩ := ha n hn
    simp [hm]
  obtain ⟨K₀, f₀, hf₀, hK₀, hiso₀⟩ := hd.exists_replacement_above K (a + 1)
  obtain ⟨L, f, hf, -, hL⟩ := CochainComplex.exists_quasiIso_of_sequence (K := K₀)
    (fun k L ↦ (∀ m, a - k < m → d (L.X m) = 0) ∧ ∀ m ≤ a - k, d (L.X m) = d (K.X m))
    (fun k m ↦ m < a - k ∨ a - k + (d (K.X (a - k))).toNat < m)
    ⟨fun m hm ↦ hK₀ m (by push_cast at hm; lia), fun m hm ↦ by
      have := hiso₀ m (by push_cast at hm; lia)
      exact (hd.eq_of_iso (asIso (f₀.f m))).symm⟩
    (fun k L hL ↦ by
      obtain ⟨L', f, hf, h, hiso⟩ := hd.exists_replacement_of_le (d (K.X (a - k))).toNat L (a - k)
        (by rw [hL.2 _ le_rfl, hfin _ (by lia)]) hL.1
      refine ⟨L', f, hf, ⟨fun m hm ↦ h m (by push_cast at hm; lia), fun m hm ↦ ?_⟩, hiso⟩
      have := hiso m (.inl (by push_cast at hm; lia))
      rw [← hd.eq_of_iso (asIso (f.f m)), hL.2 m (by push_cast at hm; lia)])
    (fun m ↦ by
      obtain ⟨n₀, hn₀⟩ := hK (m - 1)
      refine ⟨(a - n₀).toNat, fun k hk ↦ .inr ?_⟩
      obtain ⟨j, hj, hj'⟩ := hn₀ (a - k) (by lia)
      rw [hj, ENat.toNat_natCast]
      lia)
  refine ⟨L, f₀ ≫ f, quasiIso_comp _ _, fun m ↦ ?_⟩
  obtain ⟨s, hs⟩ := hL m
  obtain ⟨L', hL', ⟨e⟩⟩ := hs (max s ((a - m).toNat + 1)) (le_max_left _ _)
  rw [← hd.eq_of_iso e, hL'.1 m (by lia)]

end BoundedCohomologicalDimension

end DCAG
