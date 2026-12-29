/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/Filtration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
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
public import Mathlib.Topology.Sheaves.Init

/-!
# Projective dimension along a well-ordered filtration

## Main results

* `ModuleCat.hasProjectiveDimensionLT_of_monotone_of_iSup_eq_top`: a module that is the union of
  submodules `N e`, increasing along a well-ordered set, has projective dimension `< n` if all
  quotients `N e ⧸ ⋃_{e' < e} N e'` do.

## References

* [Stacks Project, Tag 0D1U](https://stacks.math.columbia.edu/tag/0D1U)
* M. Auslander, *On the dimension of modules and algebras. III. Global dimension*, Nagoya Math. J.
  **9** (1955), 67-77.
-/

@[expose] public section

universe w v u

namespace DCAG.ProjectiveDimension.FiltrationBound

open CategoryTheory Module Submodule

variable {R : Type u} [Ring R]

section Bounds

variable {A : Type v} [AddCommGroup A] [Module R A]

/-- A projective module has projective dimension `< n + 1`. -/
private lemma hasProjectiveDimensionLT_of_projective {M : ModuleCat.{v} R} [Projective M] (n : ℕ) :
    HasProjectiveDimensionLT M (n + 1) :=
  have := projective_iff_hasProjectiveDimensionLT_one.1 ‹Projective M›
  hasProjectiveDimensionLT_of_ge M 1 (n + 1) (by lia)

/-- A module with no nonzero submodule is zero, so it has projective dimension `< n` for every
`n` — including `n = 0`. -/
private lemma hasProjectiveDimensionLT_of_top_eq_bot (h : (⊤ : Submodule R A) = ⊥) (n : ℕ) :
    HasProjectiveDimensionLT (ModuleCat.of R A) n :=
  have h0 : Limits.IsZero (ModuleCat.of R A) := ModuleCat.isZero_iff_subsingleton.2
    ((Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top h.symm))
  have := h0.hasProjectiveDimensionLT_zero
  hasProjectiveDimensionLT_of_ge _ 0 n (by lia)

end Bounds

section Graded

variable {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Membership in `p.submoduleOf q`, unfolded: the side condition `grMap` asks of an inclusion. -/
private lemma subtype_mem_of_mem_submoduleOf {p q : Submodule R A} :
    ∀ x ∈ p.submoduleOf q, q.subtype x ∈ p := fun _ hx => hx

/-- The side condition `grMap` asks of `f`, read off from `f` mapping `a` onto `b`. -/
private lemma mem_of_map_eq {f : A →ₗ[R] B} {a : Submodule R A} {b : Submodule R B}
    (hb : a.map f = b) : ∀ x ∈ a, f x ∈ b := fun _ hx => hb ▸ Submodule.mem_map_of_mem hx

/-- The map `a₁ / a₂ → b₁ / b₂` on graded pieces induced by a linear map `f` mapping `a₁` into
`b₁` and `a₂` into `b₂`. -/
private noncomputable def grMap (f : A →ₗ[R] B) {a₁ a₂ : Submodule R A} {b₁ b₂ : Submodule R B}
    (h₁ : ∀ x ∈ a₁, f x ∈ b₁) (h₂ : ∀ x ∈ a₂, f x ∈ b₂) :
    (↥a₁ ⧸ a₂.submoduleOf a₁) →ₗ[R] (↥b₁ ⧸ b₂.submoduleOf b₁) :=
  Submodule.mapQ _ _ (f.restrict h₁) (fun x hx => h₂ x.1 hx)

private lemma grMap_mk (f : A →ₗ[R] B) {a₁ a₂ : Submodule R A} {b₁ b₂ : Submodule R B}
    (h₁ : ∀ x ∈ a₁, f x ∈ b₁) (h₂ : ∀ x ∈ a₂, f x ∈ b₂) (x : ↥a₁) :
    grMap f h₁ h₂ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x, h₁ x x.2⟩ := rfl

/-- `grMap f` is surjective as soon as `f` carries `a₁` onto `b₁`. -/
private lemma grMap_surjective (f : A →ₗ[R] B) {a₁ a₂ : Submodule R A} {b₁ b₂ : Submodule R B}
    (h₁ : ∀ x ∈ a₁, f x ∈ b₁) (h₂ : ∀ x ∈ a₂, f x ∈ b₂) (hb₁ : a₁.map f = b₁) :
    Function.Surjective (grMap f h₁ h₂) := by
  intro q
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨z, hz, hfz⟩ := show (y : B) ∈ a₁.map f from hb₁ ▸ y.2
  refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
  rw [grMap_mk, Submodule.mkQ_apply]
  exact congrArg _ (Subtype.ext hfz)

/-- `grMap f` is injective as soon as `f` reflects `a₂` out of `b₂` on `a₁`; injectivity of `f`
itself is not needed. -/
private lemma grMap_injective (f : A →ₗ[R] B) {a₁ a₂ : Submodule R A} {b₁ b₂ : Submodule R B}
    (h₁ : ∀ x ∈ a₁, f x ∈ b₁) (h₂ : ∀ x ∈ a₂, f x ∈ b₂)
    (hinj : ∀ x ∈ a₁, f x ∈ b₂ → x ∈ a₂) : Function.Injective (grMap f h₁ h₂) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, grMap_mk, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hinj _ x.2 hq

/-- The graded pieces of `Ker f` are exactly the kernel of the map on graded pieces induced by
`f`: an `x ∈ a₁` with `f x ∈ b₂ = f(a₂)` differs from an element of `a₂` by an element of
`a₁ ∩ Ker f`. -/
private lemma grMap_ker_subtype_exact (f : A →ₗ[R] B) {a₁ a₂ : Submodule R A} (h21 : a₂ ≤ a₁)
    {b₁ b₂ : Submodule R B} (h₁ : ∀ x ∈ a₁, f x ∈ b₁) (h₂ : ∀ x ∈ a₂, f x ∈ b₂)
    (hb₂ : a₂.map f = b₂) :
    Function.Exact (grMap (LinearMap.ker f).subtype
        (subtype_mem_of_mem_submoduleOf (p := a₁)) (subtype_mem_of_mem_submoduleOf (p := a₂)))
      (grMap f h₁ h₂) := by
  refine fun q => ⟨fun hq => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [Submodule.mkQ_apply, grMap_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨z, hz, hfz⟩ := show f (x : A) ∈ a₂.map f from hb₂ ▸ hq
    have hker : (x : A) - z ∈ LinearMap.ker f := by simp [LinearMap.mem_ker, hfz]
    refine ⟨Submodule.Quotient.mk ⟨⟨(x : A) - z, hker⟩, sub_mem x.2 (h21 hz)⟩, ?_⟩
    rw [grMap_mk, Submodule.mkQ_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    change ((x : A) - z) - (x : A) ∈ a₂
    simpa using neg_mem hz
  · rintro ⟨p, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ p
    rw [Submodule.mkQ_apply, grMap_mk, grMap_mk]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change f ((y : ↥(LinearMap.ker f)) : A) ∈ b₂
    rw [LinearMap.mem_ker.1 y.1.2]
    exact zero_mem _

/-- The graded pieces of the filtration induced on `Ker f` by a pair of nested submodules
`a₂ ≤ a₁` of the source of `f`: they sit in a short exact sequence with the graded piece
`a₁ / a₂` and the graded piece `f(a₁) / f(a₂)` of the image. -/
private lemma hasProjectiveDimensionLT_gradedKer (f : A →ₗ[R] B) {a₁ a₂ : Submodule R A}
    (h21 : a₂ ≤ a₁) {b₁ b₂ : Submodule R B} (hb₁ : a₁.map f = b₁) (hb₂ : a₂.map f = b₂) (m : ℕ)
    (H₂ : HasProjectiveDimensionLT (ModuleCat.of R (↥a₁ ⧸ a₂.submoduleOf a₁)) m)
    (H₃ : HasProjectiveDimensionLT (ModuleCat.of R (↥b₁ ⧸ b₂.submoduleOf b₁)) (m + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of R (↥(a₁.submoduleOf (LinearMap.ker f)) ⧸
      (a₂.submoduleOf (LinearMap.ker f)).submoduleOf (a₁.submoduleOf (LinearMap.ker f)))) m := by
  have hexact := grMap_ker_subtype_exact f h21 (mem_of_map_eq hb₁) (mem_of_map_eq hb₂) hb₂
  let S : ShortComplex (ModuleCat.{v} R) :=
    { X₁ := ModuleCat.of R (↥(a₁.submoduleOf (LinearMap.ker f)) ⧸
        (a₂.submoduleOf (LinearMap.ker f)).submoduleOf (a₁.submoduleOf (LinearMap.ker f)))
      X₂ := ModuleCat.of R (↥a₁ ⧸ a₂.submoduleOf a₁)
      X₃ := ModuleCat.of R (↥b₁ ⧸ b₂.submoduleOf b₁)
      f := ModuleCat.ofHom (grMap (LinearMap.ker f).subtype
        (subtype_mem_of_mem_submoduleOf (p := a₁)) (subtype_mem_of_mem_submoduleOf (p := a₂)))
      g := ModuleCat.ofHom (grMap f (mem_of_map_eq hb₁) (mem_of_map_eq hb₂))
      zero := by
        ext x
        simpa using hexact.apply_apply_eq_zero (Submodule.Quotient.mk x) }
  refine (ModuleCat.shortComplex_shortExact S hexact ?_ ?_).hasProjectiveDimensionLT_X₁ m H₂ H₃
  · exact grMap_injective _ (subtype_mem_of_mem_submoduleOf (p := a₁))
      (subtype_mem_of_mem_submoduleOf (p := a₂)) fun _ _ h => h
  · exact grMap_surjective f (mem_of_map_eq hb₁) (mem_of_map_eq hb₂) hb₁

end Graded

section Chain

variable {E : Type w} [LinearOrder E] {A : Type v} [AddCommGroup A] [Module R A]

private lemma biSup_lt_eq_iSup_subtype (N : E → Submodule R A) (e : E) :
    (⨆ e' < e, N e') = ⨆ i : {e' : E // e' < e}, N i.1 :=
  le_antisymm (iSup₂_le fun e' he' => le_iSup (fun i : {e' : E // e' < e} => N i.1) ⟨e', he'⟩)
    (iSup_le fun i => le_iSup₂_of_le i.1 i.2 le_rfl)

/-- An element of `⨆ e' < e, N e'`, for a chain `N`, lies in a single `N e'` with `e' < e` —
unless it is zero and no index is `< e`. -/
private lemma mem_biSup_lt {N : E → Submodule R A} (hN : Monotone N) {e : E} {x : A}
    (hx : x ∈ ⨆ e' < e, N e') : x = 0 ∨ ∃ e' < e, x ∈ N e' := by
  rw [biSup_lt_eq_iSup_subtype] at hx
  rcases isEmpty_or_nonempty {e' : E // e' < e} with h | h
  · left
    rw [iSup_of_empty, Submodule.mem_bot] at hx
    exact hx
  · right
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _
      (Monotone.directed_le (f := fun i : {e' : E // e' < e} => N i.1)
        (fun a c hac => hN hac))).1 hx
    exact ⟨i.1, i.2, hi⟩

private lemma submoduleOf_biSup_lt {N : E → Submodule R A} (hN : Monotone N)
    (q : Submodule R A) (e : E) :
    (⨆ e' < e, N e').submoduleOf q = ⨆ e' < e, (N e').submoduleOf q := by
  refine le_antisymm (fun x hx => ?_)
    (iSup₂_le fun e' he' => Submodule.comap_mono (le_iSup₂_of_le e' he' le_rfl))
  rcases mem_biSup_lt hN (show (x : A) ∈ ⨆ e' < e, N e' from hx) with h | ⟨e', he', hmem⟩
  · rw [show x = 0 from Subtype.ext h]
    exact zero_mem _
  · exact Submodule.mem_iSup_of_mem e' (Submodule.mem_iSup_of_mem he' hmem)

private lemma exists_mem_of_iSup_eq_top [Nonempty E] {N : E → Submodule R A} (hN : Monotone N)
    (htop : ⨆ e, N e = ⊤) (x : A) : ∃ e, x ∈ N e :=
  (Submodule.mem_iSup_of_directed N hN.directed_le).1 (htop ▸ Submodule.mem_top)

private lemma submoduleOf_iSup_eq_top [Nonempty E] {N : E → Submodule R A} (hN : Monotone N)
    (htop : ⨆ e, N e = ⊤) (q : Submodule R A) :
    (⨆ e, (N e).submoduleOf q) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨e, he⟩ := exists_mem_of_iSup_eq_top hN htop (x : A)
  exact Submodule.mem_iSup_of_mem e he

end Chain

section Filtration

variable {α : Type*} [CompleteLattice α] {E : Type w} [LT E] [WellFoundedLT E]

/-- **Transfinite induction along a filtration.** An element `p` of a complete lattice which
absorbs every `N e` modulo the earlier stages of the filtration lies above the whole of
`⨆ e, N e`. Only well-foundedness of `<` on the index is used: `N` need not be monotone, and the
order on the index need not be linear. -/
private lemma iSup_le_of_le_biSup_lt_sup {N : E → α} {p : α}
    (h : ∀ e, N e ≤ (⨆ e' < e, N e') ⊔ p) : ⨆ e, N e ≤ p := by
  refine iSup_le fun e => ?_
  induction e using WellFoundedLT.induction with
  | _ e ih => exact (h e).trans (sup_le (iSup₂_le fun e' he' => ih e' he') le_rfl)

end Filtration

section FreeGraded

variable {E : Type w} {F : Type v} [AddCommGroup F] [Module R F]
    {A : Type v} [AddCommGroup A] [Module R A]

private lemma span_image_iUnion {ι : Type*} (b : ι → F) (S : E → Set ι) :
    Submodule.span R (b '' ⋃ e, S e) = ⨆ e, Submodule.span R (b '' S e) := by
  simp only [Set.image_iUnion, Submodule.span_iUnion]

private lemma span_image_biUnion_lt [LT E] {ι : Type*} (b : ι → F) (S : E → Set ι) (e : E) :
    Submodule.span R (b '' ⋃ e' < e, S e') = ⨆ e' < e, Submodule.span R (b '' S e') := by
  simp only [Set.image_iUnion, Submodule.span_iUnion]

/-- A family of subsets of the index type covering it spans the whole free module. -/
private lemma iSup_span_image_eq_top {ι : Type*} (b : Module.Basis ι R F) (S : E → Set ι)
    (hS : ⋃ e, S e = Set.univ) : (⨆ e, Submodule.span R (b '' S e)) = ⊤ := by
  rw [← span_image_iUnion, hS, Set.image_univ, b.span_eq]

/-- A linear map `π` with `π (b a) = a` carries the span of the basis vectors indexed by a set `s`
onto the span of `s`. -/
private lemma map_span_image {b : A → F} (π : F →ₗ[R] A) (hπ : ∀ a, π (b a) = a) (s : Set A) :
    Submodule.map π (Submodule.span R (b '' s)) = Submodule.span R s := by
  rw [Submodule.map_span, Set.image_image]
  simp [hπ]

/-- A quotient of a projective module admitting a retraction of the projection is projective. -/
private lemma projective_quotient_of_retraction {a c : Submodule R F}
    [Module.Projective R ↥a] (ρ : F →ₗ[R] F) (hρa : ∀ x ∈ a, ρ x ∈ a)
    (hρc : ∀ x ∈ c, ρ x = 0) (hρid : ∀ x ∈ a, x - ρ x ∈ c) :
    Module.Projective R (↥a ⧸ c.submoduleOf a) := by
  have hker : c.submoduleOf a ≤ LinearMap.ker (ρ.restrict hρa) := by
    intro x hx
    exact LinearMap.mem_ker.2 (Subtype.ext (hρc _ hx))
  refine Module.Projective.of_split (Submodule.liftQ _ (ρ.restrict hρa) hker)
    (c.submoduleOf a).mkQ (LinearMap.ext fun q => ?_)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.liftQ_apply, LinearMap.id_coe, id_eq]
  refine (Submodule.Quotient.eq _).2 ?_
  change ρ (x : F) - (x : F) ∈ c
  simpa using neg_mem (hρid _ x.2)

/-- For a basis `b` and subsets `s`, `t` of the index type, the quotient of the span of the basis
vectors indexed by `s` by the span of those indexed by `t` is projective: it is free on `s \ t`. -/
private lemma projective_quotient_span_image {ι : Type*} (b : Module.Basis ι R F) (s t : Set ι) :
    Module.Projective R (↥(Submodule.span R (b '' s)) ⧸
      (Submodule.span R (b '' t)).submoduleOf (Submodule.span R (b '' s))) := by
  classical
  have : Module.Projective R ↥(Submodule.span R (b '' s)) := by
    have hli : LinearIndependent R (fun i : ↥s => b i.1) :=
      b.linearIndependent.comp _ Subtype.val_injective
    rw [Set.image_eq_range]
    exact Module.Projective.of_basis (Module.Basis.span hli)
  have key {u : Set ι} {p : Submodule R F} (g : F →ₗ[R] F) (h : ∀ i ∈ u, g (b i) ∈ p) :
      ∀ x ∈ Submodule.span R (b '' u), g x ∈ p := fun x hx =>
    Submodule.map_span_le _ _ _ |>.2 (by rintro _ ⟨i, hi, rfl⟩; exact h i hi) ⟨x, hx, rfl⟩
  refine projective_quotient_of_retraction (b.constr ℕ fun i => if i ∈ t then 0 else b i)
    (fun x hx => key _ (fun i hi => ?_) x hx) (fun x hx => key (p := ⊥) _ (fun i hi => ?_) x hx)
    (fun x hx => ?_)
  · by_cases h : i ∈ t
    · simp [b.constr_basis, h]
    · simpa [b.constr_basis, h] using Submodule.subset_span (Set.mem_image_of_mem _ hi)
  · simp [b.constr_basis, hi]
  · refine key (LinearMap.id - b.constr ℕ fun i => if i ∈ t then 0 else b i) (fun i hi => ?_) x hx
    by_cases h : i ∈ t
    · simpa [b.constr_basis, h] using Submodule.subset_span (Set.mem_image_of_mem _ h)
    · simp [b.constr_basis, h]

/-- The graded pieces of the filtration of a free module by the spans of the basis vectors indexed
by a monotone family of subsets of the index type are projective. -/
private lemma projective_gradedPiece_span_image [LinearOrder E] {ι : Type*}
    (b : Module.Basis ι R F) (S : E → Set ι) (e : E) :
    Module.Projective R (↥(Submodule.span R (b '' S e)) ⧸
      (⨆ e' < e, Submodule.span R (b '' S e')).submoduleOf (Submodule.span R (b '' S e))) := by
  rw [← span_image_biUnion_lt]
  exact projective_quotient_span_image b (S e) _

end FreeGraded

section Projective

variable {E : Type w} [LinearOrder E] [WellFoundedLT E] {A : Type v} [AddCommGroup A] [Module R A]

omit [WellFoundedLT E] in
/-- A family of maps `τ e` landing in `N e` and injective modulo `⨆ e' < e, N e'` induces an
injective map out of the direct sum: in a nonzero element the component at the largest index of
the support survives, all the others lying in earlier stages of the filtration. -/
private lemma injective_toModule_of_mem_biSup_lt {P : E → Type v} [∀ e, AddCommGroup (P e)]
    [∀ e, Module R (P e)] {N : E → Submodule R A} (τ : ∀ e, P e →ₗ[R] A)
    (hmem : ∀ e (p : P e), τ e p ∈ N e)
    (hinj : ∀ e (p : P e), τ e p ∈ ⨆ e' < e, N e' → p = 0) :
    Function.Injective (DirectSum.toModule R E A τ) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  by_contra hx0
  have hs : x.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa [DFinsupp.support_eq_empty] using hx0
  set em := x.support.max' hs with hem
  have hemmem : em ∈ x.support := x.support.max'_mem hs
  have hsum : ∑ e ∈ x.support, τ e (x e) = 0 := by
    rw [← hx]
    conv_rhs => rw [← DFinsupp.sum_single (f := x)]
    rw [DFinsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun e _ => (DirectSum.toModule_lof R e (x e)).symm
  refine DFinsupp.mem_support_iff.1 hemmem (hinj em (x em) ?_)
  have hneg : τ em (x em) = -∑ e ∈ x.support.erase em, τ e (x e) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, Finset.sum_erase_add _ _ hemmem]
    exact hsum
  rw [hneg]
  refine neg_mem (Submodule.sum_mem _ fun e he => ?_)
  have hlt : e < em := lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase he))
    (Finset.ne_of_mem_erase he)
  exact Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem hlt (hmem e (x e)))

/-- **Auslander, base case.** A module which is the union of a family of submodules indexed by a
well-ordered type whose graded pieces are all projective is projective: the sections of the
projections assemble into an isomorphism from the direct sum of the graded pieces. Monotonicity of
the family is not needed, the graded piece at `e` being read as a quotient of `N e` by the part of
`⨆ e' < e, N e'` that lies in it. -/
private lemma projective_of_iSup_eq_top {N : E → Submodule R A}
    (htop : ⨆ e, N e = ⊤)
    (hproj : ∀ e, Module.Projective R (↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e))) :
    Module.Projective R A := by
  have hex : ∀ e, ∃ σ : (↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e)) →ₗ[R] ↥(N e),
      ((⨆ e' < e, N e').submoduleOf (N e)).mkQ ∘ₗ σ = LinearMap.id := fun e =>
    have := hproj e
    Module.projective_lifting_property _ LinearMap.id (Submodule.mkQ_surjective _)
  choose σ hσ using hex
  let τ : (e : E) → (↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e)) →ₗ[R] A :=
    fun e => (N e).subtype ∘ₗ σ e
  have hmkσ : ∀ (e : E) (q : ↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e)),
      ((⨆ e' < e, N e').submoduleOf (N e)).mkQ (σ e q) = q :=
    fun e q => by simpa using LinearMap.congr_fun (hσ e) q
  have hψlof : ∀ (e : E) (q : ↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e)),
      DirectSum.toModule R E A τ (DirectSum.lof R E _ e q) = τ e q := fun e q =>
    DirectSum.toModule_lof (M := fun e => ↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e)) R e q
  have hinj : Function.Injective (DirectSum.toModule R E A τ) :=
    injective_toModule_of_mem_biSup_lt τ (fun e q => (σ e q).2) fun e q hq => by
      rw [← hmkσ e q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hq
  have hsurj : Function.Surjective (DirectSum.toModule R E A τ) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← htop]
    refine iSup_le_of_le_biSup_lt_sup fun e x hx => ?_
    have h1 : x - (σ e (Submodule.Quotient.mk ⟨x, hx⟩) : A) ∈ ⨆ e' < e, N e' := by
      have h0 : (⟨x, hx⟩ : ↥(N e)) - σ e (Submodule.Quotient.mk ⟨x, hx⟩) ∈
          (⨆ e' < e, N e').submoduleOf (N e) := by
        rw [← Submodule.Quotient.eq]
        exact (hmkσ e _).symm
      simpa [Submodule.submoduleOf] using h0
    have h2 : (σ e (Submodule.Quotient.mk ⟨x, hx⟩) : A) ∈
        LinearMap.range (DirectSum.toModule R E A τ) := ⟨DirectSum.lof R E _ e _, hψlof e _⟩
    simpa using add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have : ∀ e, Module.Projective R (↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e)) := hproj
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)

end Projective

section Main

variable [Small.{v} R] {E : Type w} [LinearOrder E] [WellFoundedLT E] [Nonempty E]

/-- **Auslander's theorem**, in the form the induction needs: the ambient module is an arbitrary
`R`-module in `Type v`, and the index type is fixed. -/
private theorem hasProjectiveDimensionLT_of_monotone :
    ∀ (n : ℕ) (A : Type v) [AddCommGroup A] [Module R A] (N : E → Submodule R A),
      Monotone N → (⨆ e, N e = ⊤) →
      (∀ e, HasProjectiveDimensionLT
        (ModuleCat.of R (↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e))) n) →
      HasProjectiveDimensionLT (ModuleCat.of R A) n := by
  intro n
  induction n with
  | zero =>
    intro A _ _ N _hN htop hgr
    refine hasProjectiveDimensionLT_of_top_eq_bot (le_bot_iff.1 ?_) 0
    rw [← htop]
    refine iSup_le_of_le_biSup_lt_sup fun e => le_sup_of_le_left ?_
    have h2 := hgr e
    rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton,
      Submodule.Quotient.subsingleton_iff] at h2
    simpa only [Submodule.submoduleOf, Submodule.comap_subtype_eq_top] using h2
  | succ n ih =>
    obtain _ | m := n
    · intro A _ _ N _hN htop hgr
      have : Module.Projective R A := projective_of_iSup_eq_top htop fun e =>
        (IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 (hgr e))
      infer_instance
    · intro A _ _ N hN htop hgr
      let b : Module.Basis A R (A →₀ Shrink.{v} R) :=
        ⟨Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{v} R R)⟩
      let π : (A →₀ Shrink.{v} R) →ₗ[R] A := b.constr ℕ id
      have hπb : ∀ a : A, π (b a) = a := fun a => b.constr_basis ℕ id a
      have hFmono : Monotone (fun e => Submodule.span R (b '' (N e : Set A))) :=
        fun _ _ h => Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 (hN h)))
      have hFtop := iSup_span_image_eq_top b (fun e => (N e : Set A))
        (Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 (exists_mem_of_iSup_eq_top hN htop a))
      have : Module.Projective R (A →₀ Shrink.{v} R) := Module.Projective.of_basis b
      have hK : HasProjectiveDimensionLT (ModuleCat.of R ↥(LinearMap.ker π)) (m + 1) := by
        refine ih ↥(LinearMap.ker π)
          (fun e => (Submodule.span R (b '' (N e : Set A))).submoduleOf (LinearMap.ker π))
          (fun _ _ h => Submodule.comap_mono (hFmono h))
          (submoduleOf_iSup_eq_top hFmono hFtop _) fun e => ?_
        rw [← submoduleOf_biSup_lt hFmono (LinearMap.ker π) e]
        refine hasProjectiveDimensionLT_gradedKer π (iSup₂_le fun e' he' => hFmono he'.le)
          ((map_span_image π hπb _).trans (N e).span_eq) ?_ (m + 1) ?_ (hgr e)
        · rw [← span_image_biUnion_lt, map_span_image π hπb]
          simp only [Submodule.span_iUnion, Submodule.span_eq]
        · have := projective_gradedPiece_span_image b (fun e => (N e : Set A)) e
          exact hasProjectiveDimensionLT_of_projective m
      exact (LinearMap.shortExact_shortComplexKer
        (fun a => ⟨b a, hπb a⟩)).hasProjectiveDimensionLT_X₃ (m + 1) hK
          (hasProjectiveDimensionLT_of_projective (m + 1))

end Main

open CategoryTheory in
/-- **Stacks 0D1U.** Let `R` be a ring and let `M` be an `R`-module which is the union
`⨆ e, N e = ⊤` of a monotone family of submodules `N` indexed by a well-ordered type `E`. If each
graded piece `N e ⧸ ⨆ e' < e, N e'` has projective dimension `< n`, then so does `M`. -/
@[stacks 0D1U "Indexed by `HasProjectiveDimensionLT _ n`, so that the source's `≤ n` is the case
`n + 1`; the source's well-ordered family of submodules is a `Monotone` family over a type with
`[LinearOrder E] [WellFoundedLT E]`, its union is `⨆ e, N e = ⊤`, and the graded piece at `e` is
`↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e)`."]
public theorem _root_.ModuleCat.hasProjectiveDimensionLT_of_monotone_of_iSup_eq_top {R : Type u}
    [Ring R]
    [Small.{v} R] {M : ModuleCat.{v} R} {E : Type w} [LinearOrder E] [WellFoundedLT E]
    (N : E → Submodule R M) (hN : Monotone N) (hNtop : ⨆ e, N e = ⊤) (n : ℕ)
    (hquot : ∀ e, HasProjectiveDimensionLT
      (ModuleCat.of R (↥(N e) ⧸ (⨆ e' < e, N e').submoduleOf (N e))) n) :
    HasProjectiveDimensionLT M n := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact hasProjectiveDimensionLT_of_top_eq_bot (by rw [← hNtop, iSup_of_empty]) n
  · exact hasProjectiveDimensionLT_of_monotone n ↥M N hN hNtop hquot

end DCAG.ProjectiveDimension.FiltrationBound

@[expose] public section

end
