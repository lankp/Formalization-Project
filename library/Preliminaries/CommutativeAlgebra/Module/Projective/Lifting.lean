/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Projective/Lifting.lean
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
public import Mathlib.RingTheory.Radical.NatInt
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
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.TotallySplit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lifting projective modules along nilpotent ideals

## Main results

* `Module.exists_projective_quotient_smul_top_linearEquiv_of_isNilpotent`: let `I` be a nilpotent
  two-sided ideal of a ring `R`. Every projective `R ⧸ I`-module is `P ⧸ IP` for a projective
  `R`-module `P`.

## References

* [Stacks Project, Tag 07LV](https://stacks.math.columbia.edu/tag/07LV)
-/

@[expose] public section

universe u v

section Reduction

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {P : Type*} [AddCommGroup P] [Module R P]

omit [I.IsTwoSided] in
private theorem map_smul_top_le (f : M →ₗ[R] N) :
    Submodule.map f (I • (⊤ : Submodule R M)) ≤ I • (⊤ : Submodule R N) := by
  rw [Submodule.map_smul'']
  exact smul_mono_right _ le_top

/-- The `R ⧸ I`-linear map `M ⧸ IM → N ⧸ IN` induced by an `R`-linear map `M → N`, for a two-sided
ideal `I`. -/
private def reduceModIdeal (f : M →ₗ[R] N) :
    (M ⧸ I • (⊤ : Submodule R M)) →ₗ[R ⧸ I] N ⧸ I • (⊤ : Submodule R N) where
  toFun := Submodule.mapQ _ _ f (Submodule.map_le_iff_le_comap.mp (map_smul_top_le f))
  map_add' := map_add _
  map_smul' c x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact (Submodule.mapQ _ _ f (Submodule.map_le_iff_le_comap.mp (map_smul_top_le f))).map_smul r x

private theorem reduceModIdeal_mk (f : M →ₗ[R] N) (x : M) :
    reduceModIdeal (I := I) f (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (f x) : N ⧸ I • (⊤ : Submodule R N)) := rfl

private theorem reduceModIdeal_id :
    reduceModIdeal (I := I) (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

private theorem reduceModIdeal_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    reduceModIdeal (I := I) (g ∘ₗ f) = reduceModIdeal g ∘ₗ reduceModIdeal f := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

private theorem reduceModIdeal_add (f g : M →ₗ[R] N) :
    reduceModIdeal (I := I) (f + g) = reduceModIdeal f + reduceModIdeal g := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Reduction modulo `I` as a ring homomorphism `End_R(M) → End_{R ⧸ I}(M/IM)`. -/
private def reduceEndHom (I : Ideal R) [I.IsTwoSided] (M : Type*) [AddCommGroup M] [Module R M] :
    Module.End R M →+* Module.End (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) where
  toFun f := reduceModIdeal f
  map_one' := reduceModIdeal_id
  map_mul' f g := reduceModIdeal_comp f g
  map_zero' := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  map_add' f g := reduceModIdeal_add f g

private theorem reduceEndHom_apply (f : Module.End R M) :
    reduceEndHom I M f = reduceModIdeal f := rfl

end Reduction

section Nilpotent

variable {R : Type*} [Ring R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

/-- An endomorphism with image inside `I • ⊤` has `k`-th power with image inside `I ^ k • ⊤`. -/
private theorem range_pow_le (φ : Module.End R M)
    (h : LinearMap.range φ ≤ I • (⊤ : Submodule R M)) (k : ℕ) :
    LinearMap.range (φ ^ k) ≤ I ^ k • (⊤ : Submodule R M) := by
  induction k with
  | zero => rw [pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact le_top
  | succ k ih =>
    have hcomp : φ ^ (k + 1) = φ ∘ₗ (φ ^ k) := by rw [pow_succ']; rfl
    rw [hcomp, LinearMap.range_comp]
    calc Submodule.map φ (LinearMap.range (φ ^ k))
        ≤ Submodule.map φ (I ^ k • (⊤ : Submodule R M)) := Submodule.map_mono ih
      _ = I ^ k • Submodule.map φ ⊤ := Submodule.map_smul'' _ _ _
      _ = I ^ k • LinearMap.range φ := by rw [Submodule.map_top]
      _ ≤ I ^ k • (I • (⊤ : Submodule R M)) := smul_mono_right _ h
      _ = (I ^ k * I) • (⊤ : Submodule R M) := (Submodule.smul_assoc _ _ _).symm
      _ = I ^ (k + 1) • (⊤ : Submodule R M) := rfl

/-- An endomorphism with image inside `I • ⊤` is nilpotent when `I ^ n = 0`. -/
private theorem isNilpotent_of_range_le {n : ℕ} (hn : I ^ n = ⊥) (φ : Module.End R M)
    (h : LinearMap.range φ ≤ I • (⊤ : Submodule R M)) : IsNilpotent φ := by
  refine ⟨n, LinearMap.range_eq_bot.mp (le_bot_iff.mp ?_)⟩
  simpa [hn] using range_pow_le φ h n

end Nilpotent

section Lifting

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
  {F : Type*} [AddCommGroup F] [Module R F]

/-- Every endomorphism of `F/IF` is the reduction of an endomorphism of `F`, when `F` is
projective. -/
private theorem reduceEndHom_surjective [Module.Projective R F] :
    Function.Surjective (reduceEndHom I F) := by
  intro e
  let g : F →ₗ[R] (F ⧸ I • (⊤ : Submodule R F)) :=
    { toFun := fun x ↦ e (Submodule.Quotient.mk x)
      map_add' := fun x y ↦ map_add e (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
      map_smul' := fun r x ↦ e.map_smul (Ideal.Quotient.mk I r) (Submodule.Quotient.mk x) }
  obtain ⟨p, hp⟩ :=
    Module.projective_lifting_property (Submodule.mkQ _) g (Submodule.mkQ_surjective _)
  refine ⟨p, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact DFunLike.congr_fun hp y

/-- Let `F` be projective and let every endomorphism of `F` with image in `IF` be nilpotent. Then
every idempotent endomorphism of `F ⧸ IF` comes from an idempotent endomorphism of `F`. -/
private theorem exists_isIdempotentElem_reduceEndHom_eq [Module.Projective R F]
    (hnil : ∀ φ : Module.End R F, LinearMap.range φ ≤ I • (⊤ : Submodule R F) → IsNilpotent φ)
    {e : Module.End (R ⧸ I) (F ⧸ I • (⊤ : Submodule R F))} (he : IsIdempotentElem e) :
    ∃ p : Module.End R F, IsIdempotentElem p ∧ reduceEndHom I F p = e := by
  refine exists_isIdempotentElem_eq_of_ker_isNilpotent (reduceEndHom I F) (fun φ hφ ↦ ?_) e
    (reduceEndHom_surjective e) he
  refine hnil φ ?_
  rintro y ⟨x, rfl⟩
  refine (Submodule.Quotient.mk_eq_zero _).mp ?_
  have h0 : reduceModIdeal (I := I) φ = 0 := RingHom.mem_ker.mp hφ
  exact (reduceModIdeal_mk (I := I) φ x).symm.trans (LinearMap.congr_fun h0 _)

end Lifting

section Summand

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
  {F : Type*} [AddCommGroup F] [Module R F] {Q : Type*} [AddCommGroup Q] [Module (R ⧸ I) Q]

/-- The retraction onto the image of an idempotent endomorphism splits the inclusion. -/
private theorem rangeRestrict_comp_subtype_of_isIdempotentElem {p : Module.End R F}
    (hp : IsIdempotentElem p) :
    p.rangeRestrict ∘ₗ (LinearMap.range p).subtype = LinearMap.id :=
  LinearMap.ext fun x ↦
    Subtype.ext ((LinearMap.IsIdempotentElem.isProj_range p hp).map_id x.1 x.2)

/-- The image of an idempotent endomorphism of a projective module is projective. -/
private theorem projective_range_of_isIdempotentElem [Module.Projective R F]
    {p : Module.End R F} (hp : IsIdempotentElem p) :
    Module.Projective R (LinearMap.range p) :=
  Module.Projective.of_split (LinearMap.range p).subtype p.rangeRestrict
    (rangeRestrict_comp_subtype_of_isIdempotentElem hp)

/-- Let `p` be an idempotent endomorphism of `F` whose reduction is `s ∘ π` for maps
`π : F ⧸ IF → Q` and `s : Q → F ⧸ IF` with `π ∘ s = id`. Then `im p ⧸ I (im p) ≃ Q`. -/
private noncomputable def rangeQuotEquivOfSplit {p : Module.End R F} (hp : IsIdempotentElem p)
    (s : Q →ₗ[R ⧸ I] F ⧸ I • (⊤ : Submodule R F))
    (π : (F ⧸ I • (⊤ : Submodule R F)) →ₗ[R ⧸ I] Q) (hsπ : π ∘ₗ s = LinearMap.id)
    (hps : s ∘ₗ π = reduceEndHom I F p) :
    (LinearMap.range p ⧸ I • (⊤ : Submodule R (LinearMap.range p))) ≃ₗ[R ⧸ I] Q := by
  have hρι := rangeRestrict_comp_subtype_of_isIdempotentElem hp
  have hιρ : (LinearMap.range p).subtype ∘ₗ p.rangeRestrict = p := rfl
  have key : ∀ x, reduceModIdeal (LinearMap.range p).subtype (reduceModIdeal p.rangeRestrict x) =
      s (π x) := fun x ↦ LinearMap.congr_fun
    (((reduceModIdeal_comp (I := I) _ _).symm.trans (by rw [hιρ, reduceEndHom_apply])).trans
      hps.symm) x
  have key' : ∀ x, reduceModIdeal p.rangeRestrict
      (reduceModIdeal (I := I) (LinearMap.range p).subtype x) = x := fun x ↦
    LinearMap.congr_fun (((reduceModIdeal_comp (I := I) _ _).symm.trans
      (by rw [hρι, reduceModIdeal_id])) : _ = LinearMap.id) x
  have hsπ' : ∀ q, π (s q) = q := LinearMap.congr_fun hsπ
  refine LinearEquiv.ofLinearMap (π ∘ₗ reduceModIdeal (LinearMap.range p).subtype)
    (reduceModIdeal p.rangeRestrict ∘ₗ s) (LinearMap.ext fun q ↦ ?_) (LinearMap.ext fun y ↦ ?_)
  · change π (reduceModIdeal _ (reduceModIdeal _ (s q))) = q
    rw [key, hsπ', hsπ']
  · change reduceModIdeal _ (s (π (reduceModIdeal _ y))) = y
    rw [← key, key', key']

end Summand

/-! ## The lifting argument -/

section Construction

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
  {Q : Type*} [AddCommGroup Q] [Module (R ⧸ I) Q]

/-- A family `s : ι → Q` that generates the `R ⧸ I`-module `Q` gives a surjection
`R^(ι) ⧸ I R^(ι) → Q`. -/
private theorem exists_surjective_of_span {ι : Type*} (s : ι → Q)
    (hs : Submodule.span (R ⧸ I) (Set.range s) = ⊤) :
    ∃ π : ((ι →₀ R) ⧸ I • (⊤ : Submodule R (ι →₀ R))) →ₗ[R ⧸ I] Q, Function.Surjective π := by
  let _ : Module R Q := Module.compHom Q (Ideal.Quotient.mk I)
  have hQ : ∀ (r : R) (q : Q), Ideal.Quotient.mk I r • q = r • q := fun _ _ ↦ rfl
  let π₀ : (ι →₀ R) →ₗ[R] Q := Finsupp.linearCombination R s
  have hker : I • (⊤ : Submodule R (ι →₀ R)) ≤ LinearMap.ker π₀ := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_)
      (fun a b ha hb ↦ (LinearMap.ker π₀).add_mem ha hb)
    simp only [LinearMap.mem_ker, map_smul]
    rw [← hQ, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]
  let π : ((ι →₀ R) ⧸ I • (⊤ : Submodule R (ι →₀ R))) →ₗ[R ⧸ I] Q :=
    { toFun := Submodule.liftQ _ π₀ hker
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact (Submodule.liftQ _ π₀ hker).map_smul r x }
  refine ⟨π, LinearMap.range_eq_top.mp (top_le_iff.mp (hs ▸ Submodule.span_le.mpr ?_))⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨Submodule.Quotient.mk (Finsupp.single i 1), by simp [π, π₀]⟩

/-- Let `F` be projective and let every endomorphism of `F` with image in `IF` be nilpotent. For a
surjection of `F ⧸ IF` onto a projective `R ⧸ I`-module `Q` there is an idempotent endomorphism `p`
of `F` with `im p ⧸ I (im p) ≃ Q`. -/
private theorem exists_isIdempotentElem_rangeQuotEquiv [Module.Projective (R ⧸ I) Q]
    {F : Type*} [AddCommGroup F] [Module R F] [Module.Projective R F]
    (hnil : ∀ φ : Module.End R F, LinearMap.range φ ≤ I • (⊤ : Submodule R F) → IsNilpotent φ)
    (π : (F ⧸ I • (⊤ : Submodule R F)) →ₗ[R ⧸ I] Q) (hπ : Function.Surjective π) :
    ∃ p : Module.End R F, IsIdempotentElem p ∧
      Nonempty ((LinearMap.range p ⧸ I • (⊤ : Submodule R (LinearMap.range p))) ≃ₗ[R ⧸ I] Q) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hsπ : ∀ q, π (s q) = q := LinearMap.congr_fun hs
  have hidem : IsIdempotentElem (s ∘ₗ π) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [Module.End.mul_apply, LinearMap.comp_apply, hsπ]
  obtain ⟨p, hp, hpe⟩ := exists_isIdempotentElem_reduceEndHom_eq hnil hidem
  exact ⟨p, hp, ⟨rangeQuotEquivOfSplit hp s π hs hpe.symm⟩⟩

end Construction

/-- **Stacks 07LV.** Let `I` be a nilpotent two-sided ideal of `R`. For every projective
`R ⧸ I`-module `Q` there is a projective `R`-module `P` with `P ⧸ IP ≃ Q`. -/
@[stacks 07LV, sga "5 XV 3.Lemma3" "(ii), existence"]
theorem Module.exists_projective_quotient_smul_top_linearEquiv_of_isNilpotent
    {R : Type u} [Ring R] {I : Ideal R} [I.IsTwoSided] {Q : Type v} [AddCommGroup Q]
    [Module (R ⧸ I) Q] [Module.Projective (R ⧸ I) Q] (hI : IsNilpotent I) :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P),
      Module.Projective R P ∧ Nonempty ((P ⧸ I • (⊤ : Submodule R P)) ≃ₗ[R ⧸ I] Q) := by
  obtain ⟨n, hn⟩ := hI
  obtain ⟨π, hπ⟩ := exists_surjective_of_span (I := I) (id : Q → Q) (by simp)
  obtain ⟨p, hp, he⟩ :=
    exists_isIdempotentElem_rangeQuotEquiv (fun φ ↦ isNilpotent_of_range_le hn φ) π hπ
  exact ⟨LinearMap.range p, inferInstance, inferInstance, projective_range_of_isIdempotentElem hp,
    he⟩
