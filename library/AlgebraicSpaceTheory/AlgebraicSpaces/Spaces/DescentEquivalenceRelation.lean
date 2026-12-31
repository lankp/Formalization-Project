/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescentEquivalenceRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# The pull-back of an internal equivalence relation

Let `p₁, p₂ : R ⟶ U` be an equivalence relation in a category, `q : P ⟶ U`, and let
`f₁, f₂ : Q ⟶ P` and `k : Q ⟶ R` make `Q` the fibre product of `q` and `p₁` and that of `q` and
`p₂`.  This is a descent datum on `P`.  If it satisfies the cocycle conditions, then `f₁, f₂` is an
equivalence relation.

## Main definitions

* `DCAG.Descent.reflHom`, `DCAG.Descent.symHom`, `DCAG.Descent.transHom`: the only possible
  reflexivity, symmetry and transitivity of `f₁, f₂`.

## Main results

* `DCAG.Descent.isEquivalenceRelation_of_isPullback`
* `DCAG.Descent.isEquivalenceRelation_of_canonical`

## References

* [Stacks Project, Tag 0263](https://stacks.math.columbia.edu/tag/0263)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Descent

variable {C : Type*} [Category* C] {R U P Q : C} {p₁ p₂ : R ⟶ U} {q : P ⟶ U} {k : Q ⟶ R}
  {f₁ f₂ : Q ⟶ P}

/-- Two morphisms to `Q` agree if they agree after `f₁` and after `k ≫ p₂`. -/
private theorem eq_of_comp_fst_of_comp_base_snd {X : C} (hp : JointlyMono₂ p₁ p₂)
    (h₁ : IsPullback f₁ k q p₁) {a b : X ⟶ Q} (ha : a ≫ f₁ = b ≫ f₁)
    (hb : (a ≫ k) ≫ p₂ = (b ≫ k) ≫ p₂) : a = b :=
  h₁.hom_ext ha (hp.right_cancellation _ _
    (by rw [Category.assoc, Category.assoc, ← h₁.w, ← Category.assoc, ← Category.assoc, ha]) hb)

/-- If `p₁, p₂` are jointly monic, then so are `f₁, f₂`. -/
theorem jointlyMono₂_of_isPullback (hp : JointlyMono₂ p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) : JointlyMono₂ f₁ f₂ where
  right_cancellation _ _ _ hu hv :=
    eq_of_comp_fst_of_comp_base_snd hp h₁ hu
      (by rw [Category.assoc, Category.assoc, ← h₂.w, ← Category.assoc, ← Category.assoc, hv])

/-- The morphism `P ⟶ Q` with components `𝟙 P` and the reflexivity of `p₁, p₂`. -/
def reflHom (e : ReflexiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁) : P ⟶ Q :=
  h₁.lift (𝟙 P) (q ≫ e.r) (by rw [Category.id_comp, Category.assoc, e.reflexivity₁,
    Category.comp_id])

/-- The first component of `reflHom` is the identity. -/
@[simp]
theorem reflHom_comp_fst (e : ReflexiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁) :
    reflHom e h₁ ≫ f₁ = 𝟙 P :=
  h₁.lift_fst _ _ _

/-- The second component of `reflHom` is the reflexivity of `p₁, p₂`. -/
@[simp]
theorem reflHom_comp_snd_base (e : ReflexiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁) :
    reflHom e h₁ ≫ k = q ≫ e.r :=
  h₁.lift_snd _ _ _

/-- The morphism `Q ⟶ Q` with components `f₂` and the symmetry of `p₁, p₂`. -/
def symHom (e : SymmetricRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) : Q ⟶ Q :=
  h₁.lift f₂ (k ≫ e.s) (by rw [h₂.w, Category.assoc, e.symmetry₁])

/-- The first component of `symHom` is `f₂`. -/
@[simp]
theorem symHom_comp_fst (e : SymmetricRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) : symHom e h₁ h₂ ≫ f₁ = f₂ :=
  h₁.lift_fst _ _ _

/-- The second component of `symHom` is the symmetry of `p₁, p₂`. -/
@[simp]
theorem symHom_comp_snd_base (e : SymmetricRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) : symHom e h₁ h₂ ≫ k = k ≫ e.s :=
  h₁.lift_snd _ _ _

section Trans

/-- A composable pair of points of `f₁, f₂` gives one of `p₁, p₂`. -/
theorem transBase_condition (h₁ : IsPullback f₁ k q p₁) (h₂ : IsPullback f₂ k q p₂)
    (c : PullbackCone f₂ f₁) : (c.fst ≫ k) ≫ p₂ = (c.snd ≫ k) ≫ p₁ := by
  rw [Category.assoc, Category.assoc, ← h₁.w, ← h₂.w, ← Category.assoc, ← Category.assoc,
    c.condition]

/-- The composable pair of points of `p₁, p₂` given by one of `f₁, f₂`. -/
def transBase (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) : c.pt ⟶ e.c.pt :=
  PullbackCone.IsLimit.lift e.isLimit (c.fst ≫ k) (c.snd ≫ k) (transBase_condition h₁ h₂ c)

/-- The first point of `transBase`. -/
@[simp]
theorem transBase_comp_fst (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) :
    transBase e h₁ h₂ c ≫ e.c.fst = c.fst ≫ k :=
  PullbackCone.IsLimit.lift_fst _ _ _ _

/-- The second point of `transBase`. -/
@[simp]
theorem transBase_comp_snd (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) :
    transBase e h₁ h₂ c ≫ e.c.snd = c.snd ≫ k :=
  PullbackCone.IsLimit.lift_snd _ _ _ _

/-- The composite of the points of `transBase` has the source of the first one. -/
theorem transHom_condition (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) :
    (c.fst ≫ f₁) ≫ q = (transBase e h₁ h₂ c ≫ e.t) ≫ p₁ := by
  have h : transBase e h₁ h₂ c ≫ e.t ≫ p₁ = c.fst ≫ f₁ ≫ q := by
    rw [e.transitivity₁, ← Category.assoc, transBase_comp_fst e h₁ h₂ c, Category.assoc,
      ← h₁.w]
  rw [Category.assoc, Category.assoc, h]

/-- The morphism to `Q` whose components are the source of a composable pair of points of `f₁, f₂`
and the composite of its image in `R`. -/
def transHom (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) : c.pt ⟶ Q :=
  h₁.lift (c.fst ≫ f₁) (transBase e h₁ h₂ c ≫ e.t) (transHom_condition e h₁ h₂ c)

/-- The first component of `transHom`. -/
@[simp]
theorem transHom_comp_fst (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) :
    transHom e h₁ h₂ c ≫ f₁ = c.fst ≫ f₁ :=
  h₁.lift_fst _ _ _

/-- The second component of `transHom`. -/
@[simp]
theorem transHom_comp_snd_base (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) :
    transHom e h₁ h₂ c ≫ k = transBase e h₁ h₂ c ≫ e.t :=
  h₁.lift_snd _ _ _

end Trans

/-- Every reflexivity of `f₁, f₂` is `reflHom`. -/
theorem eq_reflHom (e : ReflexiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) {ρ : P ⟶ Q} (hρ₁ : ρ ≫ f₁ = 𝟙 P) (hρ₂ : ρ ≫ f₂ = 𝟙 P) :
    ρ = reflHom e h₁ := by
  refine eq_of_comp_fst_of_comp_base_snd e.toJointlyMono₂ h₁ (by rw [hρ₁, reflHom_comp_fst]) ?_
  rw [reflHom_comp_snd_base, Category.assoc, ← h₂.w, ← Category.assoc, hρ₂, Category.id_comp,
    Category.assoc, e.reflexivity₂, Category.comp_id]

/-- Every symmetry of `f₁, f₂` is `symHom`. -/
theorem eq_symHom (e : SymmetricRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) {σ : Q ⟶ Q} (hσ₁ : σ ≫ f₁ = f₂) (hσ₂ : σ ≫ f₂ = f₁) :
    σ = symHom e h₁ h₂ := by
  refine eq_of_comp_fst_of_comp_base_snd e.toJointlyMono₂ h₁ (by rw [hσ₁, symHom_comp_fst]) ?_
  rw [symHom_comp_snd_base, Category.assoc, ← h₂.w, ← Category.assoc, hσ₂, h₁.w, Category.assoc,
    e.symmetry₂]

/-- Every transitivity of `f₁, f₂` is `transHom`. -/
theorem eq_transHom (e : TransitiveRelation p₁ p₂) (h₁ : IsPullback f₁ k q p₁)
    (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁) {τ : c.pt ⟶ Q}
    (hτ₁ : τ ≫ f₁ = c.fst ≫ f₁) (hτ₂ : τ ≫ f₂ = c.snd ≫ f₂) :
    τ = transHom e h₁ h₂ c := by
  refine eq_of_comp_fst_of_comp_base_snd e.toJointlyMono₂ h₁ (by rw [hτ₁, transHom_comp_fst]) ?_
  have hR : transBase e h₁ h₂ c ≫ e.t ≫ p₂ = c.snd ≫ f₂ ≫ q := by
    rw [e.transitivity₂, ← Category.assoc, transBase_comp_snd e h₁ h₂ c, Category.assoc, ← h₂.w]
  rw [transHom_comp_snd_base, Category.assoc, ← h₂.w, ← Category.assoc, hτ₂, Category.assoc,
    Category.assoc, hR]

/-- The equivalence relation `f₁, f₂`, if a reflexivity, a symmetry and a transitivity exist. -/
def equivalenceRelationOfIsPullback (e : EquivalenceRelation p₁ p₂)
    (h₁ : IsPullback f₁ k q p₁) (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁)
    (hc : IsLimit c) (hr : ∃ ρ : P ⟶ Q, ρ ≫ f₁ = 𝟙 P ∧ ρ ≫ f₂ = 𝟙 P)
    (hs : ∃ σ : Q ⟶ Q, σ ≫ f₁ = f₂ ∧ σ ≫ f₂ = f₁)
    (ht : ∃ τ : c.pt ⟶ Q, τ ≫ f₁ = c.fst ≫ f₁ ∧ τ ≫ f₂ = c.snd ≫ f₂) :
    EquivalenceRelation f₁ f₂ :=
  { __ := jointlyMono₂_of_isPullback e.toJointlyMono₂ h₁ h₂
    r := hr.choose
    reflexivity₁ := hr.choose_spec.1
    reflexivity₂ := hr.choose_spec.2
    s := hs.choose
    symmetry₁ := hs.choose_spec.1
    symmetry₂ := hs.choose_spec.2
    c := c
    isLimit := hc
    t := ht.choose
    transitivity₁ := ht.choose_spec.1
    transitivity₂ := ht.choose_spec.2 }

/-- If `f₁, f₂` have a reflexivity, a symmetry and a transitivity, then they are an equivalence
relation. -/
theorem isEquivalenceRelation_of_isPullback (e : EquivalenceRelation p₁ p₂)
    (h₁ : IsPullback f₁ k q p₁) (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁)
    (hc : IsLimit c) (hr : ∃ ρ : P ⟶ Q, ρ ≫ f₁ = 𝟙 P ∧ ρ ≫ f₂ = 𝟙 P)
    (hs : ∃ σ : Q ⟶ Q, σ ≫ f₁ = f₂ ∧ σ ≫ f₂ = f₁)
    (ht : ∃ τ : c.pt ⟶ Q, τ ≫ f₁ = c.fst ≫ f₁ ∧ τ ≫ f₂ = c.snd ≫ f₂) :
    IsEquivalenceRelation f₁ f₂ :=
  (equivalenceRelationOfIsPullback e h₁ h₂ c hc hr hs ht).isEquivalenceRelation

/-- If `reflHom`, `symHom` and `transHom` have the right composites with `f₂`, then `f₁, f₂` is an
equivalence relation. -/
theorem isEquivalenceRelation_of_canonical (e : EquivalenceRelation p₁ p₂)
    (h₁ : IsPullback f₁ k q p₁) (h₂ : IsPullback f₂ k q p₂) (c : PullbackCone f₂ f₁)
    (hc : IsLimit c) (hr : reflHom e.toReflexiveRelation h₁ ≫ f₂ = 𝟙 P)
    (hs : symHom e.toSymmetricRelation h₁ h₂ ≫ f₂ = f₁)
    (ht : transHom e.toTransitiveRelation h₁ h₂ c ≫ f₂ = c.snd ≫ f₂) :
    IsEquivalenceRelation f₁ f₂ :=
  isEquivalenceRelation_of_isPullback e h₁ h₂ c hc
    ⟨reflHom e.toReflexiveRelation h₁, reflHom_comp_fst _ _, hr⟩
    ⟨symHom e.toSymmetricRelation h₁ h₂, symHom_comp_fst _ _ _, hs⟩
    ⟨transHom e.toTransitiveRelation h₁ h₂ c, transHom_comp_fst _ _ _ _, ht⟩

end DCAG.Descent
