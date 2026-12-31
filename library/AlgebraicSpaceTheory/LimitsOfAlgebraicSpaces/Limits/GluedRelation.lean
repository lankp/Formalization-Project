/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/GluedRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.GluedEtaleRelationTransition
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# The relation obtained by glueing the diagonal of a scheme to a relation on an open subscheme

Let `V` be a scheme, `ι : W ⟶ V` an open subscheme and `p₁, p₂ : Q ⟶ W` an equivalence relation on
`W` whose diagonal `W ⟶ Q` is an open immersion. The scheme `R = V ⊔_W Q` has two morphisms to `V`:
the identity on `V`, and `pᵢ` followed by `ι` on `Q`. They form an equivalence relation on `V`,
which is étale if `p₁` and `p₂` are.

## Main definitions

* `AlgebraicGeometry.GluedRelation.fst`: the first map of the glued relation: the identity on `V`
  and `p₁` followed by `ι` on `Q`.

## Main results

* `AlgebraicGeometry.GluedRelation.hom_ext`: the two maps of the glued relation are jointly monic,
  provided `p₁` and `p₂` are.
* `AlgebraicGeometry.GluedRelation.etale_fst`: the first map of the glued relation is étale when
  `p₁` is.
* `AlgebraicGeometry.GluedRelation.isEquivalenceRelation`: the glued relation is an internal
  equivalence relation of schemes, with the second map as the target and the first as the source.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 01JA](https://stacks.math.columbia.edu/tag/01JA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

/-- In a category with pullbacks, a jointly monic pair which is an equivalence relation on points is
an internal equivalence relation. -/
@[sga "4 IV 9.8.2" "9.8.2 b)"]
theorem isEquivalenceRelation_of_equivalence {C : Type*} [Category* C] [HasPullbacks C]
    {R X : C} (p₁ p₂ : R ⟶ X)
    (hmono : ∀ {T : C} (a b : T ⟶ R), a ≫ p₁ = b ≫ p₁ → a ≫ p₂ = b ≫ p₂ → a = b)
    (heq : ∀ T : C, _root_.Equivalence (fun x y : T ⟶ X ↦ ∃ r : T ⟶ R, r ≫ p₁ = x ∧ r ≫ p₂ = y)) :
    IsEquivalenceRelation p₁ p₂ := by
  obtain ⟨r, hr₁, hr₂⟩ := (heq X).refl (𝟙 X)
  obtain ⟨σ, hσ₁, hσ₂⟩ := (heq R).symm ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
  obtain ⟨τ, hτ₁, hτ₂⟩ := (heq (pullback p₂ p₁)).trans
    ⟨pullback.fst p₂ p₁, rfl, pullback.condition⟩ ⟨pullback.snd p₂ p₁, rfl, rfl⟩
  exact EquivalenceRelation.isEquivalenceRelation
    { right_cancellation := fun _ a b h₁ h₂ ↦ hmono a b h₁ h₂
      r := r
      reflexivity₁ := hr₁
      reflexivity₂ := hr₂
      s := σ
      symmetry₁ := hσ₁
      symmetry₂ := hσ₂
      c := pullback.cone p₂ p₁
      isLimit := pullback.isLimit p₂ p₁
      t := τ
      transitivity₁ := hτ₁
      transitivity₂ := hτ₂ }

end CategoryTheory

namespace AlgebraicGeometry.GluedRelation

variable {V W Q : Scheme.{u}} (ι : W ⟶ V) [IsOpenImmersion ι] (δ : W ⟶ Q) [IsOpenImmersion δ]
  (p₁ p₂ : Q ⟶ W) (h₁ : δ ≫ p₁ = 𝟙 W) (h₂ : δ ≫ p₂ = 𝟙 W)

/-- The first map of the glued relation: the identity on `V` and `p₁` followed by `ι` on `Q`. -/
noncomputable def fst : pushout ι δ ⟶ V :=
  pushout.desc (𝟙 V) (p₁ ≫ ι) (by rw [Category.comp_id, reassoc_of% h₁])

/-- The second map of the glued relation: the identity on `V` and `p₂` followed by `ι` on `Q`. -/
noncomputable def snd : pushout ι δ ⟶ V :=
  pushout.desc (𝟙 V) (p₂ ≫ ι) (by rw [Category.comp_id, reassoc_of% h₂])

/-- The first map of the glued relation restricts to the identity on `V`. -/
@[reassoc (attr := simp)]
theorem inl_fst : pushout.inl ι δ ≫ fst ι δ p₁ h₁ = 𝟙 V := pushout.inl_desc _ _ _

/-- The first map of the glued relation restricts to `p₁ ≫ ι` on `Q`. -/
@[reassoc (attr := simp)]
theorem inr_fst : pushout.inr ι δ ≫ fst ι δ p₁ h₁ = p₁ ≫ ι := pushout.inr_desc _ _ _

/-- The second map of the glued relation restricts to the identity on `V`. -/
@[reassoc (attr := simp)]
theorem inl_snd : pushout.inl ι δ ≫ snd ι δ p₂ h₂ = 𝟙 V := pushout.inl_desc _ _ _

/-- The second map of the glued relation restricts to `p₂ ≫ ι` on `Q`. -/
@[reassoc (attr := simp)]
theorem inr_snd : pushout.inr ι δ ≫ snd ι δ p₂ h₂ = p₂ ≫ ι := pushout.inr_desc _ _ _

/-- The inclusion of `V` into the glued scheme is an open immersion. -/
instance : IsOpenImmersion (pushout.inl ι δ) :=
  isOpenImmersion_inl_of_isPushout (IsPushout.of_hasPushout ι δ)

/-- The inclusion of `Q` into the glued scheme is an open immersion. -/
instance : IsOpenImmersion (pushout.inr ι δ) :=
  isOpenImmersion_inr_of_isPushout (IsPushout.of_hasPushout ι δ)

/-- Every point of the glued scheme lies on one of the two charts. -/
theorem mem_range_inl_or_inr (z : (pushout ι δ : Scheme.{u})) :
    z ∈ Set.range (pushout.inl ι δ) ∨ z ∈ Set.range (pushout.inr ι δ) :=
  exists_eq_of_isPushout_of_isOpenImmersion (IsPushout.of_hasPushout ι δ) z

/-- A morphism whose points over an open `U` all land in the range of an open immersion `c` factors
over `U` through `c`. -/
private theorem exists_comp_eq_of_forall_mem {X Y Z : Scheme.{u}} (c : X ⟶ Z) [IsOpenImmersion c]
    (r : Y ⟶ Z) (U : Y.Opens) (hU : ∀ y ∈ U, r y ∈ c.opensRange) :
    ∃ a : U.toScheme ⟶ X, U.ι ≫ r = a ≫ c :=
  ⟨IsOpenImmersion.lift c _ (by rintro _ ⟨y, rfl⟩; exact hU _ y.2),
    (IsOpenImmersion.lift_fac _ _ _).symm⟩

/-- Two morphisms which map a point into the range of an open immersion `c` agree near that point if
their factorizations through `c` agree over every open subset. -/
private theorem exists_opens_comp_eq {C T Z : Scheme.{u}} (c : C ⟶ Z) [IsOpenImmersion c]
    (r₁ r₂ : T ⟶ Z)
    (H : ∀ {U : T.Opens} (a b : U.toScheme ⟶ C), U.ι ≫ r₁ = a ≫ c → U.ι ≫ r₂ = b ≫ c → a = b)
    (x : T) (hx₁ : r₁ x ∈ c.opensRange) (hx₂ : r₂ x ∈ c.opensRange) :
    ∃ U : T.Opens, x ∈ U ∧ U.ι ≫ r₁ = U.ι ≫ r₂ := by
  let U := r₁ ⁻¹ᵁ c.opensRange ⊓ r₂ ⁻¹ᵁ c.opensRange
  obtain ⟨a, ha⟩ := exists_comp_eq_of_forall_mem c r₁ U fun y hy ↦ hy.1
  obtain ⟨b, hb⟩ := exists_comp_eq_of_forall_mem c r₂ U fun y hy ↦ hy.2
  exact ⟨U, ⟨hx₁, hx₂⟩, by rw [ha, hb, H a b ha hb]⟩

variable {p₁ p₂ h₁ h₂}

/-- A point of `V` with the same image under the first map as a point of `Q` lies in `Q`. -/
private theorem mem_opensRange_inr_of_fst_eq {T : Scheme.{u}} {s₁ s₂ : T ⟶ pushout ι δ}
    (e : s₁ ≫ fst ι δ p₁ h₁ = s₂ ≫ fst ι δ p₁ h₁) (x : T)
    (hx₁ : s₁ x ∈ (pushout.inl ι δ).opensRange) (hx₂ : s₂ x ∈ (pushout.inr ι δ).opensRange) :
    s₁ x ∈ (pushout.inr ι δ).opensRange := by
  obtain ⟨v, hv⟩ := hx₁
  obtain ⟨q, hq⟩ := hx₂
  have h : (s₁ ≫ fst ι δ p₁ h₁) x = (s₂ ≫ fst ι δ p₁ h₁) x := by rw [e]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hv, ← hq, ← Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply, inl_fst, inr_fst] at h
  have h : v = ι (p₁ q) := by simpa using h
  refine ⟨δ (p₁ q), ?_⟩
  rw [← hv, h]
  exact congrArg (fun g : W ⟶ pushout ι δ ↦ g (p₁ q)) pushout.condition.symm

/-- The two maps of the glued relation are jointly monic, provided `p₁` and `p₂` are. -/
theorem hom_ext
    (hQ : ∀ {T : Scheme.{u}} (σ τ : T ⟶ Q), σ ≫ p₁ = τ ≫ p₁ → σ ≫ p₂ = τ ≫ p₂ → σ = τ)
    {T : Scheme.{u}} (r₁ r₂ : T ⟶ pushout ι δ)
    (e₁ : r₁ ≫ fst ι δ p₁ h₁ = r₂ ≫ fst ι δ p₁ h₁)
    (e₂ : r₁ ≫ snd ι δ p₂ h₂ = r₂ ≫ snd ι δ p₂ h₂) : r₁ = r₂ := by
  classical
  have k (U : T.Opens) : (U.ι ≫ r₁) ≫ fst ι δ p₁ h₁ = (U.ι ≫ r₂) ≫ fst ι δ p₁ h₁ := by
    rw [Category.assoc, Category.assoc, e₁]
  have l (U : T.Opens) : (U.ι ≫ r₁) ≫ snd ι δ p₂ h₂ = (U.ι ≫ r₂) ≫ snd ι δ p₂ h₂ := by
    rw [Category.assoc, Category.assoc, e₂]
  have caseV := exists_opens_comp_eq (pushout.inl ι δ) r₁ r₂ fun {U} a b ha hb ↦ by
    simpa only [ha, hb, Category.assoc, inl_fst, Category.comp_id] using k U
  have caseQ := exists_opens_comp_eq (pushout.inr ι δ) r₁ r₂ fun {U} a b ha hb ↦ by
    have k := k U
    have l := l U
    simp only [ha, hb, Category.assoc, inr_fst, inr_snd] at k l
    exact hQ _ _ ((cancel_mono ι).1 (by simpa using k)) ((cancel_mono ι).1 (by simpa using l))
  refine Scheme.hom_ext_of_forall r₁ r₂ fun x ↦ ?_
  have h₁ := mem_range_inl_or_inr ι δ (r₁ x)
  have h₂ := mem_range_inl_or_inr ι δ (r₂ x)
  by_cases hA₁ : r₁ x ∈ (pushout.inl ι δ).opensRange <;>
    by_cases hA₂ : r₂ x ∈ (pushout.inl ι δ).opensRange
  · exact caseV x hA₁ hA₂
  · have hB₂ := h₂.resolve_left hA₂
    exact caseQ x (mem_opensRange_inr_of_fst_eq ι δ e₁ x hA₁ hB₂) hB₂
  · have hB₁ := h₁.resolve_left hA₁
    exact caseQ x hB₁ (mem_opensRange_inr_of_fst_eq ι δ e₁.symm x hA₂ hB₁)
  · exact caseQ x (h₁.resolve_left hA₁) (h₂.resolve_left hA₂)

/-- Points of the glued relation exist if they exist locally. -/
theorem exists_of_forall_exists
    (hQ : ∀ {T : Scheme.{u}} (σ τ : T ⟶ Q), σ ≫ p₁ = τ ≫ p₁ → σ ≫ p₂ = τ ≫ p₂ → σ = τ)
    {T : Scheme.{u}} (x y : T ⟶ V)
    (H : ∀ t : T, ∃ U : T.Opens, t ∈ U ∧ ∃ r : U.toScheme ⟶ pushout ι δ,
      r ≫ fst ι δ p₁ h₁ = U.ι ≫ x ∧ r ≫ snd ι δ p₂ h₂ = U.ι ≫ y) :
    ∃ r : T ⟶ pushout ι δ, r ≫ fst ι δ p₁ h₁ = x ∧ r ≫ snd ι δ p₂ h₂ = y := by
  choose U hU r hr₁ hr₂ using H
  let 𝒰 : T.OpenCover := {
    I₀ := T, X i := U i, f i := (U i).ι,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun t ↦ ⟨t, by simpa using hU t⟩, inferInstance⟩ }
  have hcompat : ∀ a b, pullback.fst (𝒰.f a) (𝒰.f b) ≫ r a = pullback.snd _ _ ≫ r b := by
    intro a b
    apply hom_ext ι δ hQ
    · rw [Category.assoc, Category.assoc, hr₁, hr₁, ← Category.assoc, ← Category.assoc,
        pullback.condition]
    · rw [Category.assoc, Category.assoc, hr₂, hr₂, ← Category.assoc, ← Category.assoc,
        pullback.condition]
  refine ⟨𝒰.glueMorphisms r hcompat, ?_, ?_⟩ <;> refine 𝒰.hom_ext _ _ fun a ↦ ?_ <;>
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms] <;> first | exact hr₁ _ | exact hr₂ _

/-- A morphism into the glued scheme factors, near any point, through one of the two charts. -/
theorem exists_open_factor {T : Scheme.{u}} (r : T ⟶ pushout ι δ) (t : T) :
    ∃ U : T.Opens, t ∈ U ∧
      ((∃ v : U.toScheme ⟶ V, U.ι ≫ r = v ≫ pushout.inl ι δ) ∨
        (∃ q : U.toScheme ⟶ Q, U.ι ≫ r = q ≫ pushout.inr ι δ)) := by
  rcases mem_range_inl_or_inr ι δ (r t) with h | h
  · exact ⟨_, h, Or.inl
      (exists_comp_eq_of_forall_mem (pushout.inl ι δ) r
        (r ⁻¹ᵁ (pushout.inl ι δ).opensRange) fun y hy ↦ hy)⟩
  · exact ⟨_, h, Or.inr
      (exists_comp_eq_of_forall_mem (pushout.inr ι δ) r
        (r ⁻¹ᵁ (pushout.inr ι δ).opensRange) fun y hy ↦ hy)⟩

/-- Two morphisms `x, y : T ⟶ V` are related by the glued relation if and only if, near every point,
they are equal or related by `Q`. -/
theorem exists_iff_forall_exists_opens
    (hQ : ∀ {T : Scheme.{u}} (σ τ : T ⟶ Q), σ ≫ p₁ = τ ≫ p₁ → σ ≫ p₂ = τ ≫ p₂ → σ = τ)
    {T : Scheme.{u}} (x y : T ⟶ V) :
    (∃ r : T ⟶ pushout ι δ, r ≫ fst ι δ p₁ h₁ = x ∧ r ≫ snd ι δ p₂ h₂ = y) ↔
      ∀ t : T, ∃ U : T.Opens, t ∈ U ∧ (U.ι ≫ x = U.ι ≫ y ∨
        ∃ q : U.toScheme ⟶ Q, q ≫ p₁ ≫ ι = U.ι ≫ x ∧ q ≫ p₂ ≫ ι = U.ι ≫ y) := by
  refine ⟨?_, fun H ↦ exists_of_forall_exists ι δ hQ x y fun t ↦ ?_⟩
  · rintro ⟨r, rfl, rfl⟩ t
    obtain ⟨U, htU, ⟨v, hv⟩ | ⟨q, hq⟩⟩ := exists_open_factor ι δ r t
    · exact ⟨U, htU, .inl (by simp [reassoc_of% hv])⟩
    · exact ⟨U, htU, .inr ⟨q, by simp [reassoc_of% hq], by simp [reassoc_of% hq]⟩⟩
  · obtain ⟨U, htU, h | ⟨q, hx, hy⟩⟩ := H t
    · exact ⟨U, htU, (U.ι ≫ x) ≫ pushout.inl ι δ, by simp, by simp [h]⟩
    · exact ⟨U, htU, q ≫ pushout.inr ι δ, by simp [hx], by simp [hy]⟩

/-- The glued relation is an equivalence relation on points, provided `p₁, p₂` is one and is jointly
monic. -/
theorem equivalence
    (hQ : ∀ {T : Scheme.{u}} (σ τ : T ⟶ Q), σ ≫ p₁ = τ ≫ p₁ → σ ≫ p₂ = τ ≫ p₂ → σ = τ)
    (hQe : ∀ T : Scheme.{u},
      Equivalence (fun x y : T ⟶ W ↦ ∃ q : T ⟶ Q, q ≫ p₁ = x ∧ q ≫ p₂ = y))
    (T : Scheme.{u}) :
    Equivalence (fun x y : T ⟶ V ↦ ∃ r : T ⟶ pushout ι δ,
      r ≫ fst ι δ p₁ h₁ = x ∧ r ≫ snd ι δ p₂ h₂ = y) := by
  simp only [exists_iff_forall_exists_opens ι δ hQ]
  refine ⟨fun x t ↦ ⟨⊤, trivial, .inl rfl⟩, fun {x y} H t ↦ ?_, fun {x y z} H₁ H₂ t ↦ ?_⟩
  · obtain ⟨U, htU, h | ⟨q, hx, hy⟩⟩ := H t
    · exact ⟨U, htU, .inl h.symm⟩
    · obtain ⟨q', h₁, h₂⟩ := (hQe _).symm ⟨q, rfl, rfl⟩
      exact ⟨U, htU, .inr ⟨q', by rw [reassoc_of% h₁, hy], by rw [reassoc_of% h₂, hx]⟩⟩
  · obtain ⟨U₁, htU₁, h⟩ := H₁ t
    obtain ⟨U₂, htU₂, h'⟩ := H₂ t
    let i₁ := T.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
    let i₂ := T.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
    have hi₁ (w : T ⟶ V) : (U₁ ⊓ U₂).ι ≫ w = i₁ ≫ U₁.ι ≫ w := by simp [i₁]
    have hi₂ (w : T ⟶ V) : (U₁ ⊓ U₂).ι ≫ w = i₂ ≫ U₂.ι ≫ w := by simp [i₂]
    refine ⟨U₁ ⊓ U₂, ⟨htU₁, htU₂⟩, ?_⟩
    rcases h with h | ⟨a, hx, hy⟩
    · rw [show (U₁ ⊓ U₂).ι ≫ x = (U₁ ⊓ U₂).ι ≫ y by rw [hi₁, h, ← hi₁]]
      exact h'.imp (fun h ↦ by rw [hi₂, h, ← hi₂]) fun ⟨b, hy, hz⟩ ↦
        ⟨i₂ ≫ b, by rw [Category.assoc, hy, ← hi₂], by rw [Category.assoc, hz, ← hi₂]⟩
    rcases h' with h' | ⟨b, hy', hz⟩
    · exact .inr ⟨i₁ ≫ a, by rw [Category.assoc, hx, ← hi₁],
        by rw [Category.assoc, hy, ← hi₁, hi₂, h', ← hi₂]⟩
    · have hab : (i₁ ≫ a) ≫ p₂ = (i₂ ≫ b) ≫ p₁ := by
        rw [← cancel_mono ι]
        simp only [Category.assoc, hy, hy', ← hi₁, ← hi₂]
      obtain ⟨c, hc₁, hc₂⟩ := (hQe _).trans ⟨i₁ ≫ a, rfl, hab⟩ ⟨i₂ ≫ b, rfl, rfl⟩
      exact .inr ⟨c, by rw [reassoc_of% hc₁, hx, ← hi₁], by rw [reassoc_of% hc₂, hz, ← hi₂]⟩

/-- The two charts cover the glued scheme. -/
theorem iSup_opensRange : (pushout.inl ι δ).opensRange ⊔ (pushout.inr ι δ).opensRange = ⊤ :=
  top_unique fun z _ ↦ mem_range_inl_or_inr ι δ z

/-- A property local at the source holds for a morphism out of the glued scheme if it holds on the
two charts. -/
theorem of_inl_inr (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] {Y : Scheme.{u}}
    (f : pushout ι δ ⟶ Y) (hl : P (pushout.inl ι δ ≫ f)) (hr : P (pushout.inr ι δ ≫ f)) :
    P f := by
  have key : ∀ {X : Scheme.{u}} (j : X ⟶ pushout ι δ) [IsOpenImmersion j], P (j ≫ f) →
      P (j.opensRange.ι ≫ f) := fun j _ h ↦ by
    rwa [← j.isoOpensRange_hom_ι, Category.assoc, P.cancel_left_of_respectsIso] at h
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := P)
    (fun b : Bool ↦ if b then (pushout.inl ι δ).opensRange else (pushout.inr ι δ).opensRange)
    ?_ fun b ↦ ?_
  · rw [iSup_bool_eq]
    exact iSup_opensRange ι δ
  · cases b
    · exact key _ hr
    · exact key _ hl

/-- The first map of the glued relation is étale when `p₁` is. -/
theorem etale_fst [Etale p₁] : Etale (fst ι δ p₁ h₁) :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  of_inl_inr ι δ @Etale _ (by rw [inl_fst]; infer_instance) (by rw [inr_fst]; infer_instance)

/-- The second map of the glued relation is étale when `p₂` is. -/
theorem etale_snd [Etale p₂] : Etale (snd ι δ p₂ h₂) :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  of_inl_inr ι δ @Etale _ (by rw [inl_snd]; infer_instance) (by rw [inr_snd]; infer_instance)

/-- The glued relation is an internal equivalence relation of schemes, with the second map as the
target and the first as the source. -/
theorem isEquivalenceRelation
    (hQ : ∀ {T : Scheme.{u}} (σ τ : T ⟶ Q), σ ≫ p₁ = τ ≫ p₁ → σ ≫ p₂ = τ ≫ p₂ → σ = τ)
    (hQe : ∀ T : Scheme.{u},
      Equivalence (fun x y : T ⟶ W ↦ ∃ q : T ⟶ Q, q ≫ p₁ = x ∧ q ≫ p₂ = y)) :
    IsEquivalenceRelation (snd ι δ p₂ h₂) (fst ι δ p₁ h₁) := by
  refine CategoryTheory.isEquivalenceRelation_of_equivalence _ _
    (fun a b e₂ e₁ ↦ hom_ext ι δ hQ a b e₁ e₂) fun T ↦ ?_
  have h := equivalence ι δ (h₁ := h₁) (h₂ := h₂) hQ hQe T
  constructor
  · intro x
    obtain ⟨r, h₁, h₂⟩ := h.refl x
    exact ⟨r, h₂, h₁⟩
  · rintro x y ⟨r, h₁, h₂⟩
    obtain ⟨r', h₁', h₂'⟩ := h.symm ⟨r, h₂, h₁⟩
    exact ⟨r', h₂', h₁'⟩
  · rintro x y z ⟨r, h₁, h₂⟩ ⟨r', h₁', h₂'⟩
    obtain ⟨r'', h₁'', h₂''⟩ := h.trans ⟨r', h₂', h₁'⟩ ⟨r, h₂, h₁⟩
    exact ⟨r'', h₂'', h₁''⟩

end AlgebraicGeometry.GluedRelation

end
