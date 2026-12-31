/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupActionRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import SchemeTheory.GroupoidSchemes.EquivalenceRelation.Unramified
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.LimitsOfSchemes.CoproductUniversal
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# The equivalence relation of a group action

Let a group `G` act on a scheme `U` over `S`.  The relation of the action is `R = ∐ U`,
indexed by `G`, with source the identity and target `g` on the summand of `g`.  If no `g ≠ 1` fixes
a point of `U` together with its residue field, then `R` is an étale equivalence relation.

## Main definitions

* `AlgebraicGeometry.Space.ActsNontriviallyOnFixedResidueFields`: the condition on the action.
* `AlgebraicGeometry.Space.actionRelation`: the relation of the action.
* `AlgebraicGeometry.Space.siteActionRelationScheme`: its scheme `R` in a big fppf site containing
  it.

## Main results

* `AlgebraicGeometry.Space.actionRelation_isEtaleEquivalenceRelation`

## References

* [Stacks Project, Tag 02Z2](https://stacks.math.columbia.edu/tag/02Z2)
* [Stacks Project, Tag 02Z3](https://stacks.math.columbia.edu/tag/02Z3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u v

namespace AlgebraicGeometry.Space

variable {S : Scheme.{u}} (U : Over S) (G : Type v) [Group G] [Small.{u} G]

/-- An element `g ≠ 1` that fixes a point of `U` acts nontrivially on the residue field of the
point. -/
@[stacks 02Z3 "acts freely: the condition (*) of 02Z2 on the action"]
def ActsNontriviallyOnFixedResidueFields (a : G →* Aut U) : Prop :=
  ∀ (g : G) (x : U.left) (hx : (a g).asIso.hom.left x = x),
    g ≠ 1 → (a g).asIso.hom.left.residueFieldMap x ≠
      (U.left.residueFieldCongr hx).hom

/-- The scheme `R = ∐ U`, indexed by `G`, of the relation of an action. -/
@[stacks 02Z2 "relation object"]
abbrev actionRelationScheme : Over S := ∐ fun _ : G ↦ U

/-- The target `R ⟶ U`, which is the action of `g` on the summand of `g`. -/
def actionRelationTarget (a : G →* Aut U) : actionRelationScheme U G ⟶ U :=
  Sigma.desc (fun g : G ↦ (a g).asIso.hom)

/-- The source `R ⟶ U`, which is the identity on each summand. -/
def actionRelationSource : actionRelationScheme U G ⟶ U :=
  Sigma.desc (fun _ : G ↦ 𝟙 U)

/-- The relation of an action of `G` on `U`. -/
@[stacks 02Z2 "relation"]
def actionRelation (a : G →* Aut U) :
    PreRelation (actionRelationScheme U G) U :=
  prod.lift (actionRelationTarget U G a) (actionRelationSource U G)

/-- The scheme underlying `R` is the coproduct of the schemes underlying the summands. -/
def actionRelationUnderlyingIso :
    (actionRelationScheme U G).left ≅ ∐ fun _ : G ↦ U.left :=
  preservesColimitIso (Over.forget S) (Discrete.functor fun _ : G ↦ U)

omit [Group G] in
/-- The isomorphism `actionRelationUnderlyingIso` commutes with the inclusions of the summands. -/
@[simp]
theorem actionRelationUnderlyingIso_inv_ι (g : G) :
    Sigma.ι (fun _ : G ↦ U.left) g ≫ (actionRelationUnderlyingIso U G).inv =
      (Over.forget S).map (Sigma.ι (fun _ : G ↦ U) g) :=
  ι_preservesColimitIso_inv (Over.forget S) (Discrete.functor fun _ : G ↦ U) ⟨g⟩

/-- The source of `actionRelation` is `actionRelationSource`. -/
private theorem actionRelation_source_eq (a : G →* Aut U) :
    (actionRelation U G a).source = actionRelationSource U G := by
  simp [actionRelation, PreRelation.source]

/-- The target of `actionRelation` is `actionRelationTarget`. -/
private theorem actionRelation_target_eq (a : G →* Aut U) :
    (actionRelation U G a).target = actionRelationTarget U G a := by
  simp [actionRelation, PreRelation.target]

omit [Group G] in
/-- A morphism from `R` is étale if it is étale on each summand. -/
private theorem etale_of_forget_ι_comp (f : actionRelationScheme U G ⟶ U)
    (hf : ∀ g : G, Etale ((Over.forget S).map (Sigma.ι (fun _ : G ↦ U) g) ≫ f.left)) :
    Etale f.left := by
  have : IsZariskiLocalAtSource @Etale :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  let e := actionRelationUnderlyingIso U G
  have hsum : Etale (e.inv ≫ f.left) := by
    have h : e.inv ≫ f.left = Sigma.desc fun g : G ↦
        (Over.forget S).map (Sigma.ι (fun _ : G ↦ U) g) ≫ f.left := by
      apply Sigma.hom_ext
      intro g
      rw [← Category.assoc, actionRelationUnderlyingIso_inv_ι, Sigma.ι_comp_desc]
    rw [h]
    exact IsZariskiLocalAtSource.sigmaDesc hf
  have h : Etale ((e.hom ≫ e.inv) ≫ f.left) := Etale.etale_comp e.hom (e.inv ≫ f.left)
  simpa [Category.assoc] using h

/-- The source of the relation is étale. -/
private theorem actionRelationSource_etale (a : G →* Aut U) :
    Etale (actionRelation U G a).source.left :=
  (actionRelation_source_eq U G a).symm ▸ etale_of_forget_ι_comp U G _ fun g ↦ by
    change Etale ((Over.forget S).map _ ≫ (Over.forget S).map _)
    rw [← (Over.forget S).map_comp]
    simpa [actionRelationSource] using inferInstanceAs (Etale (𝟙 U.left))

/-- The target of the relation is étale. -/
private theorem actionRelationTarget_etale (a : G →* Aut U) :
    Etale (actionRelation U G a).target.left :=
  (actionRelation_target_eq U G a).symm ▸ etale_of_forget_ι_comp U G _ fun g ↦ by
    change Etale ((Over.forget S).map _ ≫ (Over.forget S).map _)
    rw [← (Over.forget S).map_comp]
    have : IsIso ((a g).asIso.hom.left) := ((Over.forget S).mapIso (a g).asIso).isIso_hom
    simpa [actionRelationTarget] using inferInstanceAs (Etale (a g).asIso.hom.left)

/-- The identity section `U ⟶ R`, the inclusion of the summand of `1`. -/
private def actionRelationIdentity : U ⟶ actionRelationScheme U G :=
  Sigma.ι (fun _ : G ↦ U) 1

/-- The source of the identity section is the identity. -/
private theorem actionRelationIdentity_source :
    actionRelationIdentity U G ≫ actionRelationSource U G = 𝟙 U := by
  simp [actionRelationIdentity, actionRelationSource]

/-- The target of the identity section is the identity. -/
private theorem actionRelationIdentity_target (a : G →* Aut U) :
    actionRelationIdentity U G ≫ actionRelationTarget U G a = 𝟙 U := by
  simp only [actionRelationIdentity, actionRelationTarget, Sigma.ι_comp_desc]
  exact congrArg (fun f : Aut U ↦ f.asIso.hom) a.map_one

/-- The inverse `R ⟶ R`, which takes the point `x` of the summand of `g` to `g x` in that of `g⁻¹`.
-/
private def actionRelationInverse (a : G →* Aut U) :
    actionRelationScheme U G ⟶ actionRelationScheme U G :=
  Sigma.desc fun g : G ↦ (a g).asIso.hom ≫ Sigma.ι (fun _ : G ↦ U) g⁻¹

/-- The target of the inverse is the source. -/
private theorem actionRelationInverse_target (a : G →* Aut U) :
    actionRelationInverse U G a ≫ actionRelationTarget U G a =
      actionRelationSource U G := by
  apply Sigma.hom_ext
  intro g
  calc
    _ = ((a g).asIso.hom ≫ Sigma.ι (fun _ : G ↦ U) g⁻¹) ≫
        actionRelationTarget U G a := by
          rw [← Category.assoc, actionRelationInverse, Sigma.ι_comp_desc]
    _ = (a g).asIso.hom ≫ ((a g⁻¹).asIso.hom) := by
          rw [Category.assoc, actionRelationTarget, Sigma.ι_comp_desc]
    _ = 𝟙 U := by
          rw [a.map_inv g, Aut.inv_asIso]
          exact Iso.hom_inv_id _
    _ = Sigma.ι (fun _ : G ↦ U) g ≫ actionRelationSource U G := by
          simp [actionRelationSource]

/-- The source of the inverse is the target. -/
private theorem actionRelationInverse_source (a : G →* Aut U) :
    actionRelationInverse U G a ≫ actionRelationSource U G =
      actionRelationTarget U G a := by
  apply Sigma.hom_ext
  intro g
  calc
    _ = ((a g).asIso.hom ≫ Sigma.ι (fun _ : G ↦ U) g⁻¹) ≫
        actionRelationSource U G := by
          rw [← Category.assoc, actionRelationInverse, Sigma.ι_comp_desc]
    _ = (a g).asIso.hom := by
          simp [actionRelationSource]
    _ = Sigma.ι (fun _ : G ↦ U) g ≫ actionRelationTarget U G a := by
          rw [actionRelationTarget, Sigma.ι_comp_desc]

/-- The fibre product of the source and the target is the coproduct, over the pairs `(i, j)`, of
those of the identity and the action of `j` on `U`. -/
private theorem exists_isColimit_pullback (a : G →* Aut U) :
    ∃ m : ∀ p : G × G, pullback (𝟙 U) (a p.2).asIso.hom ⟶
        pullback (actionRelationSource U G) (actionRelationTarget U G a),
      Nonempty (IsColimit (Cofan.mk _ m)) ∧
      (∀ p, m p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Sigma.ι (fun _ : G ↦ U) p.1) ∧
      ∀ p, m p ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Sigma.ι (fun _ : G ↦ U) p.2 := by
  let F : G → Over S := fun _ ↦ U
  have hs (i : G) : Sigma.ι F i ≫ actionRelationSource U G = 𝟙 U := Sigma.ι_comp_desc _ _
  have ht (i : G) : Sigma.ι F i ≫ actionRelationTarget U G a = (a i).asIso.hom :=
    Sigma.ι_comp_desc _ _
  let m (p : G × G) : pullback (𝟙 U) (a p.2).asIso.hom ⟶
      pullback (actionRelationSource U G) (actionRelationTarget U G a) :=
    pullback.map _ _ _ _ (Sigma.ι F p.1) (Sigma.ι F p.2) (𝟙 U)
      ((Category.comp_id _).trans (hs p.1).symm) ((Category.comp_id _).trans (ht p.2).symm)
  have hm₁ (p) : m p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Sigma.ι F p.1 :=
    pullback.lift_fst _ _ _
  have hm₂ (p) : m p ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Sigma.ι F p.2 :=
    pullback.lift_snd _ _ _
  refine ⟨m, ?_, hm₁, hm₂⟩
  exact (isUniversalColimit_sigmaCofanOver F).nonempty_isColimit_prod_of_pullbackCone
    (isUniversalColimit_sigmaCofanOver F) (fun _ ↦ 𝟙 U) (fun i ↦ (a i).asIso.hom)
    (actionRelationSource U G) (actionRelationTarget U G a)
    (fun i j ↦ pullback.cone (𝟙 U) (a j).asIso.hom) (fun i j ↦ pullback.isLimit _ _)
    (pullback.cone _ _) (pullback.isLimit _ _) (d := Cofan.mk _ m) (Iso.refl _) hs ht
    (fun i j ↦ by simpa [Cofan.inj] using hm₁ (i, j))
    (fun i j ↦ by simpa [Cofan.inj] using hm₂ (i, j))

/-- There is a composition `R ×[U] R ⟶ R`. -/
private theorem actionRelationComposition_exists (a : G →* Aut U) :
    ∃ c : pullback (actionRelationSource U G) (actionRelationTarget U G a) ⟶
        actionRelationScheme U G,
      c ≫ actionRelationTarget U G a =
        pullback.fst (actionRelationSource U G) (actionRelationTarget U G a) ≫
          actionRelationTarget U G a ∧
      c ≫ actionRelationSource U G =
        pullback.snd (actionRelationSource U G) (actionRelationTarget U G a) ≫
          actionRelationSource U G := by
  obtain ⟨m, ⟨hd⟩, hm₁, hm₂⟩ := exists_isColimit_pullback U G a
  let c := Cofan.IsColimit.desc hd fun p ↦ pullback.snd (𝟙 U) (a p.2).asIso.hom ≫
    Sigma.ι (fun _ : G ↦ U) (p.1 * p.2)
  have hc (p) : m p ≫ c = pullback.snd (𝟙 U) (a p.2).asIso.hom ≫
      Sigma.ι (fun _ : G ↦ U) (p.1 * p.2) := Cofan.IsColimit.fac hd _ p
  refine ⟨c, Cofan.IsColimit.hom_ext hd _ _ fun p ↦ ?_, Cofan.IsColimit.hom_ext hd _ _ fun p ↦ ?_⟩
  · have hmul : (a (p.1 * p.2)).asIso.hom = (a p.2).asIso.hom ≫ (a p.1).asIso.hom :=
      congrArg (fun f : Aut U ↦ f.asIso.hom) (a.map_mul _ _)
    change m p ≫ c ≫ _ = m p ≫ _ ≫ _
    rw [reassoc_of% (hc p), reassoc_of% (hm₁ p), actionRelationTarget, Sigma.ι_comp_desc,
      Sigma.ι_comp_desc, hmul, ← pullback.condition_assoc, Category.id_comp]
  · change m p ≫ c ≫ _ = m p ≫ _ ≫ _
    rw [reassoc_of% (hc p), reassoc_of% (hm₂ p), actionRelationSource, Sigma.ι_comp_desc,
      Sigma.ι_comp_desc]

omit [Group G] in
/-- A field-valued point of `R` lies in one summand. -/
private theorem actionRelationFieldPoint_factors {k : Type u} [Field k]
    (z : Spec (.of k) ⟶ (actionRelationScheme U G).left) :
    ∃ g : G, ∃ z' : Spec (.of k) ⟶ U.left,
      z ≫ (actionRelationUnderlyingIso U G).hom =
        z' ≫ Sigma.ι (fun _ : G ↦ U.left) g := by
  let z'' := z ≫ (actionRelationUnderlyingIso U G).hom
  let q := z'' (default : Spec (.of k))
  obtain ⟨g, x, hx⟩ := (AlgebraicGeometry.sigmaOpenCover (fun _ : G ↦ U.left)).exists_eq q
  have hrange : Set.range z'' ⊆ Set.range (Sigma.ι (fun _ : G ↦ U.left) g) := by
    rintro y ⟨t, rfl⟩
    obtain rfl : t = (default : Spec (.of k)) := Subsingleton.elim _ _
    exact ⟨x, hx⟩
  let z' := IsOpenImmersion.lift (Sigma.ι (fun _ : G ↦ U.left) g) z'' hrange
  exact ⟨g, z', (IsOpenImmersion.lift_fac _ _ _).symm⟩

/-- The inclusion of the summand of `g`, as a morphism of schemes. -/
private def actionRelationUnderlyingInclusion (g : G) :
    U.left ⟶ (actionRelationScheme U G).left :=
  (Over.forget S).map (Sigma.ι (fun _ : G ↦ U) g)

omit [Group G] in
/-- The source is the identity on each summand. -/
private theorem actionRelationUnderlyingInclusion_source (g : G) :
    actionRelationUnderlyingInclusion U G g ≫ (actionRelationSource U G).left =
      𝟙 U.left := by
  change (Over.forget S).map (Sigma.ι (fun _ : G ↦ U) g) ≫
      (Over.forget S).map (actionRelationSource U G) = 𝟙 U.left
  rw [← (Over.forget S).map_comp]
  exact congrArg Over.Hom.left (Sigma.ι_comp_desc (fun _ : G ↦ 𝟙 U) g)

/-- The target is the action of `g` on the summand of `g`. -/
private theorem actionRelationUnderlyingInclusion_target (a : G →* Aut U) (g : G) :
    actionRelationUnderlyingInclusion U G g ≫ (actionRelationTarget U G a).left =
      (a g).asIso.hom.left := by
  change (Over.forget S).map (Sigma.ι (fun _ : G ↦ U) g) ≫
      (Over.forget S).map (actionRelationTarget U G a) = _
  rw [← (Over.forget S).map_comp]
  exact congrArg Over.Hom.left (Sigma.ι_comp_desc (fun g : G ↦ (a g).asIso.hom) g)

omit [Small.{u} G] in
/-- An element that fixes a field-valued point is `1`. -/
private theorem actionRelation_fixedPoint_forces_identity (a : G →* Aut U)
    (ha : ActsNontriviallyOnFixedResidueFields U G a)
    {k : Type u} [Field k] (z : Spec (.of k) ⟶ U.left) (g : G)
    (hfix : z ≫ (a g).asIso.hom.left = z) : g = 1 := by
  let E := Scheme.SpecToEquivOfField k U.left
  let x := z (IsLocalRing.closedPoint k)
  obtain ⟨hx, hres⟩ := Scheme.SpecToEquivOfField_eq_iff.mp (congrArg E hfix)
  simp only [Scheme.SpecToEquivOfField, Equiv.coe_fn_mk, Scheme.Hom.comp_base,
    TopCat.hom_comp, ContinuousMap.coe_comp,
    Scheme.descResidueField_stalkClosedPointTo_comp, E] at hx hres
  have hres' : (a g).asIso.hom.left.residueFieldMap x =
      (U.left.residueFieldCongr hx).hom := by
    let lam := (E z).2
    have : Mono lam := ConcreteCategory.mono_of_injective lam (RingHom.injective lam.hom)
    have hcomp : (a g).asIso.hom.left.residueFieldMap x ≫ lam =
        (U.left.residueFieldCongr hx).hom ≫ lam := hres
    exact (cancel_mono lam).mp hcomp
  by_contra hne
  exact ha g x hx hne hres'

omit [Small.{u} G] in
/-- Two elements that agree on a field-valued point are equal. -/
private theorem actionRelation_eq_of_comp_eq (a : G →* Aut U)
    (ha : ActsNontriviallyOnFixedResidueFields U G a)
    {k : Type u} [Field k] (z : Spec (.of k) ⟶ U.left) {g h : G}
    (hgh : z ≫ (a g).asIso.hom.left = z ≫ (a h).asIso.hom.left) : g = h := by
  have hmul : (a (h⁻¹ * g)).asIso.hom.left = (a g).asIso.hom.left ≫ (a h⁻¹).asIso.hom.left :=
    congrArg (fun f : Aut U ↦ f.asIso.hom.left) (a.map_mul _ _)
  have hcancelOver : (a h).asIso.hom ≫ (a h⁻¹).asIso.hom = 𝟙 U := by
    rw [a.map_inv h, Aut.inv_asIso]
    exact Iso.hom_inv_id _
  have hcancel : (a h).asIso.hom.left ≫ (a h⁻¹).asIso.hom.left = 𝟙 U.left :=
    congrArg Over.Hom.left hcancelOver
  have hd := actionRelation_fixedPoint_forces_identity U G a ha z (h⁻¹ * g) (by
    rw [hmul, ← Category.assoc, hgh, Category.assoc, hcancel, Category.comp_id])
  exact (inv_mul_eq_one.mp hd).symm

omit [Group G] in
/-- A field-valued point of `R` is a field-valued point of `U` in one summand. -/
private theorem exists_eq_comp_actionRelationUnderlyingInclusion {k : Type u} [Field k]
    (t : Spec (.of k) ⟶ (actionRelationScheme U G).left) :
    ∃ (g : G) (z : Spec (.of k) ⟶ U.left), t = z ≫ actionRelationUnderlyingInclusion U G g := by
  obtain ⟨g, z, hfac⟩ := actionRelationFieldPoint_factors U G t
  refine ⟨g, z, ?_⟩
  rw [actionRelationUnderlyingInclusion, ← actionRelationUnderlyingIso_inv_ι, ← Category.assoc,
    ← hfac, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A point of `R` over a field is determined by its source and target. -/
private theorem actionRelationFieldPoint_injective (a : G →* Aut U)
    (ha : ActsNontriviallyOnFixedResidueFields U G a)
    {k : Type u} [Field k] (p : Spec (.of k) ⟶ S)
    (r s : Over.mk p ⟶ actionRelationScheme U G)
    (h : r ≫ actionRelation U G a = s ≫ actionRelation U G a) : r = s := by
  obtain ⟨g, z, hr⟩ := exists_eq_comp_actionRelationUnderlyingInclusion U G r.left
  obtain ⟨g', w, hs⟩ := exists_eq_comp_actionRelationUnderlyingInclusion U G s.left
  have ht : r ≫ actionRelationTarget U G a = s ≫ actionRelationTarget U G a := by
    simpa [actionRelation, PreRelation.target] using congrArg (· ≫ prod.fst) h
  have hsrc : r ≫ actionRelationSource U G = s ≫ actionRelationSource U G := by
    simpa [actionRelation, PreRelation.source] using congrArg (· ≫ prod.snd) h
  have hz : z = w := by
    have h' : r.left ≫ (actionRelationSource U G).left = s.left ≫ (actionRelationSource U G).left :=
      congrArg Over.Hom.left hsrc
    rwa [hr, hs, Category.assoc, Category.assoc, actionRelationUnderlyingInclusion_source,
      actionRelationUnderlyingInclusion_source, Category.comp_id, Category.comp_id] at h'
  have hact : z ≫ (a g).asIso.hom.left = z ≫ (a g').asIso.hom.left := by
    have h' : r.left ≫ (actionRelationTarget U G a).left =
        s.left ≫ (actionRelationTarget U G a).left := congrArg Over.Hom.left ht
    rwa [hr, hs, Category.assoc, Category.assoc, actionRelationUnderlyingInclusion_target,
      actionRelationUnderlyingInclusion_target, ← hz] at h'
  apply Over.OverMorphism.ext
  rw [hr, hs, hz, actionRelation_eq_of_comp_eq U G a ha z hact]

/-- The relation is an equivalence relation on the points over `S` with values in a scheme `T`. -/
private theorem actionRelation_rel_equivalence (a : G →* Aut U) (T : Over S) :
    Equivalence ((actionRelation U G a).Rel (T := T)) := by
  have hs := actionRelation_source_eq U G a
  have ht := actionRelation_target_eq U G a
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨x ≫ actionRelationIdentity U G, ?_, ?_⟩
    · rw [Category.assoc, ht, actionRelationIdentity_target U G a, Category.comp_id]
    · rw [Category.assoc, hs, actionRelationIdentity_source U G, Category.comp_id]
  · intro x y hxy
    rcases hxy with ⟨r, hrx, hry⟩
    refine ⟨r ≫ actionRelationInverse U G a, ?_, ?_⟩
    · rw [Category.assoc, ht, actionRelationInverse_target U G a, ← hs, hry]
    · rw [Category.assoc, hs, actionRelationInverse_source U G a, ← ht, hrx]
  · intro x y z hxy hyz
    rcases hxy with ⟨r, hrx, hry⟩
    rcases hyz with ⟨s, hsy, hsz⟩
    have hcond : r ≫ actionRelationSource U G = s ≫ actionRelationTarget U G a := by
      rw [← hs, ← ht]
      exact hry.trans hsy.symm
    obtain ⟨c, hct, hcs⟩ := actionRelationComposition_exists U G a
    refine ⟨pullback.lift r s hcond ≫ c, ?_, ?_⟩
    · rw [ht, Category.assoc, hct, pullback.lift_fst_assoc, ← ht, hrx]
    · rw [hs, Category.assoc, hcs, pullback.lift_snd_assoc, ← hs, hsz]

/-- There is a composition of the relation, in terms of the source and target of `actionRelation`.
-/
private theorem actionRelation_comp_exists (a : G →* Aut U) :
    ∃ c : pullback (actionRelation U G a).source (actionRelation U G a).target ⟶
        actionRelationScheme U G,
      c ≫ (actionRelation U G a).target =
        pullback.fst (actionRelation U G a).source (actionRelation U G a).target ≫
          (actionRelation U G a).target ∧
      c ≫ (actionRelation U G a).source =
        pullback.snd (actionRelation U G a).source (actionRelation U G a).target ≫
          (actionRelation U G a).source := by
  have key (s t : actionRelationScheme U G ⟶ U) [HasPullback s t]
      (hs : s = actionRelationSource U G) (ht : t = actionRelationTarget U G a) :
      ∃ c : pullback s t ⟶ actionRelationScheme U G,
        c ≫ t = pullback.fst s t ≫ t ∧ c ≫ s = pullback.snd s t ≫ s := by
    subst hs ht
    exact actionRelationComposition_exists U G a
  exact key _ _ (actionRelation_source_eq U G a) (actionRelation_target_eq U G a)

/-- If no `g ≠ 1` fixes a point of `U` together with its residue field, then the relation of the
action is an étale equivalence relation. -/
@[stacks 02Z2 "étale equivalence relation"]
theorem actionRelation_isEtaleEquivalenceRelation (a : G →* Aut U)
    (ha : ActsNontriviallyOnFixedResidueFields U G a) :
    IsEtaleEquivalenceRelation (actionRelation U G a) := by
  have hs := actionRelation_source_eq U G a
  have ht := actionRelation_target_eq U G a
  have : Etale (actionRelation U G a).source.left := actionRelationSource_etale U G a
  have : Etale (actionRelation U G a).target.left := actionRelationTarget_etale U G a
  have hpoints (k : Type u) [Field k] [IsAlgClosed k] (p : Spec (.of k) ⟶ S) :
      Function.Injective (fun r : Over.mk p ⟶ actionRelationScheme U G ↦
        r ≫ actionRelation U G a) ∧
      Equivalence ((actionRelation U G a).Rel (T := Over.mk p)) :=
    ⟨actionRelationFieldPoint_injective U G a ha p, actionRelation_rel_equivalence U G a _⟩
  have unram (f : actionRelationScheme U G ⟶ U) [Etale f.left] :
      AlgebraicGeometry.Unramified f.left :=
    ⟨fun x ↦ ((etaleAt_iff_smoothAt_and_unramifiedAt f.left x).mp
      ((etale_iff_forall_etaleAt f.left).mp inferInstance x)).2⟩
  have : AlgebraicGeometry.Unramified (actionRelation U G a).source.left := unram _
  have : AlgebraicGeometry.Unramified (actionRelation U G a).target.left := unram _
  obtain ⟨c', hct', hcs'⟩ := actionRelation_comp_exists U G a
  have : IsEquivalenceRelation (actionRelation U G a).target
      (actionRelation U G a).source :=
    isEquivalenceRelation_of_unramified
      (actionRelation U G a) hpoints
      (actionRelationIdentity U G)
      (by rw [ht]; exact actionRelationIdentity_target U G a)
      (by rw [hs]; exact actionRelationIdentity_source U G)
      (actionRelationInverse U G a)
      (by rw [ht, hs]; exact actionRelationInverse_target U G a)
      (by rw [hs, ht]; exact actionRelationInverse_source U G a)
      c' hct' hcs'
  exact ⟨⟩

variable (B : BigFppfSite.{u}) (hS : B.Contains S)
variable (V : BigFppfOver B S hS)

/-- The scheme over `S` underlying an object of the big fppf site of `S`. -/
abbrev underlyingOver : Over S := (Over.post B.inclusion).obj V

section SiteRelation

variable (hR : B.Contains (actionRelationScheme (underlyingOver B hS V) G).left)

/-- The scheme `R` as an object of a big fppf site that contains it. -/
def siteActionRelationScheme : BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk
    (actionRelationScheme (underlyingOver B hS V) G).hom : B.obj hR ⟶ B.obj hS)

/-- The target `R ⟶ V` in the big fppf site of `S`. -/
def siteActionRelationTarget (a : G →* Aut (underlyingOver B hS V)) :
    siteActionRelationScheme G B hS V hR ⟶ V :=
  Over.homMk (ObjectProperty.homMk
    (actionRelationTarget (underlyingOver B hS V) G a).left) (by
      apply ObjectProperty.hom_ext
      exact (actionRelationTarget (underlyingOver B hS V) G a).w)

/-- The source `R ⟶ V` in the big fppf site of `S`. -/
def siteActionRelationSource :
    siteActionRelationScheme G B hS V hR ⟶ V :=
  Over.homMk (ObjectProperty.homMk
    (actionRelationSource (underlyingOver B hS V) G).left) (by
      apply ObjectProperty.hom_ext
      exact (actionRelationSource (underlyingOver B hS V) G).w)

end SiteRelation

end AlgebraicGeometry.Space
