/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RestrictedQuotientOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import SchemeTheory.Schemes.Points.FieldValued
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.GroupoidRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.TopologiesOnSchemes.Fppf.PointsLocallySurjective

/-!
# The quotient by a restricted fppf equivalence relation

Let `j : R ⟶ U ×_S U` be an equivalence relation over a scheme `S` whose two maps `R ⟶ U` are
surjective, flat and locally of finite presentation.  If `g : U' ⟶ U` is flat and locally of finite
presentation and `R'` is the restriction of `R` along `g`, then the map `U'/R' ⟶ U/R` of fppf
quotient sheaves is an open immersion.

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_restrictedQuotientMap`: the statement above.

## References

* [Stacks Project, Tag 02WU](https://stacks.math.columbia.edu/tag/02WU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.Groupoids

variable {S : Scheme.{u}}

/-- A pre-relation which is an equivalence relation is that of a groupoid scheme. -/
private theorem exists_eq_groupoidPreRelation {R U : Over S} (j : PreRelation R U)
    [IsEquivalenceRelation j.target j.source] :
    ∃ (G : GroupoidScheme S) (hU : G.objects = U) (hR : G.arrows = R),
      eqToHom hR.symm ≫ groupoidPreRelation G ≫ prod.map (eqToHom hU) (eqToHom hU) = j := by
  obtain ⟨G, hU, hR, hs, ht⟩ := (existsUnique_groupoidScheme_of_isEquivalenceRelation j).exists
  refine ⟨G, hU, hR, prod.hom_ext ?_ ?_⟩
  · simpa [PreRelation.target] using ht
  · simpa [PreRelation.source] using hs

/-- A flat morphism `q : X ⟶ Y` over `S` locally of finite presentation is `k ≫ i`, with `i` an
open immersion and `k` surjective, flat and locally of finite presentation. -/
private theorem exists_fac_isOpenImmersion {X Y : Over S} (q : X ⟶ Y) [Flat q.left]
    [LocallyOfFinitePresentation q.left] :
    ∃ (W : Over S) (k : X ⟶ W) (i : W ⟶ Y), k ≫ i = q ∧ AlgebraicGeometry.IsOpenImmersion i.left ∧
      Set.range i.left.base = Set.range q.left.base ∧
      Flat k.left ∧ LocallyOfFinitePresentation k.left ∧ Surjective k.left := by
  let W : Y.left.Opens := ⟨Set.range q.left, q.left.isOpenMap.isOpen_range⟩
  have hle : (⊤ : X.left.Opens) ≤ q.left ⁻¹ᵁ W := fun x _ ↦ ⟨x, rfl⟩
  let k : X.left ⟶ W.toScheme := X.left.topIso.inv ≫ q.left.resLE W ⊤ hle
  have hk : k ≫ W.ι = q.left := by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, X.left.toIso_inv_ι_assoc]
  have hW : Set.range W.ι = Set.range q.left := W.range_ι
  have hw : k ≫ W.ι ≫ Y.hom = X.hom := by rw [reassoc_of% hk, Over.w q]
  refine ⟨Over.mk (W.ι ≫ Y.hom), Over.homMk k hw, Over.homMk W.ι rfl, ?_,
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion W.ι), hW, inferInstanceAs (Flat k),
    inferInstanceAs (LocallyOfFinitePresentation k), ⟨fun y ↦ ?_⟩⟩
  · ext1
    exact hk
  · obtain ⟨x, hx⟩ : W.ι y ∈ Set.range q.left := hW ▸ ⟨y, rfl⟩
    refine ⟨x, W.ι.isOpenEmbedding.injective ?_⟩
    rw [← hx, ← hk]
    exact (Scheme.Hom.comp_apply _ _ _).symm

/-- The sheafification of a locally surjective morphism of presheaves is locally surjective. -/
private theorem isLocallySurjective_presheafToSheaf_map {C : Type*} [Category* C]
    {J : GrothendieckTopology C} [HasSheafify J (Type u)] {F G : Cᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (hp : Presheaf.IsLocallySurjective J p) :
    Sheaf.IsLocallySurjective ((presheafToSheaf J (Type u)).map p) := by
  change Presheaf.IsLocallySurjective J (sheafifyMap J p)
  rw [← Presheaf.comp_isLocallySurjective_iff J (toSheafify J F), ← toSheafify_naturality]
  infer_instance

/-- Let `G` be a groupoid scheme over `S` whose source map is flat and locally of finite
presentation, and let `g : U' ⟶ U` be a flat morphism to its scheme of objects, locally of finite
presentation.  Then the map of fppf quotient sheaves which the restriction of `G` along `g` induces
is an open immersion. -/
private theorem isOpenImmersion_restrictQuotientSheafMap_groupoidPreRelation
    (B : BigFppfSite.{u}) (hS : B.Contains S)
    (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) [Flat G.source.left] [LocallyOfFinitePresentation G.source.left]
    [Flat g.left] [LocallyOfFinitePresentation g.left] :
    IsOpenImmersion B S hS
      (restrictQuotientSheafMap (BigFppfOver.topology B S hS)
        (Over.post (X := B.obj hS) B.inclusion) (groupoidPreRelation G) g).hom := by
  have : Flat (pullback.snd g G.target).left := by
    rw [← overPullbackLeftIso_hom_snd]
    infer_instance
  have : LocallyOfFinitePresentation (pullback.snd g G.target).left := by
    rw [← overPullbackLeftIso_hom_snd]
    infer_instance
  have : Flat (GroupoidScheme.restrictionReachMap G g).left :=
    inferInstanceAs (Flat ((pullback.snd g G.target).left ≫ G.source.left))
  have : LocallyOfFinitePresentation (GroupoidScheme.restrictionReachMap G g).left :=
    inferInstanceAs (LocallyOfFinitePresentation ((pullback.snd g G.target).left ≫ G.source.left))
  obtain ⟨W, k, i, hk, hi, hrange, _, _, _⟩ :=
    exists_fac_isOpenImmersion (GroupoidScheme.restrictionReachMap G g)
  have h := GroupoidScheme.isOpenImmersion_restrictionQuotientMap_of_open_image B S hS G g i k hk
    hrange (isLocallySurjective_presheafToSheaf_map _
      (isLocallySurjective_points_map_of_fppf B S hS k))
  rw [restrictionQuotientMap_factor] at h
  exact (MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.presheaf
    (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS))) _ _).1 h

variable {R U U' : Over S}

/-- **[Stacks, Tag 02WU].** Let `j : R ⟶ U ×_S U` be an equivalence relation over `S` whose two maps
`R ⟶ U` are surjective, flat and locally of finite presentation, and let `g : U' ⟶ U` be flat and
locally of finite presentation.  If `R'` is the restriction of `R` along `g`, then the map
`U'/R' ⟶ U/R` of fppf quotient sheaves is representable and an open immersion. -/
@[stacks 02WU]
theorem isOpenImmersion_restrictedQuotientMap
    (B : BigFppfSite.{u}) (hS : B.Contains S)
    (j : PreRelation R U) (g : U' ⟶ U)
    [IsEquivalenceRelation j.target j.source]
    (hs_surj : Surjective j.source.left)
    (ht_surj : Surjective j.target.left)
    (hs_flat : Flat j.source.left)
    (ht_flat : Flat j.target.left)
    (hs_lfp : LocallyOfFinitePresentation j.source.left)
    (ht_lfp : LocallyOfFinitePresentation j.target.left)
    (hg_flat : Flat g.left)
    (hg_lfp : LocallyOfFinitePresentation g.left) :
    IsOpenImmersion B S hS
      (restrictQuotientSheafMap (BigFppfOver.topology B S hS)
        (Over.post (X := B.obj hS) B.inclusion) j g).hom := by
  obtain ⟨G, rfl, rfl, hj⟩ := exists_eq_groupoidPreRelation j
  simp only [eqToHom_refl, prod.map_id_id, Category.id_comp, Category.comp_id] at hj
  subst hj
  have : Flat G.source.left := by simpa [PreRelation.source] using hs_flat
  have : LocallyOfFinitePresentation G.source.left := by simpa [PreRelation.source] using hs_lfp
  exact isOpenImmersion_restrictQuotientSheafMap_groupoidPreRelation B hS G g

end AlgebraicGeometry.Space
