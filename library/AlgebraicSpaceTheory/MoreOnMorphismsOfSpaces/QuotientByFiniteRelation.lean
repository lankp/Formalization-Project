/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineRelationRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.GroupoidSchemes.Stabilizer.ConstructingInvariantOpens
public import SchemeTheory.GroupoidSchemes.Stabilizer.FiniteFlatQuotientAffine
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpenRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionEquivalenceRelation
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Quotients of schemes by finite locally free equivalence relations

## Main results

* `DCAG.Groupoids.exists_iso_quotientSheaf_of_descent`: a sheaf that is the coequalizer of two
  morphisms `s, t : R ⟶ X` of schemes of the site is the quotient sheaf of the relation.
* `isFiniteLocallyFree_of_etale_of_isFinite`: a finite étale morphism is finite locally free.
* `Space.exists_iso_yoneda_of_kernelPair_of_affine_finiteLocallyFree`: an algebraic space with a
  surjective étale chart by an affine scheme `Z`, for which `Z ×_V Z` is affine and finite locally
  free over `Z`, is an affine scheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0233, 0262, 03BM
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace DCAG.Groupoids

variable {S : Scheme.{u}} {C : Type v} [Category.{u} C] (F : C ⥤ Over S)

/-- The morphism `yonedaToPoints` is natural. -/
theorem yonedaToPoints_naturality {X Y : C} (g : X ⟶ Y) :
    yonedaToPoints F X ≫ F.op.whiskerLeft (yoneda.map (F.map g)) =
      yoneda.map g ≫ yonedaToPoints F Y := by
  ext T h
  exact (F.map_comp h g).symm

/-- If the source of the relation `j` is `F.map s`, then `yonedaToPoints` takes the source map of
`j` to `yoneda.map s`. -/
theorem yonedaToPoints_comp_sourceMap {R X : C} (s : R ⟶ X)
    {j : PreRelation (F.obj R) (F.obj X)} (hjs : j.source = F.map s) :
    yonedaToPoints F R ≫ sourceMap F j = yoneda.map s ≫ yonedaToPoints F X := by
  rw [sourceMap, hjs]
  exact yonedaToPoints_naturality F s

/-- If the target of the relation `j` is `F.map t`, then `yonedaToPoints` takes the target map of
`j` to `yoneda.map t`. -/
theorem yonedaToPoints_comp_targetMap {R X : C} (t : R ⟶ X)
    {j : PreRelation (F.obj R) (F.obj X)} (hjt : j.target = F.map t) :
    yonedaToPoints F R ≫ targetMap F j = yoneda.map t ≫ yonedaToPoints F X := by
  rw [targetMap, hjt]
  exact yonedaToPoints_naturality F t

variable (J : GrothendieckTopology C)

/-- Let `s, t : R ⟶ X` be morphisms of a site of `S`-schemes and `j` the relation that they define.
Let `f : X ⟶ G` be a morphism to a sheaf such that each morphism to a sheaf that coequalizes `s` and
`t` factors uniquely through `f`.  Then `G` is the quotient sheaf of `j`. -/
theorem exists_iso_quotientSheaf_of_descent [HasSheafify J (Type u)] (F : C ⥤ Over S) [F.Full]
    [F.Faithful] {R X : C} (s t : R ⟶ X) {j : PreRelation (F.obj R) (F.obj X)}
    (hjs : j.source = F.map s) (hjt : j.target = F.map t)
    {G : Cᵒᵖ ⥤ Type u} (hG : Presheaf.IsSheaf J G) (f : yoneda.obj X ⟶ G)
    (hw : yoneda.map s ≫ f = yoneda.map t ≫ f)
    (hdesc : ∀ (A : Sheaf J (Type u)) (k : yoneda.obj X ⟶ A.obj),
      yoneda.map s ≫ k = yoneda.map t ≫ k → ∃! d : G ⟶ A.obj, f ≫ d = k) :
    ∃ e : G ≅ (quotientSheaf J F j).obj, f ≫ e.hom = quotientChart J F X j := by
  have hs := yonedaToPoints_comp_sourceMap F s hjs
  have ht := yonedaToPoints_comp_targetMap F t hjt
  have hchart : quotientChart J F X j = yonedaToPoints F X ≫ toQuotientSheaf J F j := rfl
  obtain ⟨q, hq, -⟩ := hdesc (quotientSheaf J F j) (quotientChart J F X j) (by
    rw [hchart, ← reassoc_of% hs, ← reassoc_of% ht, sourceMap_toQuotientSheaf])
  have hk : sourceMap F j ≫ inv (yonedaToPoints F X) ≫ f =
      targetMap F j ≫ inv (yonedaToPoints F X) ≫ f := by
    rw [← cancel_epi (yonedaToPoints F R), reassoc_of% hs, reassoc_of% ht,
      IsIso.hom_inv_id_assoc]
    exact hw
  let p := (quotientSheafDesc J F j ⟨G, hG⟩ _ hk).hom
  have hp : toQuotientSheaf J F j ≫ p = inv (yonedaToPoints F X) ≫ f :=
    toQuotientSheaf_quotientSheafDesc J F j ⟨G, hG⟩ _ hk
  have hpq : (⟨p ≫ q⟩ : quotientSheaf J F j ⟶ quotientSheaf J F j) = 𝟙 (quotientSheaf J F j) :=
    (quotientSheafDesc_unique J F j _ _ (sourceMap_toQuotientSheaf J F j) ⟨p ≫ q⟩ (by
      change toQuotientSheaf J F j ≫ p ≫ q = _
      rw [← Category.assoc, hp, Category.assoc, hq, hchart, IsIso.inv_hom_id_assoc])).trans
    (quotientSheafDesc_unique J F j _ _ (sourceMap_toQuotientSheaf J F j) (𝟙 _)
      (Category.comp_id _)).symm
  refine ⟨⟨q, p, (hdesc ⟨G, hG⟩ f hw).unique ?_ (Category.comp_id f), Sheaf.hom_ext_iff.mp hpq⟩, hq⟩
  rw [reassoc_of% hq, hchart, Category.assoc, hp, IsIso.hom_inv_id_assoc]

/-- Let `f` be the coequalizer of two morphisms `σ, τ` of sheaves of sets.  Each morphism `k` of
presheaves to a sheaf that coequalizes `σ` and `τ` factors uniquely through `f`. -/
theorem existsUnique_desc_of_isColimit {RF XF GF : Sheaf J (Type u)}
    (σ τ : RF ⟶ XF) (f : XF ⟶ GF) (w : σ ≫ f = τ ≫ f)
    (hcolim : IsColimit (Cofork.ofπ f w)) (A : Sheaf J (Type u)) (k : XF.obj ⟶ A.obj)
    (hk : σ.hom ≫ k = τ.hom ≫ k) :
    ∃! d : GF.obj ⟶ A.obj, f.hom ≫ d = k := by
  obtain ⟨d, hd, huniq⟩ :=
    Cofork.IsColimit.existsUnique hcolim (⟨k⟩ : XF ⟶ A) (Sheaf.hom_ext hk)
  exact ⟨d.hom, Sheaf.hom_ext_iff.mp hd, fun y hy ↦
    Sheaf.hom_ext_iff.mp (huniq ⟨y⟩ (Sheaf.hom_ext hy))⟩

/-- In the situation of `exists_iso_quotientSheaf_of_descent`, suppose that the quotient sheaf of
`j` is the functor of points of a scheme `V₀` of the site.  Then `G` is represented by `V₀`. -/
theorem exists_iso_yoneda_of_descent_of_represents [HasSheafify J (Type u)] (F : C ⥤ Over S)
    [F.Full] [F.Faithful] {R X : C} (s t : R ⟶ X) {j : PreRelation (F.obj R) (F.obj X)}
    (hjs : j.source = F.map s) (hjt : j.target = F.map t)
    {G : Cᵒᵖ ⥤ Type u} (hG : Presheaf.IsSheaf J G) (f : yoneda.obj X ⟶ G)
    (hw : yoneda.map s ≫ f = yoneda.map t ≫ f)
    (hdesc : ∀ (A : Sheaf J (Type u)) (k : yoneda.obj X ⟶ A.obj),
      yoneda.map s ≫ k = yoneda.map t ≫ k → ∃! d : G ⟶ A.obj, f ≫ d = k)
    (V₀ : C) (π : F.obj X ⟶ F.obj V₀) (hM : Presheaf.IsSheaf J (points F (F.obj V₀)))
    (q : quotientSheaf J F j ⟶ (⟨points F (F.obj V₀), hM⟩ : Sheaf J (Type u))) (hq : IsIso q)
    (hqfac : toQuotientSheaf J F j ≫ q.hom = F.op.whiskerLeft (yoneda.map π)) :
    ∃ (π₀ : X ⟶ V₀) (e : G ≅ yoneda.obj V₀), f ≫ e.hom = yoneda.map π₀ := by
  obtain ⟨e, he⟩ := exists_iso_quotientSheaf_of_descent J F s t hjs hjt hG f hw hdesc
  obtain ⟨π₀, rfl⟩ := F.map_surjective π
  refine ⟨π₀, e ≪≫ asIso q.hom ≪≫ (asIso (yonedaToPoints F V₀)).symm, ?_⟩
  have h : f ≫ e.hom ≫ q.hom = yoneda.map π₀ ≫ yonedaToPoints F V₀ := by
    rw [reassoc_of% he]
    exact (congrArg (yonedaToPoints F X ≫ ·) hqfac).trans (yonedaToPoints_naturality F π₀)
  simp [reassoc_of% h]

end DCAG.Groupoids

namespace AlgebraicGeometry

open DCAG.Groupoids DCAG.Morphisms

/-- A finite étale morphism is finite locally free. -/
@[ega "IV 18.2.7"]
theorem isFiniteLocallyFree_of_etale_of_isFinite {X Y : Scheme.{u}} (g : X ⟶ Y) [Etale g]
    [IsFinite g] : IsFiniteLocallyFree g :=
  (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Let `j` be an equivalence relation `R` on an affine `S`-scheme `U` with `R` affine and with
finite locally free source and target.  Its quotient sheaf is represented by an affine scheme `M`,
whose size is at most that of `U`. -/
private theorem exists_represents_quotientSheaf_of_extendsRelation {S : Scheme.{u}} {R U : Over S}
    (j : PreRelation R U) (G : GroupoidScheme S) (hExt : ExtendsRelation j G)
    [IsAffine U.left] [IsAffine R.left]
    [IsFiniteLocallyFree j.source.left] [IsFiniteLocallyFree j.target.left]
    [IsEquivalenceRelation j.target j.source] (B : BigFppfSite.{u}) (hS : B.Contains S) :
    ∃ (M : Over S) (π : U ⟶ M), IsAffine M.left ∧ M.left.size ≤ U.left.size ∧
      ∃ hM : Presheaf.IsSheaf (BigFppfOver.topology B S hS) (points (Over.post B.inclusion) M),
        ∃ q : quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j ⟶
            (⟨points (Over.post B.inclusion) M, hM⟩ :
              Sheaf (BigFppfOver.topology B S hS) (Type u)),
          IsIso q ∧
            toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j ≫ q.hom =
              (Over.post B.inclusion).op.whiskerLeft (yoneda.map π) := by
  obtain ⟨rfl, rfl, hsrc, htgt⟩ := hExt
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hsrc htgt
  have hj : j = prod.lift G.target G.source :=
    prod.hom_ext (by rw [prod.lift_fst, htgt]) (by rw [prod.lift_snd, hsrc])
  have h₁ : IsFiniteLocallyFree G.source.left := by rw [hsrc]; infer_instance
  have h₂ : IsFiniteLocallyFree G.target.left := by rw [htgt]; infer_instance
  have h₃ : IsEquivalenceRelation G.target G.source := by rw [hsrc, htgt]; infer_instance
  rw [hj]
  obtain ⟨hM, q, hq, hfac⟩ := quotientSheaf_isRepresented G B hS
  exact ⟨quotientOver G, quotientProjection G, by rw [quotientOver_left]; infer_instance,
    size_quotientOver_le G, hM, q, hq, hfac⟩

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `s, t : R ⟶ Z` be morphisms of affine schemes of the site that define an equivalence
relation with finite locally free source and target.  Let `f : Z ⟶ V` be a morphism to a sheaf such
that each morphism to a sheaf that coequalizes `s` and `t` factors uniquely through `f`.  Then `V`
is represented by an affine scheme. -/
private theorem exists_iso_yoneda_of_affine_finiteFlat_relation
    {Z R : BigFppfOver B S hS} (s t : R ⟶ Z)
    {j : PreRelation ((Over.post B.inclusion).obj R) ((Over.post B.inclusion).obj Z)}
    (hjs : j.source = (Over.post B.inclusion).map s)
    (hjt : j.target = (Over.post B.inclusion).map t)
    [hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z)]
    [hR : IsAffine ((BigFppfOver.toScheme B S hS).obj R)]
    [IsFiniteLocallyFree j.source.left] [IsFiniteLocallyFree j.target.left]
    [IsEquivalenceRelation j.target j.source] {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : Presheaf.IsSheaf (BigFppfOver.topology B S hS) V) (f : yoneda.obj Z ⟶ V)
    (hw : yoneda.map s ≫ f = yoneda.map t ≫ f)
    (hdesc : ∀ (A : Sheaf (BigFppfOver.topology B S hS) (Type u))
        (k : yoneda.obj Z ⟶ A.obj), yoneda.map s ≫ k = yoneda.map t ≫ k →
      ∃! d : V ⟶ A.obj, f ≫ d = k) :
    ∃ (V₀ : BigFppfOver B S hS) (π₀ : Z ⟶ V₀) (e : V ≅ yoneda.obj V₀),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V₀) ∧ f ≫ e.hom = yoneda.map π₀ := by
  have : IsAffine ((Over.post (X := B.obj hS) B.inclusion).obj Z).left := hZ
  have : IsAffine ((Over.post (X := B.obj hS) B.inclusion).obj R).left := hR
  obtain ⟨M, π, hMaff, hMsize, hMsheaf, q, hq, hqfac⟩ :=
    exists_represents_quotientSheaf_of_extendsRelation (S := S) j
      (groupoidSchemeOfIsEquivalenceRelation j)
      (groupoidSchemeOfIsEquivalenceRelation_extendsRelation j) B hS
  have hM : B.Contains M.left := lt_of_le_of_lt hMsize Z.left.property
  obtain ⟨π₀, e, he⟩ := exists_iso_yoneda_of_descent_of_represents
    (BigFppfOver.topology B S hS) (Over.post (X := B.obj hS) B.inclusion) s t hjs hjt hV f hw
    hdesc (Over.mk (X := B.obj hS) (Y := B.obj hM) (ObjectProperty.homMk M.hom)) π
    hMsheaf q hq hqfac
  exact ⟨_, π₀, e, hMaff, he⟩

/-- Let `V` be an algebraic space with a surjective étale chart `f : Z ⟶ V` by an affine scheme, and
let `s, t : R ⟶ Z` be the projections of `R = Z ×_V Z`.  If `R` is affine and `s` and `t` are finite
locally free, then `V` is represented by an affine scheme. -/
theorem exists_iso_yoneda_of_kernelPair_of_affine_finiteLocallyFree
    {Z R : BigFppfOver B S hS} (s t : R ⟶ Z)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Z)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj R)]
    (hs : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map s))
    (ht : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t))
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
    (f : yoneda.obj Z ⟶ V) (hR : IsPullback (yoneda.map s) (yoneda.map t) f f)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f) :
    ∃ (V₀ : BigFppfOver B S hS) (π₀ : Z ⟶ V₀) (e : V ≅ yoneda.obj V₀),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V₀) ∧ f ≫ e.hom = yoneda.map π₀ := by
  have hjt : (relation B S hS s t).target = (Over.post B.inclusion).map t := prod.lift_fst _ _
  have hjs : (relation B S hS s t).source = (Over.post B.inclusion).map s := prod.lift_snd _ _
  have h₁ : IsEquivalenceRelation (relation B S hS s t).target (relation B S hS s t).source := by
    rw [hjt, hjs]; exact isEquivalenceRelation_of_isPullback B S hS f t s hR.flip
  have h₂ : IsFiniteLocallyFree (relation B S hS s t).source.left := by rw [hjs]; exact hs
  have h₃ : IsFiniteLocallyFree (relation B S hS s t).target.left := by rw [hjt]; exact ht
  obtain ⟨hR', hZ', ⟨hcolim⟩⟩ := isCoequalizer_of_surjectiveEtale B S hS f s t hR hV hsurj hetale
  exact exists_iso_yoneda_of_affine_finiteFlat_relation B S hS s t hjs hjt hV.isSheaf f hR.w
    fun A k hk ↦ existsUnique_desc_of_isColimit (BigFppfOver.topology B S hS)
      (⟨yoneda.map s⟩ : (⟨yoneda.obj R, hR'⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶
        ⟨yoneda.obj Z, hZ'⟩)
      ⟨yoneda.map t⟩ (⟨f⟩ : (⟨yoneda.obj Z, hZ'⟩ :
        Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ ⟨V, hV.isSheaf⟩) _ hcolim A k hk

end Space

end AlgebraicGeometry
