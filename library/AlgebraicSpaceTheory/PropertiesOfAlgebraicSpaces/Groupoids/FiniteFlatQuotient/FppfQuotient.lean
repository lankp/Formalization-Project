/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/FppfQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleFieldAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import Preliminaries.CommutativeAlgebra.Ideal.FinitePrimeAvoidance
public import Preliminaries.SitesAndSheaves.LocallySurjectiveCoproduct
public import Preliminaries.SitesAndSheaves.Representable.CoproductYonedaDesc
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Unramified.Examples.OverField
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.InvariantAffineCover
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.RestrictionAffineQuotient
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpen
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The quotient of a finite locally free groupoid scheme by a scheme

Let $(U, R, s, t, c)$ be a groupoid scheme over a scheme $S$ such that $s$ and $t$ are finite
locally free and $(t, s)$ is an equivalence relation. If every nonempty closed subset of $U$
contains a point whose equivalence class lies in an affine open, then the fppf quotient sheaf
$U/R$ is represented by a scheme.

## Main results

* `AlgebraicGeometry.GroupoidScheme.exists_schemeQuotient`: the scheme that represents $U/R$.
* `AlgebraicGeometry.GroupoidScheme.exists_schemeQuotient_of_isFiniteLocallyFree_relation`: the
  quotient by a finite locally free equivalence relation.
* `AlgebraicGeometry.GroupoidScheme.exists_chart_of_isInvariantAffineOpen`: the open subspace of
  $U/R$ that belongs to an invariant affine open of $U$.

## References

* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Groupoids DCAG.Morphisms

universe u v

namespace AlgebraicGeometry.GroupoidScheme

/-- The object scheme $U$ of a groupoid scheme, as an object of the big fppf site. -/
abbrev objectsSite (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (G : GroupoidScheme S) (hU : B.Contains G.objects.left) : BigFppfOver B S hS :=
  siteObject B S hS hU G.objects.hom

/-- The functor of points of $U$ on the big fppf site is the presheaf that $U$ represents. -/
noncomputable abbrev objectsPointsIso (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (G : GroupoidScheme S) (hU : B.Contains G.objects.left) :
    DCAG.Groupoids.points (Over.post (X := B.obj hS) B.inclusion) G.objects ≅
      yoneda.obj (objectsSite B S hS G hU) :=
  DCAG.Groupoids.pointsYonedaIso (Over.post B.inclusion) (objectsSite B S hS G hU)

/-- The projection of $U$ onto the fppf quotient sheaf $U/R$. -/
noncomputable abbrev yonedaToQuotientSheaf (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (G : GroupoidScheme S) (hU : B.Contains G.objects.left) :
    yoneda.obj (objectsSite B S hS G hU) ⟶
      (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
        (groupoidPreRelation G)).obj :=
  (objectsPointsIso B S hS G hU).inv ≫
    toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) (groupoidPreRelation G)

private instance isEquivalenceRelation_groupoidPreRelation {S : Scheme.{u}}
    (G : GroupoidScheme S) [h : IsEquivalenceRelation G.target G.source] :
    IsEquivalenceRelation (groupoidPreRelation G).target (groupoidPreRelation G).source := by
  rwa [groupoidPreRelation_target, groupoidPreRelation_source]

private theorem whiskerLeft_map_comp_pointsYonedaIso_hom {C : Type v} [Category.{u} C]
    {S : Scheme.{u}} (Φ : C ⥤ Over S) [Φ.Full] [Φ.Faithful] {X Y : C} (a : X ⟶ Y) :
    Φ.op.whiskerLeft (yoneda.map (Φ.map a)) ≫ (DCAG.Groupoids.pointsYonedaIso Φ Y).hom =
      (DCAG.Groupoids.pointsYonedaIso Φ X).hom ≫ yoneda.map a := by
  rw [← Iso.inv_comp_eq, Space.pointsYonedaIso_inv_comp, Functor.preimage_map]

/-- A morphism of groupoid schemes $H → G$ that is Cartesian over the sources and an open
immersion on quotient sheaves gives, for a scheme $M$ representing the quotient of $H$, an open
immersion of $M$ into the quotient sheaf of $G$. -/
private theorem exists_isPullback_yonedaToQuotientSheaf (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {H G : GroupoidScheme S} [IsEquivalenceRelation H.target H.source]
    [IsEquivalenceRelation G.target G.source] (hH : B.Contains H.objects.left)
    (hG : B.Contains G.objects.left) (r : H.arrows ⟶ G.arrows)
    (v : objectsSite B S hS H hH ⟶ objectsSite B S hS G hG) {M : BigFppfOver B S hS}
    (c : objectsSite B S hS H hH ⟶ M)
    (hs : r ≫ (groupoidPreRelation G).source =
      (groupoidPreRelation H).source ≫ (Over.post B.inclusion).map v)
    (ht : r ≫ (groupoidPreRelation G).target =
      (groupoidPreRelation H).target ≫ (Over.post B.inclusion).map v)
    (hcart : IsPullback r H.source G.source ((Over.post B.inclusion).map v))
    (hflf : IsFiniteLocallyFree ((Over.post B.inclusion).map c).left)
    (hsurj : Surjective ((Over.post B.inclusion).map c).left)
    (hpb : IsPullback H.target H.source ((Over.post B.inclusion).map c)
      ((Over.post B.inclusion).map c))
    (hopen : Space.IsOpenImmersion B S hS (quotientSheafMap (BigFppfOver.topology B S hS)
      (Over.post B.inclusion) (groupoidPreRelation H) (groupoidPreRelation G) r
      ((Over.post B.inclusion).map v) hs ht).hom) :
    ∃ f : yoneda.obj M ⟶ (quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) (groupoidPreRelation G)).obj,
      (openImmersionOver B S hS).presheaf f ∧
        IsPullback (yoneda.map c) (yoneda.map v) f (yonedaToQuotientSheaf B S hS G hG) := by
  have hw : (groupoidPreRelation H).target ≫ (Over.post B.inclusion).map c =
      (groupoidPreRelation H).source ≫ (Over.post B.inclusion).map c := by
    simpa only [groupoidPreRelation_target, groupoidPreRelation_source] using hpb.w
  have := isIso_quotientSheafToPoints_of_isPullback B S hS H _ hflf hsurj hpb hw
  let θ := (sheafToPresheaf (BigFppfOver.topology B S hS) (Type u)).mapIso (asIso
    (quotientSheafToPoints (BigFppfOver.topology B S hS) (Over.post B.inclusion)
      (groupoidPreRelation H) _ hw
      (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS _)))
  let PM := DCAG.Groupoids.pointsYonedaIso (Over.post B.inclusion) M
  have hθ : toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
      (groupoidPreRelation H) ≫ θ.hom =
        (Over.post B.inclusion).op.whiskerLeft (yoneda.map ((Over.post B.inclusion).map c)) :=
    toQuotientSheaf_comp_quotientSheafToPoints _ _ _ _ hw _
  have hcart' := isPullback_toQuotientSheaf (BigFppfOver.topology B S hS)
    (Over.post B.inclusion) (groupoidPreRelation H) (groupoidPreRelation G) r _ hs ht
    (by simpa only [groupoidPreRelation_source] using hcart)
    (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS H.objects)
    (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS G.objects)
  refine ⟨PM.inv ≫ θ.inv ≫ _, MorphismProperty.RespectsIso.precomp _ PM.inv _
    (MorphismProperty.RespectsIso.precomp _ θ.inv _ hopen),
    hcart'.of_iso (objectsPointsIso B S hS H hH) (θ ≪≫ PM) (objectsPointsIso B S hS G hG)
      (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · rw [Iso.trans_hom, ← Category.assoc, hθ]
    exact whiskerLeft_map_comp_pointsYonedaIso_hom _ c
  · exact whiskerLeft_map_comp_pointsYonedaIso_hom _ v
  · simp
  · simp

/-- Over an invariant open, the arrows of the restricted groupoid are the arrows of the groupoid
whose source lies in it. -/
private theorem isPullback_restrict_hom {S : Scheme.{u}} (G : GroupoidScheme S) {W : Over S}
    (g : W ⟶ G.objects) [IsOpenImmersion g.left] (hg : IsInvariantSet G (Set.range g.left.base)) :
    IsPullback (restrict G g).hom.mapArrows (restrict G g).groupoid.source G.source
      (restrict G g).hom.mapObjects := by
  rw [Restriction.mapArrows_eq, Restriction.source_eq, Restriction.mapObjects_eq]
  refine (isPullback_restrictionArrowsToArrows_of_isInvariantSet G g hg).of_iso
    (eqToIso (restrict G g).arrows_eq.symm) (Iso.refl _) (eqToIso (restrict G g).objects_eq.symm)
    (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp

private theorem isOpenImmersion_restrict_hom {S : Scheme.{u}} (G : GroupoidScheme S) {W : Over S}
    (g : W ⟶ G.objects) [IsOpenImmersion g.left] :
    IsOpenImmersion (restrict G g).hom.mapObjects.left ∧
      Set.range (restrict G g).hom.mapObjects.left.base = Set.range g.left.base := by
  have h : (restrict G g).hom.mapObjects.left =
      ((Over.forget S).mapIso (eqToIso (restrict G g).objects_eq)).hom ≫ g.left :=
    congrArg Over.Hom.left (restrict G g).mapObjects_eq
  rw [h]
  exact ⟨inferInstance, (Scheme.Hom.surjective _).range_comp g.left⟩

/-- Let $V$ be an invariant affine open of $U$. There are a scheme $X$ over $S$, no larger than
$U$, a finite locally free surjection $c : V → X$ and an open immersion $f : X → U/R$ such that
the square of $c$, the inclusion $v$ of $V$, $f$ and the projection $U → U/R$ is Cartesian. -/
theorem exists_chart_of_isInvariantAffineOpen (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (G : GroupoidScheme S) [IsFiniteLocallyFree G.source.left]
    [IsEquivalenceRelation G.target G.source] (hU : B.Contains G.objects.left)
    (V : G.objects.left.Opens) (hVinv : IsInvariantOpen G V) (hVaff : IsAffineOpen V) :
    ∃ (Vo Xo : BigFppfOver B S hS) (v : Vo ⟶ objectsSite B S hS G hU) (c : Vo ⟶ Xo)
      (f : yoneda.obj Xo ⟶ (quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) (groupoidPreRelation G)).obj),
      ((BigFppfOver.toScheme B S hS).obj Xo).size ≤ G.objects.left.size ∧
        IsOpenImmersion ((BigFppfOver.toScheme B S hS).map v) ∧
        Set.range ((BigFppfOver.toScheme B S hS).map v).base = (V : Set G.objects.left) ∧
        (openImmersionOver B S hS).presheaf f ∧
        IsFiniteLocallyFree ((Over.post B.inclusion).map c).left ∧
        Surjective ((Over.post B.inclusion).map c).left ∧
        IsPullback (yoneda.map c) (yoneda.map v) f
          (yonedaToQuotientSheaf B S hS G hU) := by
  let g : Over.mk (V.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk V.ι rfl
  have : IsOpenImmersion g.left := inferInstanceAs (IsOpenImmersion V.ι)
  have hinv : IsInvariantSet G (Set.range g.left.base) := V.range_ι.symm ▸ hVinv
  obtain ⟨A, _, q, π, hA, hflf, hsurj, hpb⟩ :=
    exists_affineQuotient_of_isInvariantOpen G V hVinv hVaff g rfl
  have hA' := hA.trans (Scheme.size_coe_opens_le G.objects.left V)
  have hV : B.Contains (restrict G g).groupoid.objects.left := by
    rw [(restrict G g).objects_eq]
    exact (Scheme.size_coe_opens_le G.objects.left V).trans_lt hU
  obtain ⟨v, hv⟩ : ∃ v : objectsSite B S hS _ hV ⟶ objectsSite B S hS G hU,
      (Over.post B.inclusion).map v = (restrict G g).hom.mapObjects :=
    (Over.post B.inclusion).map_surjective _
  obtain ⟨c, rfl⟩ : ∃ c : objectsSite B S hS _ hV ⟶ siteObject B S hS (hA'.trans_lt hU) q,
      (Over.post B.inclusion).map c = π := (Over.post B.inclusion).map_surjective _
  obtain ⟨f, hf, hsq⟩ := exists_isPullback_yonedaToQuotientSheaf B S hS hV hU
    (restrict G g).hom.mapArrows v c
    (by rw [hv, groupoidPreRelation_source, groupoidPreRelation_source]
        exact (restrict G g).hom.map_source)
    (by rw [hv, groupoidPreRelation_target, groupoidPreRelation_target]
        exact (restrict G g).hom.map_target)
    (hv ▸ isPullback_restrict_hom G g hinv) hflf hsurj hpb
    (by simpa only [hv] using
      isOpenImmersion_restrictionQuotientMap_of_isInvariantSet B S hS G g hinv)
  have hW := isOpenImmersion_restrict_hom G g
  rw [← hv] at hW
  exact ⟨_, _, v, c, f, hA', hW.1, hW.2.trans V.range_ι, hf, hflf, hsurj, hsq⟩

private instance (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) := by
  dsimp only [BigFppfOver.toScheme]
  infer_instance

private theorem isPullback_map_toScheme_of_iso {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V X U Y : BigFppfOver B S hS}
    {c : V ⟶ X} {v : V ⟶ U} {f : yoneda.obj X ⟶ F} {q : yoneda.obj U ⟶ F}
    (h : IsPullback (yoneda.map c) (yoneda.map v) f q) (e : F ≅ yoneda.obj Y) {g : X ⟶ Y}
    {p : U ⟶ Y} (hg : f ≫ e.hom = yoneda.map g) (hp : yoneda.map p = q ≫ e.hom) :
    IsPullback ((BigFppfOver.toScheme B S hS).map c) ((BigFppfOver.toScheme B S hS).map v)
      ((BigFppfOver.toScheme B S hS).map g) ((BigFppfOver.toScheme B S hS).map p) :=
  .map _ <| .of_map_of_faithful yoneda <| h.of_iso (.refl _) (.refl _) (.refl _) e (by simp)
    (by simp) (by simpa using hg) (by simpa using hp.symm)

/-- The projection $U → U/R$ followed by an isomorphism onto a representable presheaf has the
kernel pair $(t, s)$. -/
private theorem isPullback_map_of_iso_quotientSheaf (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (G : GroupoidScheme S) [IsFiniteLocallyFree G.source.left]
    [IsEquivalenceRelation G.target G.source] (hU : B.Contains G.objects.left)
    {Y : BigFppfOver B S hS} (p : objectsSite B S hS G hU ⟶ Y)
    (e : (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
      (groupoidPreRelation G)).obj ≅ yoneda.obj Y)
    (hp : yoneda.map p = yonedaToQuotientSheaf B S hS G hU ≫ e.hom) :
    IsPullback G.target G.source ((Over.post B.inclusion).map p)
      ((Over.post B.inclusion).map p) := by
  have : AlgebraicGeometry.IsFinite G.source.left :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp inferInstance).1
  let R : BigFppfOver B S hS := siteObject B S hS
    ((Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact G.source.left).trans_lt hU)
    G.arrows.hom
  obtain ⟨t, ht⟩ : ∃ t : R ⟶ objectsSite B S hS G hU, (Over.post B.inclusion).map t = G.target :=
    (Over.post B.inclusion).map_surjective _
  obtain ⟨s, hs⟩ : ∃ s : R ⟶ objectsSite B S hS G hU, (Over.post B.inclusion).map s = G.source :=
    (Over.post B.inclusion).map_surjective _
  have hp' : toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
      (groupoidPreRelation G) ≫ e.hom =
      (objectsPointsIso B S hS G hU).hom ≫ yoneda.map p := by
    simp only [hp, yonedaToQuotientSheaf, Category.assoc, Iso.hom_inv_id_assoc]
  have h : IsPullback (yoneda.map t) (yoneda.map s) (yoneda.map p) (yoneda.map p) := by
    refine (isPullback_toQuotientSheaf_self (BigFppfOver.topology B S hS) (Over.post B.inclusion)
      (groupoidPreRelation G)
      (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS G.arrows)
      (BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS G.objects)).of_iso
      (DCAG.Groupoids.pointsYonedaIso (Over.post B.inclusion) R)
      (objectsPointsIso B S hS G hU) (objectsPointsIso B S hS G hU) e ?_ ?_ hp' hp'
    · rw [DCAG.Groupoids.targetMap, groupoidPreRelation_target, ← ht]
      exact whiskerLeft_map_comp_pointsYonedaIso_hom (Over.post B.inclusion) t
    · rw [DCAG.Groupoids.sourceMap, groupoidPreRelation_source, ← hs]
      exact whiskerLeft_map_comp_pointsYonedaIso_hom (Over.post B.inclusion) s
  rw [← ht, ← hs]
  exact .of_map_of_faithful (Over.forget S)
    ((IsPullback.of_map_of_faithful yoneda h).map (BigFppfOver.toScheme B S hS))

/-- A property of morphisms that is Zariski local at the target holds for $p$ if it holds for
the base changes of $p$ to a covering family of open immersions. -/
private theorem of_isPullback_of_isOpenImmersion (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] {ι : Type u} {X Y : Scheme.{u}} {p : X ⟶ Y}
    {U V : ι → Scheme.{u}} {a : ∀ i, U i ⟶ X} {c : ∀ i, U i ⟶ V i} {g : ∀ i, V i ⟶ Y}
    [∀ i, IsOpenImmersion (g i)] (h : ∀ i, IsPullback (c i) (a i) (g i) p)
    (hg : ⨆ i, (g i).opensRange = ⊤) (hc : ∀ i, P (c i)) : P p := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hg fun i ↦
    (P.arrow_mk_iso_iff (morphismRestrictOpensRange p (g i))).mpr ?_
  rw [← P.cancel_left_of_respectsIso (h i).flip.isoPullback.hom, IsPullback.isoPullback_hom_snd]
  exact hc i

/-- Charts of $U/R$ that belong to a covering of $U$ cover $U/R$. -/
private theorem isLocallySurjective_sigmaDesc_of_isPullback (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (G : GroupoidScheme S) (hU : B.Contains G.objects.left) {ι : Type u}
    {V X : ι → BigFppfOver B S hS} {v : ∀ i, V i ⟶ objectsSite B S hS G hU}
    {c : ∀ i, V i ⟶ X i} {f : ∀ i, yoneda.obj (X i) ⟶ (quotientSheaf
      (BigFppfOver.topology B S hS) (Over.post B.inclusion) (groupoidPreRelation G)).obj}
    (h : ∀ i, IsPullback (yoneda.map (c i)) (yoneda.map (v i)) (f i)
      (yonedaToQuotientSheaf B S hS G hU))
    (hv : Sieve.ofArrows V v ∈ BigFppfOver.topology B S hS (objectsSite B S hS G hU)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Limits.Sigma.desc f) := by
  have := isLocallySurjective_toQuotientSheaf (BigFppfOver.topology B S hS)
    (Over.post B.inclusion) (groupoidPreRelation G)
  exact Presheaf.isLocallySurjective_sigmaDesc_of_fac _ f _ _ (yonedaToQuotientSheaf B S hS G hU)
    (isLocallySurjective_coprodYonedaDesc _ V _ v hv) (Presheaf.isLocallySurjective_comp _ _ _)
    fun i ↦ (h i).w

/-- The invariant affine opens of the object scheme of a groupoid scheme. -/
abbrev invariantAffineIndex {S : Scheme.{u}} (G : GroupoidScheme S) : Type u :=
  {W : G.objects.left.affineOpens // IsInvariantOpen G (W : G.objects.left.Opens)}

private theorem iSup_invariantAffineIndex {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (h : HasAffineOrbitInEveryClosed G) :
    ⨆ i : invariantAffineIndex G, (i : G.objects.left.Opens) = ⊤ := by
  obtain ⟨V, hVaff, hVinv, -, hV⟩ := exists_invariantAffineOpen_iSup_eq_top G h
  rw [eq_top_iff, ← hV]
  exact iSup_le fun x ↦ le_iSup (fun i : invariantAffineIndex G ↦ (i : G.objects.left.Opens))
    ⟨⟨V x, hVaff x⟩, hVinv x⟩

private theorem exists_schemeQuotient_aux {B : BigFppfSite.{u}} {S : Scheme.{u}}
    (hS : B.Contains S) {G : GroupoidScheme S} [IsFiniteLocallyFree (Over.Hom.left G.source)]
    [IsEquivalenceRelation G.target G.source] (hU : B.Contains G.objects.left)
    [Nonempty (invariantAffineIndex G)]
    (hι : Cardinal.mk (invariantAffineIndex G) ≤ G.objects.left.size)
    {V X : invariantAffineIndex G → BigFppfOver B S hS}
    {v : (i : invariantAffineIndex G) → V i ⟶ objectsSite B S hS G hU}
    {c : (i : invariantAffineIndex G) → V i ⟶ X i} {f : (i : invariantAffineIndex G) →
      yoneda.obj (X i) ⟶
        (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
            (groupoidPreRelation G)).obj} (hX : ∀ (i : invariantAffineIndex G),
      ((BigFppfOver.toScheme B S hS).obj (X i)).size ≤ G.objects.left.size)
    [hflf : ∀ (i : invariantAffineIndex G),
      IsFiniteLocallyFree (Over.Hom.left ((Over.post B.inclusion).map (c i)))]
    [hsurj : ∀ (i : invariantAffineIndex G),
      Surjective (Over.Hom.left ((Over.post B.inclusion).map (c i)))]
    (hsq : ∀ (i : invariantAffineIndex G),
      IsPullback (yoneda.map (c i)) (yoneda.map (v i)) (f i) (yonedaToQuotientSheaf B S hS G hU))
    {Y : BigFppfOver B S hS}
    {e : (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
          (groupoidPreRelation G)).obj ≅
      yoneda.obj Y} {g : (i : invariantAffineIndex G) → X i ⟶ Y}
    (hfg : ∀ (i : invariantAffineIndex G), f i ≫ e.hom = yoneda.map (g i))
    [∀ (i : invariantAffineIndex G), IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i))]
    (hgcov : ∀ (y : ↥((BigFppfOver.toScheme B S hS).obj Y)),
      ∃ (i : invariantAffineIndex G), y ∈ Set.range ⇑((BigFppfOver.toScheme B S hS).map (g i))) :
    ∃ (M : Over S) (p : G.objects ⟶ M) (hp :
      (groupoidPreRelation G).target ≫ p = (groupoidPreRelation G).source ≫ p) (hM :
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) (points (Over.post B.inclusion) M)),
      M.left.size ≤ G.objects.left.size ∧
        IsFiniteLocallyFree (Over.Hom.left p) ∧
          Surjective (Over.Hom.left p) ∧
            IsPullback G.target G.source p p ∧
              IsIso
                (quotientSheafToPoints (BigFppfOver.topology B S hS) (Over.post B.inclusion)
                  (groupoidPreRelation G) p hp hM) := by
  classical
  obtain ⟨p, hp⟩ := yoneda.map_surjective (yonedaToQuotientSheaf B S hS G hU ≫ e.hom)
  have hpb := isPullback_map_of_iso_quotientSheaf B S hS G hU p e hp
  have hsq' (i) := isPullback_map_toScheme_of_iso (hsq i) e (hfg i) hp
  have hY : ⨆ i, ((BigFppfOver.toScheme B S hS).map (g i)).opensRange = ⊤ :=
    eq_top_iff.2 fun y _ ↦ TopologicalSpace.Opens.mem_iSup.2 (hgcov y)
  have hflfp := of_isPullback_of_isOpenImmersion @IsFiniteLocallyFree hsq' hY hflf
  have hsurjp := of_isPullback_of_isOpenImmersion @Surjective hsq' hY hsurj
  refine ⟨_, (Over.post B.inclusion).map p, ?_,
    BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS _,
    (Scheme.size_le_of_iSup_eq_top _ hY).trans (max_le hι (ciSup_le' fun i ↦ ?_)), hflfp, hsurjp,
    hpb, isIso_quotientSheafToPoints_of_isPullback B S hS G _ hflfp hsurjp hpb _⟩
  · simpa only [groupoidPreRelation_target, groupoidPreRelation_source] using hpb.w
  · exact (Scheme.size_congr
      ((BigFppfOver.toScheme B S hS).map (g i)).isoOpensRange).symm.trans_le (hX i)

/-- Let $(U, R, s, t, c)$ be a groupoid scheme over $S$ such that $s$ and $t$ are finite locally
free, $(t, s)$ is an equivalence relation, and every nonempty closed subset of $U$ contains a
point whose equivalence class lies in an affine open. Then there are a scheme $M$ over $S$, no
larger than $U$, and a finite locally free surjection $p : U → M$ with kernel pair $(t, s)$, and
$M$ represents the fppf quotient sheaf $U/R$. -/
@[stacks 07S6, sga "3 V 4.1" "(iv)"]
theorem exists_schemeQuotient (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] (hU : B.Contains G.objects.left)
    (h3 : HasAffineOrbitInEveryClosed G) :
    ∃ (M : Over S) (p : G.objects ⟶ M)
      (hp : (groupoidPreRelation G).target ≫ p = (groupoidPreRelation G).source ≫ p)
      (hM : Presheaf.IsSheaf (BigFppfOver.topology B S hS)
        (points (Over.post B.inclusion) M)),
      M.left.size ≤ G.objects.left.size ∧ IsFiniteLocallyFree p.left ∧ Surjective p.left ∧
        IsPullback G.target G.source p p ∧
        IsIso (quotientSheafToPoints (BigFppfOver.topology B S hS) (Over.post B.inclusion)
          (groupoidPreRelation G) p hp hM) := by
  classical
  have : Nonempty (invariantAffineIndex G) :=
    ⟨⟨⟨⊥, isAffineOpen_bot _⟩, fun r hr ↦ absurd hr (by simp)⟩⟩
  have hι : Cardinal.mk (invariantAffineIndex G) ≤ G.objects.left.size :=
    (Cardinal.mk_subtype_le _).trans (Scheme.mk_affineOpens_le_size G.objects.left)
  choose V X v c f hX hv hrange hf hflf hsurj hsq using fun i : invariantAffineIndex G ↦
    exists_chart_of_isInvariantAffineOpen B S hS G hU (i : G.objects.left.Opens) i.2 i.1.2
  have hcov (x : G.objects.left) :
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (v i)).base := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((iSup_invariantAffineIndex G h3).symm ▸ TopologicalSpace.Opens.mem_top x)
    exact ⟨i, (hrange i).symm ▸ hi⟩
  obtain ⟨Y, e, g, hfg, hg, hgcov⟩ := exists_representing_cover_of_openCharts_of_size_le
    (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
      (groupoidPreRelation G)).property hf (isLocallySurjective_sigmaDesc_of_isPullback B S hS G hU
        hsq (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS v hv hcov))
    (hι.trans_lt hU) hU hX
  exact exists_schemeQuotient_aux hS hU hι hX hsq hfg hgcov

/-- Let $t, s : R → U$ be finite locally free morphisms of schemes over $S$ that form an
equivalence relation, such that every finite set of points of $U$ lies in an affine open. Then
there are a scheme $M$ over $S$, no larger than $U$, and a finite locally free surjection
$π : U → M$ with kernel pair $(t, s)$. -/
theorem exists_schemeQuotient_of_isFiniteLocallyFree_relation (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S)
    {R U : Over S} (t s : R ⟶ U)
    (hflft : IsFiniteLocallyFree t.left) (hflfs : IsFiniteLocallyFree s.left)
    (hrel : IsEquivalenceRelation t s) (hUc : B.Contains U.left)
    (haff : ∀ E : Set U.left, E.Finite → ∃ O : U.left.Opens, IsAffineOpen O ∧ E ⊆ O) :
    ∃ (M : Over S) (π : U ⟶ M), M.left.size ≤ U.left.size ∧
      IsFiniteLocallyFree π.left ∧ Surjective π.left ∧ IsPullback t s π π := by
  have : IsEquivalenceRelation (PreRelation.target (prod.lift t s : PreRelation R U))
      (PreRelation.source (prod.lift t s : PreRelation R U)) := by
    simpa [PreRelation.target, PreRelation.source] using hrel
  obtain ⟨G, ⟨hU, hR, hs, ht⟩, -⟩ :=
    existsUnique_groupoidScheme_of_isEquivalenceRelation (prod.lift t s : PreRelation R U)
  subst hU hR
  obtain rfl : G.source = s := by simpa [PreRelation.source] using hs
  obtain rfl : G.target = t := by simpa [PreRelation.target] using ht
  have : AlgebraicGeometry.IsFinite G.source.left :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp hflfs).1
  obtain ⟨M, p, -, -, hM, hflf, hsurj, hpb, -⟩ := exists_schemeQuotient B S hS G hUc <|
    hasAffineOrbitInEveryClosed_of_forall fun x ↦ by
      obtain ⟨O, hO, hxO⟩ := haff (G.target.left '' (G.source.left ⁻¹' {x}))
        ((G.source.left.finite_preimage_singleton x).image _)
      exact ⟨O, hO, fun r hr ↦ hxO ⟨r, hr, rfl⟩⟩
  exact ⟨M, p, hM, hflf, hsurj, hpb⟩

end AlgebraicGeometry.GroupoidScheme

end
