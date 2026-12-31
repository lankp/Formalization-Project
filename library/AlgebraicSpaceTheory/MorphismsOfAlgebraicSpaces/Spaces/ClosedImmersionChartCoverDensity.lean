/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionChartCoverDensity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion

/-!
# Étale charts of a closed subspace come from the ambient space

## Main results

* `AlgebraicGeometry.Space.smallBaseChange_isCoverDense_of_isClosedImmersion`: base change of étale
  charts along a closed immersion is cover dense.

## References

* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04FW](https://stacks.math.columbia.edu/tag/04FW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 04FW**, at a point. Let `j : P ⟶ W` be a closed immersion and `q : Q ⟶ P` étale. Every
point of `Q` lies in the image of a base change `U ×_W P ⟶ Q` over `P`, with `U` affine and étale
over `W`. -/
private theorem exists_isAffine_etale_pullback {P Q W : Scheme.{u}} (j : P ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion j] (q : Q ⟶ P) [Etale q] (z : Q) :
    ∃ (U R : Scheme.{u}) (f : U ⟶ W) (a : R ⟶ U) (b : R ⟶ P) (n : R ⟶ Q),
      IsAffine U ∧ Etale f ∧ IsPullback a b f j ∧ n ≫ q = b ∧ z ∈ Set.range n := by
  obtain ⟨C, U, f, hf, he⟩ :=
    DCAG.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion.{u, u} j q
  choose e he using he
  obtain ⟨k, w, rfl⟩ := C.exists_eq z
  let O := (U k).affineOpenCover.openCover
  obtain ⟨l, y, hy⟩ := Scheme.Cover.exists_eq (O.pullback₁ (pullback.fst (f k) j)) ((e k).hom w)
  have := hf k
  have : AlgebraicGeometry.IsOpenImmersion (O.f l) := O.map_prop l
  refine ⟨O.X l, _, O.f l ≫ f k, _, _, (O.pullback₁ (pullback.fst (f k) j)).f l ≫ (e k).inv ≫ C.f k,
    isAffine_Spec _, inferInstance, IsPullback.paste_vert
      (IsPullback.of_hasPullback (pullback.fst (f k) j) (O.f l)).flip
      (IsPullback.of_hasPullback (f k) j), ?_, y, ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 (he k).symm)))
  · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy, Scheme.hom_inv_apply]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {Z X : AlgebraicSpaces B S hS}
    (i : Z ⟶ X)

/-- An étale morphism from an affine scheme to an étale chart is a morphism of étale charts, up to
isomorphism. -/
private theorem exists_smallEtale_hom {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : SmallEtale B S hS F) {U : Scheme.{u}} [IsAffine U]
    (f : U ⟶ (BigFppfOver.toScheme B S hS).obj W.1.left) [Etale f] :
    ∃ (Y : SmallEtale B S hS F) (k : Y ⟶ W)
      (e : U ≅ (BigFppfOver.toScheme B S hS).obj Y.1.left),
      e.hom ≫ (BigFppfOver.toScheme B S hS).map k.hom.left = f := by
  let m : B.obj ((Scheme.size_le_of_locallyOfFiniteType f).trans_lt W.1.left.left.property) ⟶
      W.1.left.left := B.inclusion.preimage f
  let k : Over.mk (m ≫ W.1.left.hom) ⟶ W.1.left := Over.homMk m rfl
  have hk : (BigFppfOver.toScheme B S hS).map k = f := B.inclusion.map_preimage (X := B.obj _) f
  exact ⟨⟨CostructuredArrow.mk (yoneda.map k ≫ W.1.hom),
    etale_comp_of_scheme B S hS k W.1.hom (by rwa [hk]) W.2⟩,
    ObjectProperty.homMk (CostructuredArrow.homMk k rfl), Iso.refl _, (Category.id_comp _).trans hk⟩

/-- Let `W` be an étale chart of `X` and `R` the base change along `i` of an affine scheme `U` étale
over `W`. A morphism from `R` to an object `P` over the base change of `W` is a morphism from the
base change of an étale chart of `X` over `W`, up to isomorphism. -/
private theorem exists_smallBaseChange_lift (hi : yoneda.relativelyRepresentable i.hom)
    (W : SmallEtale B S hS X.1) {P : BigFppfOver B S hS} (q : P ⟶ hi.pullback W.1.hom)
    {U R : Scheme.{u}} [IsAffine U] {f : U ⟶ (BigFppfOver.toScheme B S hS).obj W.1.left} [Etale f]
    {c : R ⟶ U} {d : R ⟶ (BigFppfOver.toScheme B S hS).obj (hi.pullback W.1.hom)}
    (hR : IsPullback c d f ((BigFppfOver.toScheme B S hS).map (hi.snd W.1.hom)))
    {n : R ⟶ (BigFppfOver.toScheme B S hS).obj P}
    (hn : n ≫ (BigFppfOver.toScheme B S hS).map q = d) :
    ∃ (Y : SmallEtale B S hS X.1) (k : Y ⟶ W) (t : hi.pullback Y.1.hom ⟶ P)
      (e : (BigFppfOver.toScheme B S hS).obj (hi.pullback Y.1.hom) ≅ R),
      t ≫ q = representablePullbackMap B S hS i hi k ∧
        (BigFppfOver.toScheme B S hS).map t = e.hom ≫ n := by
  obtain ⟨Y, k, e, rfl⟩ := exists_smallEtale_hom B S hS W f
  have hY := (representablePullbackMap_isPullback_scheme B S hS i hi k).flip
  have hR' : IsPullback (c ≫ e.hom) d ((BigFppfOver.toScheme B S hS).map k.hom.left)
      ((BigFppfOver.toScheme B S hS).map (hi.snd W.1.hom)) :=
    hR.of_iso (.refl _) e (.refl _) (.refl _) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨t, ht, htq⟩ := BigFppfOver.exists_lift_of_comp_eq B S hS q
    (representablePullbackMap B S hS i hi k) ((hY.isoIsPullback _ _ hR').hom ≫ n)
    ((Category.assoc _ _ _).trans
      ((congrArg _ hn).trans (IsPullback.isoIsPullback_hom_snd _ _ hY hR')))
  exact ⟨Y, k, t, _, htq, ht⟩

/-- Let `i : Z ⟶ X` be a closed immersion and `V` an étale chart of `Z`. Every point of `V` lies in
the image of a morphism to `V` from the base change along `i` of an étale chart of `X`. -/
private theorem exists_smallBaseChange_hom (hi : IsClosedImmersion B S hS i.hom)
    (V : SmallEtale B S hS Z.1) (x : (BigFppfOver.toScheme B S hS).obj V.1.left) :
    ∃ (Y : SmallEtale B S hS X.1) (φ : (smallBaseChange B S hS i hi.rep).obj Y ⟶ V),
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map φ.hom.left) := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨W, a, ha, ha'⟩ := X.property.exists_atlas
  let W' : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk a, ha'⟩
  let p := V.property.rep.fst' (hi.rep.fst a)
  let q := V.property.rep.snd (hi.rep.fst a)
  have hpq : IsPullback (yoneda.map p) (yoneda.map q) V.1.hom (hi.rep.fst a) :=
    V.property.rep.isPullback' _
  have : AlgebraicGeometry.IsClosedImmersion (T.map (hi.rep.snd a)) := hi.property_snd a
  have : Etale (T.map q) := V.property.property_snd _
  have : Surjective (T.map p) := MorphismProperty.of_relative_map
    (P := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) T)
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hpq.flip
      ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
        (hi.rep.isPullback a).flip ha))
  obtain ⟨z, rfl⟩ := (T.map p).surjective x
  obtain ⟨U, R, f, c, d, n, hU, hf, hR, hn, y, rfl⟩ :=
    exists_isAffine_etale_pullback (T.map (hi.rep.snd a)) (T.map q) z
  obtain ⟨Y, k, t, e, htq, ht⟩ := exists_smallBaseChange_lift B S hS i hi.rep W' q hR hn
  refine ⟨Y, ObjectProperty.homMk (CostructuredArrow.homMk (t ≫ p) ?_), e.inv y, ?_⟩
  · change yoneda.map (t ≫ p) ≫ V.1.hom = hi.rep.fst Y.1.hom
    rw [yoneda.map_comp, Category.assoc, hpq.w, ← Category.assoc, ← yoneda.map_comp, htq]
    exact hi.rep.lift_fst _ _ _
  · change T.map (t ≫ p) _ = _
    rw [Functor.map_comp, ht, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.inv_hom_apply]

/-- **Stacks 04E5, (1)**, for charts. Let `i : Z ⟶ X` be a closed immersion. Every étale chart of
`Z` is covered by base changes along `i` of étale charts of `X`. -/
@[stacks 04E5 "part (1): cover density of chart base change"]
theorem smallBaseChange_isCoverDense_of_isClosedImmersion (hi : IsClosedImmersion B S hS i.hom) :
    (smallBaseChange B S hS i hi.rep).IsCoverDense (SmallEtale.topology B S hS Z.1) := by
  refine ⟨fun V ↦ ?_⟩
  choose Y φ hφ using exists_smallBaseChange_hom B S hS i hi V
  refine (SmallEtale.topology B S hS Z.1).superset_covering ?_
    (SmallEtale.ofArrows_mem_topology B S hS Z.1
      (fun x ↦ (smallBaseChange B S hS i hi.rep).obj (Y x)) φ
      (ofArrows_mem_etalePrecoverage_iff.2
        ⟨fun x ↦ ⟨x, hφ x⟩, fun x ↦ etale_toScheme_toOver_map B S hS Z.1 (φ x)⟩))
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨x⟩
  exact Presieve.in_coverByImage _ (φ x)

end AlgebraicGeometry.Space

end
