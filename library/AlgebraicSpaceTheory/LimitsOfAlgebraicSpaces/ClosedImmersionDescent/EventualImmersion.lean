/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ClosedImmersionDescent/EventualImmersion.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ClosedImmersionDescent/AffinePullbackSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined and revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionDescent.PreimagesAndRepresentations
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Immersion

/-!
# Immersions into a limit of algebraic spaces

Let `X = lim X_i` be a directed limit of quasi-separated algebraic spaces with affine transition
morphisms, and `Y ⟶ X` an immersion from a quasi-compact algebraic space that is locally of finite
type over a base of the `X_i`.  Then `Y ⟶ X_i` is an immersion for all large `i`.  The limits of
the affine charts need not lie in the site.

## Main results

* `AlgebraicGeometry.Space.eventually_isImmersion_comp_limitπ`

## References

* [Stacks Project, Tag 0828](https://stacks.math.columbia.edu/tag/0828)
* [Stacks Project, Tag 081B](https://stacks.math.columbia.edu/tag/081B)
* [Stacks Project, Tag 03M4](https://stacks.math.columbia.edu/tag/03M4)
-/

public section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Limits of affine schemes outside the site -/

section Affine

variable {J : Type u} [Category.{u} J] {A : J ⥤ BigFppfOver B S hS}

/-- A morphism from an affine scheme of the site to an affine scheme factors through a closed
subscheme that lies in the site. -/
private theorem exists_isClosedImmersion_comp_eq {T U : Scheme.{u}} (hT : B.Contains T)
    [IsAffine T] [IsAffine U] (f : T ⟶ U) :
    ∃ (W : Scheme.{u}) (_ : B.Contains W) (k : T ⟶ W) (m : W ⟶ U),
      _root_.AlgebraicGeometry.IsClosedImmersion m ∧ k ≫ m = f := by
  let g := f ≫ U.isoSpec.hom
  have : _root_.AlgebraicGeometry.IsClosedImmersion (Spec.map (specTargetImageRingHom g)) :=
    .spec_of_surjective _ (specTargetImageRingHom_surjective g)
  refine ⟨Spec (specTargetImage g), ?_, specTargetImageFactorization g,
    Spec.map (specTargetImageRingHom g) ≫ U.isoSpec.inv, inferInstance, by simp [g]⟩
  rw [BigFppfSite.Contains, Scheme.size_of_isAffine] at hT ⊢
  exact (max_le_max_left _
    (Cardinal.mk_le_of_injective (specTargetImageFactorization_app_injective g))).trans_lt hT

/-- A morphism of schemes over `S` is a morphism of the site. -/
private theorem exists_toScheme_map_eq {T U : BigFppfOver B S hS}
    (g : (BigFppfOver.toScheme B S hS).obj T ⟶ (BigFppfOver.toScheme B S hS).obj U)
    (hg : g ≫ B.inclusion.map U.hom = B.inclusion.map T.hom) :
    ∃ h : T ⟶ U, (BigFppfOver.toScheme B S hS).map h = g :=
  ⟨Over.homMk (ObjectProperty.homMk g) (ObjectProperty.hom_ext _ hg), rfl⟩

/-- Let `U = lim A j` be a connected limit in schemes and `P` the limit of the presheaves that the
`A j` represent.  A scheme `W` of the site with a morphism `m : W ⟶ U` has a structure over `S` for
which `m` gives a morphism `W ⟶ P`. -/
private theorem exists_hom_limit [IsConnected J] {c : Cone (A ⋙ BigFppfOver.toScheme B S hS)}
    {p : Cone (A ⋙ yoneda)} (hp : IsLimit p) {W : Scheme.{u}} (hW : B.Contains W)
    (m : W ⟶ c.pt) :
    ∃ (s : W ⟶ S) (q : yoneda.obj (siteObject B S hS hW s) ⟶ p.pt)
      (g : ∀ j, siteObject B S hS hW s ⟶ A.obj j),
      ∀ j, q ≫ p.π.app j = yoneda.map (g j) ∧
        (BigFppfOver.toScheme B S hS).map (g j) = m ≫ c.π.app j ∧
        m ≫ c.π.app j ≫ B.inclusion.map (A.obj j).hom = s := by
  let F := BigFppfOver.toScheme B S hS
  let σ : A ⋙ F ⟶ (Functor.const J).obj (B.inclusion.obj (B.obj hS)) :=
    { app := fun j ↦ B.inclusion.map (A.obj j).hom
      naturality := fun i j g ↦ by
        exact (B.inclusion.map_comp _ _).symm.trans <|
          (congrArg _ (Over.w (A.map g))).trans (Category.comp_id _).symm }
  let s := m ≫ c.π.app (Classical.arbitrary J) ≫ σ.app (Classical.arbitrary J)
  have hs (j : J) : (m ≫ c.π.app j) ≫ σ.app j = s :=
    (Category.assoc _ _ _).trans <|
      congrArg (m ≫ ·) (nat_trans_from_is_connected (c.π ≫ σ) j (Classical.arbitrary J))
  choose g hg using fun j ↦ exists_toScheme_map_eq (T := siteObject B S hS hW s)
    (U := A.obj j) (m ≫ c.π.app j) (hs j)
  let k : Cone (A ⋙ yoneda) :=
    { pt := yoneda.obj (siteObject B S hS hW s)
      π := { app := fun j ↦ yoneda.map (g j)
             naturality := fun i j a ↦ by
               have h : g j = g i ≫ A.map a := F.map_injective <|
                 (hg j).trans <| (congrArg (m ≫ ·) (c.w a)).symm.trans <|
                   (Category.assoc _ _ _).symm.trans <|
                     (congrArg (· ≫ F.map (A.map a)) (hg i)).symm.trans (F.map_comp _ _).symm
               exact (Category.id_comp _).trans ((congrArg _ h).trans (yoneda.map_comp _ _)) } }
  exact ⟨s, hp.lift k, g, fun j ↦ ⟨hp.fac k j, hg j, (Category.assoc _ _ _).symm.trans (hs j)⟩⟩

/-- Let `U = lim A j` be a connected limit in schemes of affine schemes of the site and `P` the
limit of the presheaves they represent.  A morphism `T ⟶ P` from an affine scheme of the site
factors through a morphism `q : W ⟶ P` given by a closed immersion `m : W ⟶ U`. -/
private theorem exists_comp_eq_of_isLimit [IsConnected J]
    (hA : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (A.obj j)))
    {c : Cone (A ⋙ BigFppfOver.toScheme B S hS)} (hc : IsLimit c)
    {p : Cone (A ⋙ yoneda)} (hp : IsLimit p) {T : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] (x : yoneda.obj T ⟶ p.pt) :
    ∃ (W : BigFppfOver B S hS) (k : T ⟶ W) (q : yoneda.obj W ⟶ p.pt)
      (m : (BigFppfOver.toScheme B S hS).obj W ⟶ c.pt) (g : ∀ j, W ⟶ A.obj j),
      _root_.AlgebraicGeometry.IsClosedImmersion m ∧ yoneda.map k ≫ q = x ∧
        ∀ j, q ≫ p.π.app j = yoneda.map (g j) ∧
          (BigFppfOver.toScheme B S hS).map (g j) = m ≫ c.π.app j := by
  let F := BigFppfOver.toScheme B S hS
  choose x' hx' using fun j ↦ yoneda.map_surjective (Y := A.obj j) (x ≫ p.π.app j)
  let l : Cone (A ⋙ F) :=
    { pt := F.obj T
      π := { app := fun j ↦ F.map (x' j)
             naturality := fun i j a ↦ by
               have h : x' j = x' i ≫ A.map a := yoneda.map_injective <| by
                 rw [yoneda.map_comp, hx', hx', Category.assoc]
                 exact congrArg (x ≫ ·) (p.w a).symm
               exact (Category.id_comp _).trans ((congrArg _ h).trans (F.map_comp _ _)) } }
  have (j : J) : IsAffine ((A ⋙ F).obj j) := hA j
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit _ hc
  obtain ⟨W, hW, k, m, hm, hk⟩ :=
    exists_isClosedImmersion_comp_eq (T := F.obj T) T.left.property (hc.lift l)
  obtain ⟨s, q, g, hg⟩ := exists_hom_limit hp hW m
  have hkg (j : J) : k ≫ F.map (g j) = F.map (x' j) :=
    (congrArg (k ≫ ·) (hg j).2.1).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ c.π.app j) hk).trans (hc.fac l j)
  obtain ⟨k', rfl⟩ : ∃ k' : T ⟶ siteObject B S hS hW s, F.map k' = k := by
    refine exists_toScheme_map_eq _ ?_
    let j : J := Classical.arbitrary J
    have h : F.map (g j) ≫ B.inclusion.map (A.obj j).hom = s :=
      (congrArg (· ≫ _) (hg j).2.1).trans ((Category.assoc _ _ _).trans (hg j).2.2)
    exact (congrArg (k ≫ ·) h).symm.trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (hkg j)).trans <| (B.inclusion.map_comp _ _).symm.trans
        (congrArg _ (Over.w (x' j)))
  refine ⟨_, k', q, m, g, hm, hp.hom_ext fun j ↦ ?_, fun j ↦ ⟨(hg j).1, (hg j).2.1⟩⟩
  exact (Category.assoc _ _ _).trans <| (congrArg (yoneda.map k' ≫ ·) (hg j).1).trans <|
    (yoneda.map_comp _ _).symm.trans <|
      (congrArg _ (F.map_injective ((F.map_comp _ _).trans (hkg j)))).trans (hx' j)

/-- Let `W` be a scheme of the site and `q : W ⟶ P` the morphism given by a monomorphism
`m : W ⟶ U`.  Then `q` is a monomorphism. -/
private theorem mono_of_mono_toScheme {c : Cone (A ⋙ BigFppfOver.toScheme B S hS)}
    (hc : IsLimit c) {p : Cone (A ⋙ yoneda)} {W : BigFppfOver B S hS} (q : yoneda.obj W ⟶ p.pt)
    (m : (BigFppfOver.toScheme B S hS).obj W ⟶ c.pt) [Mono m] (g : ∀ j, W ⟶ A.obj j)
    (hg : ∀ j, q ≫ p.π.app j = yoneda.map (g j) ∧
      (BigFppfOver.toScheme B S hS).map (g j) = m ≫ c.π.app j) : Mono q := by
  let F := BigFppfOver.toScheme B S hS
  have key {T : BigFppfOver B S hS} (t t' : T ⟶ W) (h : yoneda.map t ≫ q = yoneda.map t' ≫ q) :
      t = t' := by
    refine F.map_injective ((cancel_mono m).1 (hc.hom_ext fun j ↦ ?_))
    have h' : t ≫ g j = t' ≫ g j := yoneda.map_injective <| by
      rw [yoneda.map_comp, yoneda.map_comp, ← (hg j).1, ← Category.assoc, h, Category.assoc]
    rw [Category.assoc, Category.assoc, ← (hg j).2]
    exact (F.map_comp _ _).symm.trans ((congrArg _ h').trans (F.map_comp _ _))
  refine ⟨fun {G} u v h ↦ ?_⟩
  ext T x
  refine key _ _ ?_
  have hx (w : G ⟶ yoneda.obj W) : yoneda.map (w.app T x) = yonedaEquiv.symm x ≫ w :=
    yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact yonedaEquiv_yoneda_map _)
  exact (congrArg (· ≫ q) (hx u)).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) h).trans <| (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ q) (hx v)).symm

/-- Let `U = lim A j` be a cofiltered limit in schemes of affine schemes of the site and `P` the
limit of the presheaves they represent.  A quasi-compact algebraic space with an immersion to `P`
is a scheme `V` of the site with an immersion to `U`. -/
private theorem exists_isImmersion_of_isLimit [IsCofiltered J]
    (hA : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (A.obj j)))
    {c : Cone (A ⋙ BigFppfOver.toScheme B S hS)} (hc : IsLimit c) {p : Cone (A ⋙ yoneda)}
    (hp : IsLimit p) {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hG : IsAlgebraicSpace B S hS G)
    (hGqc : IsQuasiCompactSpace B S hS G) (d : G ⟶ p.pt) (hd : IsImmersion B S hS d) :
    ∃ (V : BigFppfOver B S hS) (e : yoneda.obj V ≅ G)
      (v : (BigFppfOver.toScheme B S hS).obj V ⟶ c.pt) (g : ∀ j, V ⟶ A.obj j),
      _root_.AlgebraicGeometry.IsImmersion v ∧
        ∀ j, e.hom ≫ d ≫ p.π.app j = yoneda.map (g j) ∧
          (BigFppfOver.toScheme B S hS).map (g j) = v ≫ c.π.app j := by
  let F := BigFppfOver.toScheme B S hS
  have : IsConnected J := IsCofiltered.isConnected J
  obtain ⟨T, a, hT, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS G hG).1 hGqc
  replace he := (isEtale_iff_presheaf_of_yoneda B S hS a).1 he
  obtain ⟨W, k, q, m, g, hm, hk, hg⟩ := exists_comp_eq_of_isLimit hA hc hp (a ≫ d)
  have hq : Mono q := mono_of_mono_toScheme hc q m g hg
  have hps : Presheaf.IsSheaf (BigFppfOver.topology B S hS) p.pt :=
    (Presheaf.isSheaf_of_iso_iff (hp.conePointUniqueUpToIso (limit.isLimit _))).2
      (isSheaf_limit B S hS _ fun j ↦ (isAlgebraicSpace_yoneda B S hS (A.obj j)).isSheaf)
  obtain ⟨b, hb, -⟩ := existsUnique_hom_of_atlas_invariant B S hS hG.isSheaf
    (isAlgebraicSpace_yoneda B S hS W).isSheaf a hs he (yoneda.map k) fun R s t hst ↦ by
      rw [← cancel_mono q, Category.assoc, Category.assoc, hk, ← Category.assoc, hst.w,
        Category.assoc]
  have hbd : b ≫ q = d := hom_ext_of_etale_atlas B S hS hG.isSheaf hps a hs he <| by
    rw [← Category.assoc, hb, hk]
  have hbi : IsImmersion B S hS b :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 G) (snd := b) (f := d) (g := q)
        ⟨(Category.id_comp d).trans hbd.symm⟩) hd
  obtain ⟨V, n, r, hr⟩ := hbi.rep (𝟙 (yoneda.obj W))
  have hn : _root_.AlgebraicGeometry.IsImmersion (F.map n) := hbi.property _ _ _ hr
  have : IsIso r := hr.isIso_fst_of_isIso
  refine ⟨V, asIso r, F.map n ≫ m, fun j ↦ n ≫ g j, inferInstance, fun j ↦
    ⟨?_, (F.map_comp _ _).trans <|
      (congrArg (_ ≫ ·) (hg j).2).trans (Category.assoc _ _ _).symm⟩⟩
  rw [asIso_hom, ← hbd, Category.assoc, (hg j).1, ← Category.assoc, hr.w, Category.comp_id,
    yoneda.map_comp]

end Affine

/-! ### Descent along the charts of a stage -/

section Descent

variable (B S hS) {X X' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism whose base change along a surjective étale morphism from a scheme is an immersion of
schemes is an immersion. -/
private theorem isImmersion_of_isPullback_yoneda_map (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {U W : BigFppfOver B S hS} {y : Y ⟶ X} {p : yoneda.obj U ⟶ X}
    (hp : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (hp' : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf p)
    {k : W ⟶ U} {m : yoneda.obj W ⟶ Y} (sq : IsPullback m (yoneda.map k) y p)
    (hk : _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map k)) :
    IsImmersion B S hS y := by
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  have : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsImmersion.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    ⟨fun h hf ↦ MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsImmersion.{u})
      (h.map (BigFppfOver.toScheme B S hS)) hf⟩
  have hk' : IsImmersion B S hS (yoneda.map k) := MorphismProperty.relative_map (F := yoneda) hk
  refine ((isImmersion_tfae_of_isAlgebraicSpace hY hX y).out 4 1).1 ?_
  refine ⟨U, p, hp, hp', ?_⟩
  rw [← sq.isoPullback_inv_snd]
  exact MorphismProperty.RespectsIso.precomp _ _ _ hk'

/-- Let `V` be an open subspace of `X` with a surjective étale morphism `a : U ⟶ V`, let
`U' = X' ×_X U`, and let `y : Y ⟶ X'` be a morphism whose image lies over `V`.  If the base change
of `y` along `U' ⟶ X'` is an immersion of schemes, then `y` is an immersion. -/
private theorem isImmersion_of_isPullback_chart (hX : IsAlgebraicSpace B S hS X)
    (hX' : IsAlgebraicSpace B S hS X') (hY : IsAlgebraicSpace B S hS Y) {q : X' ⟶ X}
    {V : Subfunctor X} (hV : IsOpenSubspace B S hS V) {U U' W : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ V.toFunctor}
    (ha : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) (ha' : IsEtale B S hS a)
    {y : Y ⟶ X'} {y₀ : Y ⟶ V.toFunctor} (hy : y₀ ≫ V.ι = y ≫ q) {p : yoneda.obj U' ⟶ X'}
    {b : yoneda.obj U' ⟶ yoneda.obj U} (hp : IsPullback p b q (a ≫ V.ι)) {k : W ⟶ U'}
    {m : yoneda.obj W ⟶ Y} (sq : IsPullback (yoneda.map k) m p y)
    (hk : _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map k)) :
    IsImmersion B S hS y := by
  have hV' := isOpenSubspace_preimage B S hS q V hX hX' hV
  have hq := V.isPullback_fromPreimage q
  let y' := hq.lift y₀ y hy
  let p' := hq.lift (b ≫ a) p (by rw [Category.assoc, hp.w])
  have hy' : y' ≫ (V.preimage q).ι = y := hq.lift_snd _ _ _
  have hp' : IsPullback p' b (V.fromPreimage q) a :=
    IsPullback.of_right (by rw [hq.lift_snd]; exact hp) (hq.lift_fst _ _ _) hq.flip
  have hpp : p' ≫ (V.preimage q).ι = p := hq.lift_snd _ _ _
  have sq' : IsPullback m (yoneda.map k) y' p' :=
    .of_comp_mono' (V.preimage q).ι (by rw [hy', hpp]; exact sq.flip)
  have hs := (MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage (@Surjective.{u}) (BigFppfOver.toScheme B S hS))).of_isPullback
      hp'.flip ha
  have he := (MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS))).of_isPullback
      hp'.flip ((isEtale_iff_presheaf_of_yoneda B S hS a).1 ha')
  have h := isImmersion_of_isPullback_yoneda_map B S hS hV'.1 hY hs he sq' hk
  rw [← hy']
  exact isImmersion_comp B S hS _ _ h (isImmersion_of_isOpenImmersion B S hS hV'.2)

end Descent

/-! ### Immersions and chart systems -/

section Charts

/-- Let `U_j = D j ×_{D i₀} U₀` be the charts of a chart system.  A scheme that is the base change
of `f : Y ⟶ lim D` to the limit of the `U_j` is the base change of `Y ⟶ D j` to `U_j`. -/
private theorem isPullback_stageMap_of_isPullback {I : Type u} [Category.{u} I] {i₀ : I}
    {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
    {p₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}
    (C : AffineChartSystem B S hS i₀ D U₀ p₀) {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : Y ⟶ limit D} {V : BigFppfOver B S hS}
    {x : yoneda.obj V ⟶ (stageBaseChangeCone B S hS i₀ D U₀ p₀).pt} {m : yoneda.obj V ⟶ Y}
    (hx : IsPullback x m (stageBaseChangeConeFst B S hS i₀ D U₀ p₀) f) {j : Over i₀}
    {g : V ⟶ C.siteDiagram.obj j}
    (hg : yoneda.map g ≫ C.iso.hom.app j =
      x ≫ (stageBaseChangeCone B S hS i₀ D U₀ p₀).π.app j) :
    IsPullback (yoneda.map g) m (C.stageMap j) (f ≫ limit.π D j.left) := by
  have hb : yoneda.map g ≫ C.baseMap j = x ≫ stageBaseChangeConeSnd B S hS i₀ D U₀ p₀ := by
    rw [AffineChartSystem.baseMap, ← Category.assoc, hg, Category.assoc,
      stageBaseChangeCone_π_comp_snd]
  refine IsPullback.of_right (h₁₂ := C.baseMap j) (h₂₂ := D.map j.hom) (v₁₃ := p₀) ?_ ?_
    (C.isPullback j).flip
  · rw [hb, Category.assoc, limit.w]
    exact hx.paste_horiz (isPullback_stageBaseChangeCone B S hS).flip
  · rw [AffineChartSystem.stageMap, ← Category.assoc, hg, Category.assoc,
      stageBaseChangeCone_π_comp_fst, ← Category.assoc, hx.w, Category.assoc]

/-- Let `f : Y ⟶ lim D` be an immersion, and let `U_j` be the charts of the stages above `i₀`.  If
the base change of `Y` to `U₀` is quasi-compact, it is a scheme `V` of the site with an immersion
to the limit of the `U_j` in schemes. -/
private theorem exists_isPullback_stageMap {I : Type u} [Category.{u} I] [IsCofiltered I] {i₀ : I}
    {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
    {p₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}
    (C : AffineChartSystem B S hS i₀ D U₀ p₀) (hD : IsAlgebraicSpace B S hS (D.obj i₀))
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) {f : Y ⟶ limit D}
    (hf : IsImmersion B S hS f)
    (hqc : IsQuasiCompactSpace B S hS (pullback (f ≫ limit.π D i₀) p₀)) :
    ∃ (c : Cone C.schemeDiagram) (_ : Nonempty (IsLimit c)) (V : BigFppfOver B S hS)
      (m : yoneda.obj V ⟶ Y) (v : (BigFppfOver.toScheme B S hS).obj V ⟶ c.pt)
      (g : ∀ j, V ⟶ C.siteDiagram.obj j),
      CompactSpace ((BigFppfOver.toScheme B S hS).obj V) ∧
        _root_.AlgebraicGeometry.IsImmersion v ∧
        ∀ j, (BigFppfOver.toScheme B S hS).map (g j) = v ≫ c.π.app j ∧
          IsPullback (yoneda.map (g j)) m (C.stageMap j) (f ≫ limit.π D j.left) := by
  let F := BigFppfOver.toScheme B S hS
  have hA (j : Over i₀) : IsAffine (C.schemeDiagram.obj j) := C.isAffine_obj j
  have : HasLimit C.schemeDiagram := CofilteredLimit.hasLimit_of_isAffine _
  let G := pullback (f ≫ limit.π D i₀) p₀
  have hG : IsPullback (pullback.fst (f ≫ limit.π D i₀) p₀) (pullback.snd _ _) _ _ :=
    IsPullback.of_hasPullback _ _
  have hP := isPullback_stageBaseChangeCone B S hS (D := D) (f₀ := p₀)
  let d : G ⟶ (stageBaseChangeCone B S hS i₀ D U₀ p₀).pt :=
    hP.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _) ((Category.assoc _ _ _).trans hG.w)
  have hd : IsPullback d (pullback.fst _ _) (stageBaseChangeConeFst B S hS i₀ D U₀ p₀) f :=
    IsPullback.of_right (by rw [hP.lift_snd]; exact hG.flip) (hP.lift_fst _ _ _) hP.flip
  have hp : IsLimit ((Cone.postcompose C.iso.inv).obj (stageBaseChangeCone B S hS i₀ D U₀ p₀)) :=
    (IsLimit.postcomposeInvEquiv C.iso _).symm (isLimitPullbackLimitOverPost B S hS D i₀ p₀)
  obtain ⟨V, e, v, g, hv, hg⟩ := exists_isImmersion_of_isLimit hA
    (limit.isLimit C.schemeDiagram) hp
    (_root_.AlgebraicGeometry.isAlgebraicSpace_pullback B S hS _ p₀ hY
      (isAlgebraicSpace_yoneda B S hS _) hD) hqc d
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hd.flip hf)
  refine ⟨_, ⟨limit.isLimit _⟩, V, e.hom ≫ pullback.fst _ _, v, g,
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
      (isQuasiCompactSpace_of_iso B S hS e.symm hqc), hv, fun j ↦ ⟨(hg j).2, ?_⟩⟩
  refine isPullback_stageMap_of_isPullback C (x := e.hom ≫ d)
    (hd.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)) ?_
  rw [← (hg j).1]
  simp

/-- Let `V` be a quasi-compact scheme immersed in the limit of the charts `U_i`, `i ≥ i₀`, and
locally of finite type over `U_{i₀}`.  Then `V ⟶ U_i` is an immersion for large `i`. -/
private theorem exists_isImmersion_comp_π_app {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    {i₀ : I} {D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
    {p₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj (op i₀)}
    (C : AffineChartSystem B S hS (op i₀) D U₀ p₀) {c : Cone C.schemeDiagram} (hc : IsLimit c)
    {V : Scheme.{u}} [CompactSpace V] (v : V ⟶ c.pt) [_root_.AlgebraicGeometry.IsImmersion v]
    [LocallyOfFiniteType (v ≫ c.π.app (Over.mk (𝟙 (op i₀))))] :
    ∃ i₁, ∀ i (h : i₀ ≤ i), i₁ ≤ i →
      _root_.AlgebraicGeometry.IsImmersion (v ≫ c.π.app (Over.mk (homOfLE h).op)) := by
  let o : Over (op i₀) := Over.mk (𝟙 (op i₀))
  let τ : C.schemeDiagram ⟶ (Functor.const _).obj (C.schemeDiagram.obj o) :=
    { app := fun j ↦ C.schemeDiagram.map (Over.mkIdTerminal.from j)
      naturality := fun j k a ↦ by
        rw [← Functor.map_comp, Over.mkIdTerminal.hom_ext (a ≫ _) (Over.mkIdTerminal.from j)]
        exact (Category.comp_id _).symm }
  let N := (limitTailOverEquiv i₀).functor
  have : Nonempty (LimitTail I i₀) := ⟨⟨i₀, le_rfl⟩⟩
  have : IsDirected (LimitTail I i₀) (· ≤ ·) := ⟨fun x y ↦
    let ⟨k, hx, hy⟩ := directed_of (· ≤ ·) x.1 y.1
    ⟨⟨k, x.2.trans hx⟩, hx, hy⟩⟩
  have (i j : LimitTail I i₀) (h : i ≤ j) :
      _root_.AlgebraicGeometry.IsAffineHom ((N ⋙ C.schemeDiagram).map (homOfLE h).op) :=
    C.isAffineHom_map _
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 <|
    EventualLimit.eventually_isImmersion_comp_π_app (N ⋙ C.schemeDiagram) (Functor.whiskerLeft N τ)
      (c.whisker N) ((Functor.Initial.isLimitWhiskerEquiv N c).symm hc) (c.π.app o) v
      (by ext j; exact c.w _)
  exact ⟨i₁, fun i h hi ↦ hi₁ ⟨i, h⟩ hi⟩

/-- Let `f : Y ⟶ lim D` be an immersion for which `Y ⟶ D i₀` is locally of finite type and the
base change of `Y` to an étale chart `U₀ ⟶ D i₀` is quasi-compact.  For large `i` the base change of
`Y ⟶ D i` to `D i ×_{D i₀} U₀` is an immersion of schemes. -/
private theorem exists_isPullback_stageMap_isImmersion {I : Type u} [Preorder I]
    [IsDirected I (· ≤ ·)] {i₀ : I} {D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U₀ : BigAffineFppf B S hS}
    {p₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj (op i₀)}
    (C : AffineChartSystem B S hS (op i₀) D U₀ p₀)
    (hD : IsAlgebraicSpace B S hS (D.obj (op i₀)))
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) {f : Y ⟶ limit D}
    (hf : IsImmersion B S hS f)
    (hqc : IsQuasiCompactSpace B S hS (pullback (f ≫ limit.π D (op i₀)) p₀))
    (hft : IsLocallyOfFiniteType B S hS (f ≫ limit.π D (op i₀)))
    (hp₀ : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf p₀) :
    ∃ i₁, ∀ i (h : i₀ ≤ i), i₁ ≤ i →
      ∃ (V : BigFppfOver B S hS) (m : yoneda.obj V ⟶ Y)
        (g : V ⟶ C.siteDiagram.obj (Over.mk (homOfLE h).op)),
        _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map g) ∧
          IsPullback (yoneda.map g) m (C.stageMap _) (f ≫ limit.π D (op i)) := by
  have : Nonempty I := ⟨i₀⟩
  obtain ⟨c, ⟨hc⟩, V, m, v, g, _, hv, hg⟩ := exists_isPullback_stageMap C hD hY hf hqc
  let o : Over (op i₀) := Over.mk (𝟙 (op i₀))
  have hE := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS))
  have ho := hE.of_isPullback (C.isPullback o).flip hp₀
  have : LocallyOfFiniteType (v ≫ c.π.app o) := by
    rw [← (hg o).1]
    exact hft _ _ m (C.stageMap o) (g o) (hE.of_isPullback (hg o).2 ho) ho (hg o).2.w
  obtain ⟨i₁, hi₁⟩ := exists_isImmersion_comp_π_app C hc v
  exact ⟨i₁, fun i h hi ↦ ⟨V, m, g _, (hg _).1 ▸ hi₁ i h hi, (hg _).2⟩⟩

end Charts


/-- An étale morphism to an open subspace is étale as a morphism to the whole space. -/
private theorem presheaf_etale_comp_ι {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : Subfunctor X}
    (hV : IsOpenSubspace B S hS V) {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ V.toFunctor}
    (ha : IsEtale B S hS a) :
    (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf
      (a ≫ V.ι) :=
  have := isMultiplicative_presheaf_etale B S hS
  MorphismProperty.comp_mem _ _ _ ((isEtale_iff_presheaf_of_yoneda B S hS a).1 ha)
    (MorphismProperty.relative_monotone (F := yoneda)
      (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS)
        fun _ _ _ (_ : _root_.AlgebraicGeometry.IsOpenImmersion _) ↦ inferInstanceAs (Etale _))
      _ hV.2)

/-- **Stacks 0828, part (2).** Let `X = lim X_i` be a directed limit of quasi-separated algebraic
spaces over an algebraic space `Bspace` with affine transition morphisms.  Let `f : Y ⟶ X` be an
immersion from a quasi-compact algebraic space that is locally of finite type over `Bspace`.  Then
`Y ⟶ X_i` is an immersion for all large `i`. -/
@[stacks 0828 "part (2): immersions"]
theorem eventually_isImmersion_comp_limitπ
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (contains : B.Contains S)
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (Bspace : (BigFppfOver B S contains)ᵒᵖ ⥤ Type u)
    (algebraicBase : IsAlgebraicSpace B S contains Bspace)
    (D : Iᵒᵖ ⥤ (BigFppfOver B S contains)ᵒᵖ ⥤ Type u)
    (algebraicStage : ∀ i, IsAlgebraicSpace B S contains (D.obj (op i)))
    (t : D ⟶ (Functor.const Iᵒᵖ).obj Bspace)
    (c : Cone D) (isLimit : IsLimit c) (s : c.pt ⟶ Bspace)
    (commutes : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    (Y : (BigFppfOver B S contains)ᵒᵖ ⥤ Type u)
    (algebraic : IsAlgebraicSpace B S contains Y)
    (quasiCompact : IsQuasiCompactSpace B S contains Y)
    (f : Y ⟶ c.pt)
    (affine : ∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom B S contains (D.map (homOfLE h).op))
    (quasiSeparated : ∀ i,
      IsAbsolutelyQuasiSeparated B S contains (D.obj (op i)))
    (finiteType : IsLocallyOfFiniteType B S contains (f ≫ s))
    (immersion : IsImmersion B S contains f) :
    ∀ᶠ i in atTop, IsImmersion B S contains (f ≫ c.π.app (op i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let e := isLimit.conePointUniqueUpToIso (limit.isLimit D)
  have he (i : Iᵒᵖ) : (f ≫ e.hom) ≫ limit.π D i = f ≫ c.π.app i :=
    (Category.assoc _ _ _).trans
      (congrArg (f ≫ ·) (isLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit D) i))
  obtain ⟨V, y₀, hV, hVqc, hy₀⟩ := exists_isOpenSubspace_isQuasiCompactSpace_lift B S contains
    (algebraicStage i₀) algebraic quasiCompact (f ≫ c.π.app (op i₀))
  obtain ⟨U₀, a, hU₀, ha, ha'⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S contains _ hV.1).1 hVqc
  have hft : IsLocallyOfFiniteType B S contains (f ≫ c.π.app (op i₀)) :=
    isLocallyOfFiniteType_of_comp B S contains algebraic (algebraicStage i₀) algebraicBase _
      (t.app (op i₀)) (by
        rw [Category.assoc, ← NatTrans.comp_app, commutes]
        exact finiteType)
  let C := affineChartSystem B S contains (op i₀) D ⟨U₀, hU₀⟩ (a ≫ V.ι)
    fun g ↦ affine (leOfHom g.unop)
  obtain ⟨i₁, hi₁⟩ := exists_isPullback_stageMap_isImmersion C (algebraicStage i₀) algebraic
    (f := f ≫ e.hom) (MorphismProperty.RespectsIso.postcomp _ e.hom f immersion)
    (isQuasiCompactSpace_pullback B S contains _ _ algebraic
      (algebraicStage i₀) quasiCompact (isQuasiCompactSpace_yoneda_of_isAffine B S contains _ hU₀)
      (quasiSeparated i₀)) (by rw [he]; exact hft) (presheaf_etale_comp_ι hV ha')
  obtain ⟨i₂, h₀, h₁⟩ := directed_of (· ≤ ·) i₀ i₁
  refine eventually_atTop.2 ⟨i₂, fun i hi ↦ ?_⟩
  obtain ⟨W, m, g, hg, sq⟩ := hi₁ i (h₀.trans hi) (h₁.trans hi)
  rw [← he]
  refine isImmersion_of_isPullback_chart B S contains (algebraicStage i₀) (algebraicStage i)
    algebraic hV ha ha' (y₀ := y₀) ?_ (C.isPullback _) sq hg
  rw [Category.assoc, limit.w, he, hy₀]

end AlgebraicGeometry.Space
