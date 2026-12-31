/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhoodFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.FreeGlobalSections
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraicFlatness
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Existence
public import SchemeTheory.MoreOnFlatness.PureModules.EtaleBaseChange

/-!
# Flatness and finite presentation after an elementary étale neighbourhood of the base

Let $f : X → S$ be locally of finite presentation and let $F$ be a quasi-coherent
$\mathcal O_X$-module of finite type that is flat over $S$ at $x$. There are an elementary étale
neighbourhood $(S', s')$ of $(S, f(x))$ and an open subscheme $V$ of
$X ×_S \operatorname{Spec} \mathcal O_{S', s'}$ that contains the only point over $x$ such that the
inverse image of $F$ on $V$ is of finite presentation and flat over $\mathcal O_{S', s'}$.

## Main results

* `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_isFinitePresentation_isFlatOver`: the
  statement above
* `AlgebraicGeometry.exists_open_isFinitePresentation_isFlatOver_of_etale`: descent of finite
  presentation and flatness to the image of an étale morphism
* `AlgebraicGeometry.exists_open_of_etale_stalk_pullback`: the same for the base change of étale
  neighbourhoods to the local ring of the base

## References

* [Stacks Project, Tag 05I5](https://stacks.math.columbia.edu/tag/05I5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Finite presentation and flatness over the base are invariant under isomorphisms of modules. -/
private theorem isFinitePresentation_isFlatOver_of_iso {Y S : Scheme.{u}} (g : Y ⟶ S)
    {M N : Y.Modules} (E : M ≅ N) (hfp : M.IsFinitePresentation)
    (hflat : IsFlatOver g.toLRSHom.toShHom M) :
    N.IsFinitePresentation ∧ IsFlatOver g.toLRSHom.toShHom N :=
  ⟨(SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso E hfp,
    isFlatOver_of_moduleIso _ E hflat⟩

/-- Let `e : Y ⟶ X` be étale. If the inverse image of a quasi-coherent module along `e` is of finite
presentation and flat over `S`, then so is the restriction of the module to an open subscheme that
contains the image of a given point of `Y`. -/
theorem exists_open_isFinitePresentation_isFlatOver_of_etale
    {Y X S : Scheme.{u}} (e : Y ⟶ X) [Etale e] (g : X ⟶ S) (F : X.Modules)
    [F.IsQuasicoherent]
    (hfp : ((Scheme.Modules.pullback e).obj F).IsFinitePresentation)
    (hflat : IsFlatOver (e ≫ g).toLRSHom.toShHom ((Scheme.Modules.pullback e).obj F))
    (y : Y) :
    ∃ (O : X.Opens) (v : O), O.ι v = e y ∧
      ((Scheme.Modules.pullback O.ι).obj F).IsFinitePresentation ∧
      IsFlatOver (O.ι ≫ g).toLRSHom.toShHom ((Scheme.Modules.pullback O.ι).obj F) := by
  let O : X.Opens := ⟨Set.range e, e.isOpenMap.isOpen_range⟩
  let k : Y ⟶ O := IsOpenImmersion.lift O.ι e (by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨e a, ⟨a, rfl⟩⟩, rfl⟩)
  have hk : k ≫ O.ι = e := IsOpenImmersion.lift_fac _ _ _
  have : Etale (k ≫ O.ι) := hk.symm ▸ inferInstance
  have : Etale k := Etale.of_comp k O.ι
  have : Surjective k := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨b, hb⟩ := a.property
    refine ⟨b, O.ι.injective ?_⟩
    change (k ≫ O.ι) b = a.val
    rw [hk, hb]
  let G := (Scheme.Modules.pullback O.ι).obj F
  have : G.IsQuasicoherent := DCAG.Modules.isQuasicoherent_pullback O.ι F inferInstance
  let E : (Scheme.Modules.pullback k).obj G ≅ (Scheme.Modules.pullback e).obj F :=
    (Scheme.Modules.pullbackComp k O.ι).app F ≪≫ eqToIso (by rw [hk])
  obtain ⟨hfp', hflat'⟩ := isFinitePresentation_isFlatOver_of_iso (e ≫ g) E.symm hfp hflat
  rw [← hk, Category.assoc] at hflat'
  obtain ⟨hfpO, hflatO⟩ :=
    isFinitePresentation_isFlatOver_of_surjective_etale_pullback k (O.ι ≫ g) G hfp' hflat'
  exact ⟨O, k y, congrArg (fun m : Y ⟶ X ↦ m y) hk, hfpO, hflatO⟩

/-- Let `U` and `V` be étale neighbourhoods of `x` and `f x` with a morphism `h : U ⟶ V` over `f`.
If the inverse image of `F` on `U ×_V Spec 𝒪_{V, v}` is of finite presentation and flat over
`𝒪_{V, v}`, then so is its inverse image on an open subscheme of `X ×_S Spec 𝒪_{V, v}` that contains
a point over `x`. -/
theorem exists_open_of_etale_stalk_pullback
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent] (x : X)
    (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme)
    (hcomm : U.toBase ≫ f = h ≫ V.toBase)
    (z : (pullback h (V.scheme.fromSpecStalk V.point) : Scheme.{u}))
    (hz : pullback.fst h (V.scheme.fromSpecStalk V.point) z = U.point)
    (hfp : ((Scheme.Modules.pullback
      (pullback.fst h (V.scheme.fromSpecStalk V.point))).obj
        ((Scheme.Modules.pullback U.toBase).obj F)).IsFinitePresentation)
    (hflat : IsFlatOver
      (pullback.snd h (V.scheme.fromSpecStalk V.point)).toLRSHom.toShHom
      ((Scheme.Modules.pullback
        (pullback.fst h (V.scheme.fromSpecStalk V.point))).obj
          ((Scheme.Modules.pullback U.toBase).obj F))) :
    let b : Spec (V.scheme.presheaf.stalk V.point) ⟶ S :=
      V.scheme.fromSpecStalk V.point ≫ V.toBase
    ∃ (O : (pullback f b).Opens) (v : O),
      (pullback.fst f b (O.ι v) = x) ∧
      ((Scheme.Modules.pullback (O.ι ≫ pullback.fst f b)).obj F).IsFinitePresentation ∧
      IsFlatOver (O.ι ≫ pullback.snd f b).toLRSHom.toShHom
        ((Scheme.Modules.pullback (O.ι ≫ pullback.fst f b)).obj F) := by
  intro b
  let bV := V.scheme.fromSpecStalk V.point
  let e := stalkBaseChangeMap h U.toBase V.toBase f hcomm V.point
  have : Etale e := etale_stalkBaseChangeMap h U.toBase V.toBase f hcomm V.point
  have heX : e ≫ pullback.fst f b = pullback.fst h bV ≫ U.toBase := by
    simp only [e, b, bV, stalkBaseChangeMap, etaleBaseChangeMap, pullback.lift_fst]
  have heS : e ≫ pullback.snd f b = pullback.snd h bV := by
    simp only [e, b, bV, stalkBaseChangeMap, etaleBaseChangeMap, pullback.lift_snd,
      Category.comp_id]
  let G := (Scheme.Modules.pullback (pullback.fst f b)).obj F
  have : G.IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback (pullback.fst f b) F inferInstance
  let E : (Scheme.Modules.pullback e).obj G ≅
      (Scheme.Modules.pullback (pullback.fst h bV)).obj
        ((Scheme.Modules.pullback U.toBase).obj F) :=
    (Scheme.Modules.pullbackComp e (pullback.fst f b)).app F ≪≫ eqToIso (by rw [heX]) ≪≫
      ((Scheme.Modules.pullbackComp (pullback.fst h bV) U.toBase).app F).symm
  obtain ⟨hfp', hflat'⟩ :=
    isFinitePresentation_isFlatOver_of_iso (pullback.snd h bV) E.symm hfp hflat
  rw [← heS] at hflat'
  obtain ⟨O, v, hv, hfpO, hflatO⟩ :=
    exists_open_isFinitePresentation_isFlatOver_of_etale e (pullback.snd f b) G hfp' hflat' z
  let E' := (Scheme.Modules.pullbackComp O.ι (pullback.fst f b)).app F
  refine ⟨O, v, ?_, isFinitePresentation_isFlatOver_of_iso (O.ι ≫ pullback.snd f b) E' hfpO
    hflatO⟩
  · rw [hv]
    change (e ≫ pullback.fst f b) z = x
    rw [heX]
    change U.toBase (pullback.fst h bV z) = x
    rw [hz, U.map_point]

/-- Let `h : U ⟶ V` be locally of finite presentation, let `v` be a point of `V` and let `z` be a
point of `U ×_V Spec 𝒪_{V, v}` over the closed point. If `F` has a complete dévissage at the image
of `z` in `U` and is flat over `V` there, then its inverse image on `U ×_V Spec 𝒪_{V, v}` is of
finite presentation and flat over `𝒪_{V, v}`. -/
private theorem isFinitePresentation_isFlatOver_pullback_fromSpecStalk {U V : Scheme.{u}}
    (h : U ⟶ V) [LocallyOfFinitePresentation h] (F : U.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    {v : V} {z : ↑(pullback h (V.fromSpecStalk v))}
    (hz : pullback.snd h (V.fromSpecStalk v) z = IsLocalRing.closedPoint (V.presheaf.stalk v))
    {p : U} (hp : pullback.fst h (V.fromSpecStalk v) z = p)
    (hD : Nonempty (CompleteDevissageAt h F p)) (hflat : IsFlatOverAt h.toLRSHom.toShHom F p) :
    ((Scheme.Modules.pullback (pullback.fst h (V.fromSpecStalk v))).obj F).IsFinitePresentation ∧
      IsFlatOver (pullback.snd h (V.fromSpecStalk v)).toLRSHom.toShHom
        ((Scheme.Modules.pullback (pullback.fst h (V.fromSpecStalk v))).obj F) := by
  subst hp
  have H := IsPullback.of_hasPullback h (V.fromSpecStalk v)
  let G : SheafOfModules.{u} (structureSheafRing U.toRingedSpace) := F
  have : G.IsQuasicoherent := ‹F.IsQuasicoherent›
  have : LocallyOfFinitePresentation (pullback.snd h (V.fromSpecStalk v)) :=
    MorphismProperty.of_isPullback H (P := @LocallyOfFinitePresentation) inferInstance
  have : ((Scheme.Modules.pullback (pullback.fst h (V.fromSpecStalk v))).obj F).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback _ F inferInstance
  have : ((Scheme.Modules.pullback (pullback.fst h (V.fromSpecStalk v))).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (pullback.fst h (V.fromSpecStalk v)).toLRSHom.toShHom F
  obtain ⟨D⟩ := nonempty_completeDevissageAt_of_isPullback H (Iso.refl _) rfl
    (((V.fromSpecStalk v).isIso_residueFieldMap_congr hz).2
      ((V.fromSpecStalk v).isIso_residueFieldMap_of_surjectiveOnStalks _)) hD
  cases D with
  | empty hF => exact ⟨isFinitePresentation_of_isZero _ hF, isFlatOver_of_isZero _ _ hF⟩
  | nonempty D =>
    have := isAffine_source_of_devissageChain D.toNonemptyCompleteDevissage.chain
    exact isFinitePresentation_isFlatOver_of_completeDevissageAt (A := V.presheaf.stalk v) _ _ z hz
      ⟨.nonempty D⟩ (modulePullback_isFlatOverAt H G z hflat)

/-- Let `U` and `V` be étale neighbourhoods of `x` and `f x` with a morphism `h : U ⟶ V` over `f`
such that the inverse image of `F` on `U` has a complete dévissage over `V` at the point of `U`. If
`F` is flat over `S` at `x`, then its inverse image on an open subscheme of `X ×_S Spec 𝒪_{V, v}`
that contains a point over `x` is of finite presentation and flat over `𝒪_{V, v}`. -/
private theorem exists_open_of_completeDevissageAt {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] (x : X)
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F x) (U : EtaleNeighborhood X x)
    (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme) [LocallyOfFinitePresentation h]
    (hsq : U.toBase ≫ f = h ≫ V.toBase) (hpt : h U.point = V.point)
    [((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent]
    [((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType]
    (hD : Nonempty (CompleteDevissageAt h ((Scheme.Modules.pullback U.toBase).obj F) U.point)) :
    let b : Spec (V.scheme.presheaf.stalk V.point) ⟶ S :=
      V.scheme.fromSpecStalk V.point ≫ V.toBase
    ∃ (O : (pullback f b).Opens) (v : O),
      (pullback.fst f b (O.ι v) = x) ∧
      ((Scheme.Modules.pullback (O.ι ≫ pullback.fst f b)).obj F).IsFinitePresentation ∧
      IsFlatOver (O.ι ≫ pullback.snd f b).toLRSHom.toShHom
        ((Scheme.Modules.pullback (O.ι ≫ pullback.fst f b)).obj F) := by
  have hflat' : IsFlatOverAt h.toLRSHom.toShHom ((Scheme.Modules.pullback U.toBase).obj F)
      U.point := by
    refine (isFlatOverAt_comp_iff_of_etale h V.toBase _ U.point).mp ?_
    rw [← hsq]
    exact (isFlatOverAt_iff_modulePullback_isFlatOverAt U.toBase f F U.point
      (Flat.stalkMap U.toBase U.point)).mp (by rwa [U.map_point])
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := h)
    (g := V.scheme.fromSpecStalk V.point) U.point (IsLocalRing.closedPoint _)
    (hpt.trans Scheme.fromSpecStalk_closedPoint.symm)
  have hG := isFinitePresentation_isFlatOver_pullback_fromSpecStalk h
    ((Scheme.Modules.pullback U.toBase).obj F) hz' hz hD hflat'
  exact exists_open_of_etale_stalk_pullback f F x U V h hsq z hz hG.1 hG.2

/-- Let `f : X ⟶ S` be locally of finite presentation and let `F` be a quasi-coherent `𝒪_X`-module
of finite type that is flat over `S` at `x`. There are an elementary étale neighbourhood `U` of
`f x` with point `u` and an open subscheme of `X ×_S Spec 𝒪_{U, u}` that contains the only point
over `x` such that the inverse image of `F` on it is of finite presentation and flat over
`𝒪_{U, u}`. -/
@[stacks 05I5]
theorem exists_elementaryEtaleNeighborhood_isFinitePresentation_isFlatOver
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (x : X)
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F x) :
    ∃ (U : EtaleNeighborhood S (f x)) (_ : U.IsElementary)
      (V : (pullback f (U.scheme.fromSpecStalk U.point ≫ U.toBase)).Opens) (v : V),
      (pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) ⁻¹' {x} = {V.ι v}) ∧
      ((Scheme.Modules.pullback
        (V.ι ≫ pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase))).obj
          F).IsFinitePresentation ∧
      IsFlatOver
        (LocallyRingedSpace.forgetToSheafedSpace.map
          (V.ι ≫ pullback.snd f (U.scheme.fromSpecStalk U.point ≫ U.toBase)).toLRSHom)
        ((Scheme.Modules.pullback
          (V.ι ≫ pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase))).obj F) := by
  obtain ⟨U, V, h, -, hV, hsq, hpt, hl, hq, hf, hD⟩ := hasEtaleNeighborhoodCompleteDevissageAt f F x
  have := EtaleNeighborhood.locallyOfFinitePresentation_of_liftBaseChange f V U h hsq.symm
  obtain ⟨O, v, hv, hfp, hfl⟩ := exists_open_of_completeDevissageAt f F x hflat U V h hsq hpt hD
  exact ⟨V, hV, O, v, EtaleNeighborhood.preimage_fst_eq_singleton_of_apply_eq f x V hV hv, hfp, hfl⟩

end AlgebraicGeometry

end
