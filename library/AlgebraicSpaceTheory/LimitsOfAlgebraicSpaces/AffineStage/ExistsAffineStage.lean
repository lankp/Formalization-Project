/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineStageSiteSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, documentation and imports revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.AffineViewOverIntegers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineOverBaseDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineStage.ChartPresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSectionsColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentSituationGlobalFunctionsDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentSituationMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.BaseChange
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SiteConventionRelocalize
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineLineFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import Preliminaries.CommutativeAlgebra.Etale.DirectedColimitEtaleStage

/-!
# An affine limit has an affine stage, under the site convention

Let `X` be the limit of a directed system of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms that satisfies `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.
If `X` is affine, then so is some stage.

The condition on the limits is the *site convention*. Such a system with a chosen stage is a descent
situation, `AlgebraicGeometry.Space.DescentSituation`; a system with a morphism `f₀` of algebraic
spaces over a stage is a morphism descent situation,
`AlgebraicGeometry.Space.MorphismDescentSituation`.

## Main results

* `AlgebraicGeometry.Space.isStagesColimit_globalFunctionsModel_of_siteContainsBaseChangeLimits`:
  under the site convention the ring of global functions of the limit of a descent situation is the
  filtered colimit of those of the stages, on models in `Type u`.
* `AlgebraicGeometry.Space.MorphismDescentSituation.isIso_mapLimit_of_isPullback`: suppose that the
  target `Y₀` of the morphism `f₀` is the fibre product of the distinguished stage with a presheaf
  `W` over a presheaf `Z`, and that the base change of the source to the limit is the fibre product
  of the limit with `W` over `Z`, compatibly with `f₀`. Then the base change of `f₀` to the limit is
  an isomorphism.
* `AlgebraicGeometry.Space.MorphismDescentSituation.isAffineSpace_base_obj_of_isIso_mapAt`: suppose
  that the target `Y₀` of the morphism `f₀` is the fibre product of the distinguished stage with an
  affine object `W` of the site over an affine algebraic space `Z`, the morphism `W ⟶ Z` being
  surjective and étale. If the base change of `f₀` to a stage `k` is an isomorphism with affine
  source, then the stage `k` is affine.
* `Space.DescentSituation.exists_isAffineSpace_system_obj_of_siteContainsBaseChangeLimits`: under
  the site convention, if the limit `X` of a descent situation is affine, then so is some stage
  `X_i` with `i` at or beyond the distinguished index (Stacks 07SQ).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Models of the rings of global functions of a descent situation -/

section ModelSystem

variable {B S hS} {I : Type u} [Preorder I]
  [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)

/-- Under the site convention the ring of global functions of the limit of a descent situation is
the filtered colimit of those of the stages, on models in `Type u` ([Stacks Project, Tag 07SI], for
the structure sheaf). -/
theorem isStagesColimit_globalFunctionsModel_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system) :
    DCAG.IsStagesColimit
      (G := fun i : I ↦ globalFunctionsModel B S hS (D.stage i))
      (T := globalFunctionsModel B S hS D.limitSpace)
      (fun i j (h : i ≤ j) x ↦ (stageModelEquiv D j).symm
        (globalFunctionsMap B S hS (D.transition h) (stageModelEquiv D i x)))
      (fun i x ↦ (limitModelEquiv D).symm
        (globalFunctionsMap B S hS (D.projection i) (stageModelEquiv D i x))) := by
  obtain ⟨hphi, hsurj, hzero⟩ :=
    D.ringPackage_of_isGlobalFunctionsColimit
      (D.isGlobalFunctionsColimit_of_siteContainsBaseChangeLimits hconv)
  refine ⟨?_, ?_, ?_⟩
  · intro i j h x
    simp only [RingEquiv.apply_symm_apply]
    rw [hphi]
  · intro t
    obtain ⟨i, s, hs⟩ := hsurj (limitModelEquiv D t)
    refine ⟨i, (stageModelEquiv D i).symm s, ?_⟩
    simp only [RingEquiv.apply_symm_apply]
    rw [hs, RingEquiv.symm_apply_apply]
  · intro i s s' hss
    have h0 : globalFunctionsMap B S hS (D.projection i) (stageModelEquiv D i s)
        = globalFunctionsMap B S hS (D.projection i) (stageModelEquiv D i s') :=
      (limitModelEquiv D).symm.injective hss
    obtain ⟨j, hij, hj⟩ :=
      DCAG.IsStagesColimit.exists_trans_eq
        (D.isGlobalFunctionsColimit_of_siteContainsBaseChangeLimits hconv) i _ _ h0
    exact ⟨j, hij, congrArg (stageModelEquiv D j).symm hj⟩

end ModelSystem

/-! ### Invertibility of a base change to the limit from two Cartesian squares -/

section MapLimit

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]

/-- Pasting the pullback square of `a` and `f` onto a pullback square on `f`. -/
private theorem isPullback_pullback_fst_snd_comp
    {C : Type*} [Category C] [HasPullbacks C] {A X W Z P : C} (a : P ⟶ A) {f : X ⟶ A} {q : X ⟶ W}
    {pZ : A ⟶ Z} {aW : W ⟶ Z} (hq : IsPullback f q pZ aW) :
    IsPullback (pullback.fst a f) (pullback.snd a f ≫ q) (a ≫ pZ) aW :=
  (((IsPullback.of_hasPullback a f).flip.paste_horiz hq.flip)).flip

/-- In a morphism descent situation ([Stacks Project, Tag 084W]), suppose that the target `Y₀` of
the morphism `f₀` is the fibre product of the distinguished stage with a presheaf `W` over a
presheaf `Z`, and that the base change of the source to the limit is the fibre product of the limit
with `W` over `Z`, compatibly with `f₀`. Then the base change of `f₀` to the limit is an
isomorphism. -/
theorem MorphismDescentSituation.isIso_mapLimit_of_isPullback
    (M : MorphismDescentSituation B S hS I)
    {W Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (pZ : M.base.obj (op M.initial) ⟶ Z) (aW : W ⟶ Z)
    (q : M.target₀ ⟶ W) (hq : IsPullback M.targetToBase q pZ aW)
    (cS : M.source₀ ⟶ W) (hcS : M.map₀ ≫ q = cS)
    {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {α : P ⟶ limit M.base} {γ : P ⟶ M.source₀}
    (hPstage : IsPullback α γ (limit.π M.base (op M.initial)) M.sourceToBase)
    (hP : IsPullback α (γ ≫ cS) (limit.π M.base (op M.initial) ≫ pZ) aW) :
    IsIso M.mapLimit := by
  have htgt := isPullback_pullback_fst_snd_comp (limit.π M.base (op M.initial)) hq
  have hsrc : IsPullback (pullback.fst (limit.π M.base (op M.initial)) M.sourceToBase)
      (pullback.snd (limit.π M.base (op M.initial)) M.sourceToBase ≫ cS)
      (limit.π M.base (op M.initial) ≫ pZ) aW := by
    refine hP.of_iso (hPstage.isoIsPullback _ _
      (IsPullback.of_hasPullback (limit.π M.base (op M.initial)) M.sourceToBase))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans
        (IsPullback.isoIsPullback_hom_fst _ _ hPstage _).symm
    · exact (Category.comp_id _).trans
        ((congrArg (fun z ↦ z ≫ cS)
          (IsPullback.isoIsPullback_hom_snd _ _ hPstage _).symm).trans
          (Category.assoc _ _ _))
    · simp
    · simp
  have hmap : M.mapLimit = (hsrc.isoIsPullback _ _ htgt).hom := by
    refine htgt.hom_ext ?_ ?_
    · exact M.mapLimit_fst.trans
        (IsPullback.isoIsPullback_hom_fst _ _ hsrc htgt).symm
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine ((congrArg (fun z ↦ z ≫ q) M.mapLimit_snd).trans
        (Category.assoc _ _ _)).trans ?_
      refine (congrArg (fun z ↦ pullback.snd (limit.π M.base (op M.initial))
        M.sourceToBase ≫ z) hcS).trans ?_
      exact (IsPullback.isoIsPullback_hom_snd _ _ hsrc htgt).symm
  rw [hmap]
  exact (inferInstance : IsIso (hsrc.isoIsPullback (limit M.base) W htgt).hom)

/-- In a morphism descent situation ([Stacks Project, Tag 084W]), suppose that the target `Y₀` of
the morphism `f₀` is the fibre product of the distinguished stage with an affine object `W` of the
site over an affine algebraic space `Z`, the morphism `W ⟶ Z` being surjective and étale. If the
base change of `f₀` to a stage `k` is an isomorphism with affine source, then the stage `k` is
affine. -/
theorem MorphismDescentSituation.isAffineSpace_base_obj_of_isIso_mapAt
    (M : MorphismDescentSituation B S hS I)
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (pZ : M.base.obj (op M.initial) ⟶ Z)
    {W : BigFppfOver B S hS} (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W))
    (aW : yoneda.obj W ⟶ Z) (haWsurj : IsSurjective B S hS aW)
    (haWetale : IsEtale B S hS aW) (hZalg : IsAlgebraicSpace B S hS Z)
    (hZaff : IsAffineSpace B S hS Z) (q : M.target₀ ⟶ yoneda.obj W)
    (hq : IsPullback M.targetToBase q pZ aW) {k : I} (hk : M.initial ≤ k)
    (hsrcAff : IsAffineSpace B S hS (M.sourceAt k hk)) (hkiso : IsIso (M.mapAt k hk)) :
    IsAffineSpace B S hS (M.base.obj (op k)) := by
  have := hkiso
  have htgtAff : IsAffineSpace B S hS (M.targetAt k hk) :=
    hsrcAff.of_iso (asIso (M.mapAt k hk))
  have h4 := isPullback_pullback_fst_snd_comp (M.baseAtToInitial k hk) hq
  have hpbAff : IsAffineSpace B S hS (pullback (M.baseAtToInitial k hk ≫ pZ) aW) :=
    htgtAff.of_iso (h4.isoIsPullback _ _
      (IsPullback.of_hasPullback (M.baseAtToInitial k hk ≫ pZ) aW))
  exact (isAffineHom_of_isAffineSpace_pullback_of_etaleChart B S hS
    (M.base_isAlgebraicSpace k) hZalg (M.baseAtToInitial k hk ≫ pZ) hW aW haWsurj haWetale
    hpbAff).isAffineSpace_source hZaff

end MapLimit

/-! ### The models of the global functions and the charts of a descent situation -/

namespace DescentSituation

section ChartModels

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : DescentSituation B S hS I)

/-- Under the site convention the ring of global functions of the limit is the filtered colimit of
those of the stages, along `modelTransition` and `modelProjection`, on models
([Stacks Project, Tag 07SI], for the structure sheaf). -/
theorem isStagesColimit_modelProjection_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system) :
    DCAG.IsStagesColimit (fun i j (h : i ≤ j) x ↦ D.modelTransition i j h x)
      (fun i x ↦ D.modelProjection i x) :=
  isStagesColimit_globalFunctionsModel_of_siteContainsBaseChangeLimits D hconv

/-- Let `A ⟶ X_m` be an étale chart of a stage by an affine scheme, `w : W ⟶ Z` a surjective étale
morphism of affine schemes, and `p : X_m ⟶ Z` and `v : A ⟶ W` morphisms which agree on `A`. If the
base change of the chart to the limit `X` is the base change of `w` to `X`, then some stage at or
beyond `m` is affine. -/
theorem exists_isAffineSpace_system_obj_of_isPullback
    (hconv : SiteContainsBaseChangeLimits B S hS D.system) (m : I) {A W : BigFppfOver B S hS}
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W))
    {a : yoneda.obj A ⟶ D.system.obj (op m)} (ha : IsEtale B S hS a)
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZaff : IsAffineSpace B S hS Z)
    {w : yoneda.obj W ⟶ Z} (hw : IsSurjective B S hS w) (hw' : IsEtale B S hS w)
    {p : D.system.obj (op m) ⟶ Z} {v : yoneda.obj A ⟶ yoneda.obj W} (hsq : a ≫ p = v ≫ w)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {α : Q ⟶ limit D.system} {γ : Q ⟶ yoneda.obj A}
    (h : IsPullback α γ (limit.π D.system (op m)) a)
    (h' : IsPullback α (γ ≫ v) (limit.π D.system (op m) ≫ p) w) :
    ∃ i, m ≤ i ∧ IsAffineSpace B S hS (D.system.obj (op i)) := by
  have hZalg := hZaff.isAlgebraicSpace
  have fp {T : BigFppfOver B S hS} (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) {F}
      (hF) (hF') {q : yoneda.obj T ⟶ F} (hq : IsEtale B S hS q) : IsFinitePresentation B S hS q :=
    isFinitePresentation_etaleChart B S hS hF hF' (Scheme.compactSpace_of_isAffine _)
      inferInstance hq
  have hY := isAlgebraicSpace_pullback B S hS p w (D.algebraicSpace m)
    (isAlgebraicSpace_yoneda B S hS W) hZalg
  have hYfp : IsFinitePresentation B S hS (pullback.fst p w) :=
    isFinitePresentation_of_isPullback B S hS hY (isAlgebraicSpace_yoneda B S hS W)
      (D.algebraicSpace m) hZalg (IsPullback.of_hasPullback p w).flip
      (fp hW hZalg (hZaff.isAbsolutelyQuasiSeparated B S hS) hw')
  have hafp := fp hA (D.algebraicSpace m) (D.quasiSeparated m) ha
  let D' : DescentSituation B S hS I := { D with base := m }
  let X₀ : Over (D'.system.obj (op D'.base)) := Over.mk a
  let Y₀ : Over (D'.system.obj (op D'.base)) := Over.mk (pullback.fst p w)
  let f₀ : X₀ ⟶ Y₀ := Over.homMk (pullback.lift a v hsq) (pullback.lift_fst _ _ _)
  let M := D'.morphismDescentSituation X₀ Y₀ (isAlgebraicSpace_yoneda B S hS A) hY hafp hYfp f₀
  obtain ⟨k, hk, hiso⟩ :=
    D'.exists_isIso_mapAt_of_isIso_mapLimit_of_siteContainsBaseChangeLimits hconv X₀ Y₀
      (isAlgebraicSpace_yoneda B S hS A) hY hafp hYfp f₀
      (isLocallyOfFinitePresentation_of_comp B S hS (isAlgebraicSpace_yoneda B S hS A) hY
        (D.algebraicSpace m) f₀.left Y₀.hom ((Over.w f₀).symm ▸ hafp.1)
        (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hYfp.1))
      (MorphismDescentSituation.isIso_mapLimit_of_isPullback M p w (pullback.snd p w)
        (IsPullback.of_hasPullback p w) v (pullback.lift_snd _ _ _) h h')
  exact ⟨k, hk, MorphismDescentSituation.isAffineSpace_base_obj_of_isIso_mapAt M p hW w hw hw' hZalg
    hZaff (pullback.snd p w) (IsPullback.of_hasPullback p w) hk
    ((IsAffineHom.of_isPullback (M.sourceAt_isPullback k hk)
      (M.transition_affine _)).isAffineSpace_source (isAffineSpace_yoneda B S hS A hA)) hiso⟩

section Charts

variable {U₀ : BigAffineFppf B S hS}
  {chart : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.system.obj (op D.base)}
  (C : AffineChartSystem B S hS (op D.base) D.system U₀ chart)
  (hchart : IsEtaleChart B S hS (D.system.obj (op D.base)) (CostructuredArrow.mk chart))

omit [IsDirected I (· ≤ ·)] in
/-- The spectrum of an étale algebra presented by polynomials over the global functions of a stage,
with surjective spectrum, is étale and surjective over the spectrum of the global functions. -/
private theorem isSurjective_and_isEtale_schemePointsMap_presentationStructureHom {A : Type u}
    [CommRing A] {n : ℕ} (g : Fin n → MvPolynomial (Fin n) A)
    (hE : Algebra.Etale A (presentationAlgebra g))
    (hs : Function.Surjective (PrimeSpectrum.comap (presentationStructureHom g))) :
    IsSurjective B S hS (schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (presentationStructureHom g)))) ∧
      IsEtale B S hS (schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (presentationStructureHom g)))) := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (presentationStructureHom g))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).mpr
      (RingHom.FiniteType.of_finitePresentation (finitePresentation_presentationStructureHom g))
  have hE' : AlgebraicGeometry.Etale
      (Spec.map (CommRingCat.ofHom (presentationStructureHom g))) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale.{u})).mpr
      (RingHom.etale_algebraMap.mpr hE)
  exact ⟨isSurjective_of_presheafSurjective B S hS _ (presheaf_inverseImage_schemePointsMap B S hS
      (@AlgebraicGeometry.Surjective.{u}) _ ⟨hs⟩),
    isEtale_of_presheaf_etale B S hS (presheaf_inverseImage_schemePointsMap B S hS
      (@AlgebraicGeometry.Etale.{u}) _ hE')⟩

/-- Over a terminal base, let `g` be a family of `n` polynomials in `n` variables over `A` that
presents an étale algebra with surjective spectrum, and let the spectrum of `A` lie in the site.
Then the spectrum of the algebra is represented by an affine scheme of the site, which is étale and
surjective over the spectrum of `A`. -/
private theorem exists_iso_schemePoints_presentationAlgebra (hterminal : IsTerminal S) {A : Type u}
    [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A))) {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) A) (hE : Algebra.Etale A (presentationAlgebra g))
    (hs : Function.Surjective (PrimeSpectrum.comap (presentationStructureHom g))) :
    ∃ (W : BigFppfOver B S hS) (e : yoneda.obj W ≅
        schemePoints B S hS (Spec (CommRingCat.of (presentationAlgebra g)))),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
      IsSurjective B S hS (e.hom ≫ schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (presentationStructureHom g)))) ∧
      IsEtale B S hS (e.hom ≫ schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (presentationStructureHom g)))) := by
  have : Algebra.FinitePresentation A (presentationAlgebra g) :=
    Algebra.FinitePresentation.quotient (fg_span_range g)
  have hC : B.Contains (Spec (CommRingCat.of (presentationAlgebra g))) :=
    Scheme.size_Spec_lt_of_finiteType B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit
      A (presentationAlgebra g) hA
  obtain ⟨hs', he⟩ := isSurjective_and_isEtale_schemePointsMap_presentationStructureHom
    (B := B) (S := S) (hS := hS) g hE hs
  let e := schemePointsIso B S hS hterminal hC
  exact ⟨_, e, inferInstanceAs (IsAffine (Spec (CommRingCat.of (presentationAlgebra g)))),
    isSurjective_comp B S hS (isSurjective_of_isIso B S hS e.hom) hs',
    isEtale_comp B S hS (isEtale_of_isIso B S hS e.hom) he⟩

/-- [Stacks Project, Tag 07SQ] from a presentation at a stage, under the site convention. Over a
terminal base, suppose that the limit of a descent situation is affine. At a stage `m` let `g` be a
family of `n` polynomials in `n` variables over the global functions which presents an étale algebra
with surjective spectrum, and let `y` be functions on the chart of `m` which satisfy `g` and become
coordinates of the limit chart. Then some stage at or beyond `m` is an affine algebraic space. -/
theorem exists_isAffineSpace_system_obj_of_presentation_of_siteContainsBaseChangeLimits
    (L : AffineChartSystem.LimitBridge C)
    (hterminal : IsTerminal S) (hchartSurj : IsSurjective B S hS chart)
    (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (hX : IsAffineSpace B S hS D.limitSpace.obj)
    (m : D.toLimitSituation.Stages) {n : ℕ}
    (g' : Fin n → MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage m.1)))
    (y : Fin n → Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op m), ⊤))
    (hyrel : ∀ l, MvPolynomial.eval₂ (D.stageChartHom C hchart m) y (g' l) = 0)
    (t : Fin n → Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤))
    (hyt : ∀ k, (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
      (op m)).appTop).hom (y k) = t k)
    (hrel : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) t
      ((fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)) l) = 0)
    (hbij : Function.Bijective
      (coordinateHom (fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k))
        (D.limitChartHom C hchart L) t hrel))
    (hg'E : Algebra.Etale (globalFunctionsModel B S hS (D.stage m.1))
      (presentationAlgebra g'))
    (hg'S : Function.Surjective (PrimeSpectrum.comap (presentationStructureHom g'))) :
    ∃ i, m.1 ≤ i ∧ IsAffineSpace B S hS (D.system.obj (op i)) := by
  obtain ⟨p, hp⟩ := exists_specMap_of_globalHom B S hS (D.stage m.1)
    (globalFunctionsModel B S hS (D.stage m.1))
    (globalFunctionsModelEquiv B S hS (D.stage m.1)).toRingHom
  obtain ⟨pA, hpAiso, hpA⟩ := exists_isIso_specMapOfGlobalHom_of_isAffineSpace B S hS hterminal
    D.limitSpace (globalFunctionsModel B S hS D.limitSpace)
    (contains_spec_globalFunctionsModel B S hS D.limitSpace)
    (globalFunctionsModelEquiv B S hS D.limitSpace) hX
  obtain ⟨W, e, hW, hs, he⟩ := exists_iso_schemePoints_presentationAlgebra (B := B) (hS := hS)
    hterminal (contains_spec_globalFunctionsModel B S hS (D.stage m.1)) g' hg'E hg'S
  let v : yoneda.obj (C.siteDiagram.obj (D.toLimitSituation.stagesOverEquivalence.functor.obj
      (op m))) ⟶ schemePoints B S hS (Spec (CommRingCat.of (presentationAlgebra g'))) :=
    yonedaEquiv.symm (specMapOfGlobalHom (presentationAlgebra g')
    (coordinateHom g' (D.stageChartHom C hchart m) y hyrel))
  have hsq := commSq_chart_specOfGlobalFunctions B S hS (D.stage m.1)
    (D.toLimitSituation.stagesEtaleChart C hchart m) _
    (globalFunctionsModelEquiv B S hS (D.stage m.1)) g' y hyrel p
    (hp (D.toLimitSituation.stagesEtaleChart C hchart m))
  have hPB := D.isPullback_toLimit_coordinateHom C hchart L hterminal hchartSurj m g' y hyrel t hyt
    hrel hbij hpAiso (hpA (D.toLimitSituation.limitEtaleChart C L hchart))
    (hp (D.toLimitSituation.stagesEtaleChart C hchart m))
  exact D.exists_isAffineSpace_system_obj_of_isPullback (v := v ≫ e.inv) hconv m.1
    (C.isAffine_obj _) hW
    ((isEtale_iff_presheaf_of_yoneda B S hS _).2
      (D.toLimitSituation.stagesEtaleChart C hchart m).property)
    (isAffineSpace_schemePoints B S hS hterminal
      (contains_spec_globalFunctionsModel B S hS (D.stage m.1)))
    hs he (hsq.trans ((congrArg (v ≫ ·) (e.inv_hom_id_assoc _)).symm.trans
      (Category.assoc _ _ _).symm)) (L.isPullback_stage _)
    (hPB.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp)
      ((Category.assoc _ _ _).trans (Category.id_comp _).symm) (by simp) (by simp))

/-- The value of a polynomial at functions on the chart of a stage `m` restricts on the limit chart
to the value at the restricted functions. -/
private theorem appTop_π_eval₂_stageChartHom (L : AffineChartSystem.LimitBridge C)
    (m : D.toLimitSituation.Stages) {n : ℕ}
    (y : Fin n → Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op m), ⊤))
    (P : MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage m.1))) :
    (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app (op m)).appTop).hom
        (MvPolynomial.eval₂ (D.stageChartHom C hchart m) y P) =
      MvPolynomial.eval₂ (D.limitChartHom C hchart L)
        (fun k ↦ (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
          (op m)).appTop).hom (y k)) (MvPolynomial.map (D.modelProjection m.1) P) := by
  have h : ((((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
      (op m)).appTop).hom).comp (D.stageChartHom C hchart m) =
        (D.limitChartHom C hchart L).comp (D.modelProjection m.1) :=
    RingHom.ext fun z ↦ D.appTop_stagesSchemeCone_π_stageChartHom C hchart L m z
  rw [MvPolynomial.hom_eval₂, h, MvPolynomial.eval₂_map]

/-- The value of a polynomial at functions on the chart of a stage `m` restricts on the chart of a
later stage to the value at the restricted functions. -/
private theorem appTop_map_eval₂_stageChartHom {m m' : D.toLimitSituation.Stages} (h : m ≤ m')
    {n : ℕ} (y : Fin n → Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op m), ⊤))
    (P : MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage m.1))) :
    (((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map (homOfLE h).op).appTop).hom
        (MvPolynomial.eval₂ (D.stageChartHom C hchart m) y P) =
      MvPolynomial.eval₂ (D.stageChartHom C hchart m')
        (fun k ↦ (((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
          (homOfLE h).op).appTop).hom (y k))
        (MvPolynomial.map (D.modelTransition m.1 m'.1 h) P) := by
  have h' : ((((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
      (homOfLE h).op).appTop).hom).comp (D.stageChartHom C hchart m) =
        (D.stageChartHom C hchart m').comp (D.modelTransition m.1 m'.1 h) :=
    RingHom.ext fun z ↦ D.appTop_stagesSchemeDiagram_map_stageChartHom C hchart h z
  rw [MvPolynomial.hom_eval₂, h', MvPolynomial.eval₂_map]

/-- Under the site convention, let `q` be a family of `n` polynomials in `n` variables over the
global functions of a stage `j₀`, and let `t₁, …, tₙ` be functions on the limit chart which satisfy
`q` over the limit. Then at some stage `m ≥ j₀` there are functions on the chart of `m` which
satisfy `q` over `m` and restrict to `t₁, …, tₙ`. -/
theorem exists_ge_eval₂_map_eq_zero_of_siteContainsBaseChangeLimits
    (L : AffineChartSystem.LimitBridge C)
    (hconv : SiteContainsBaseChangeLimits B S hS D.system) (j₀ : D.toLimitSituation.Stages)
    {n : ℕ}
    (q : Fin n → MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage j₀.1)))
    (t : Fin n → Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤))
    (hrel : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) t
      (MvPolynomial.map (D.modelProjection j₀.1) (q l)) = 0) :
    ∃ (m : D.toLimitSituation.Stages) (hm : j₀ ≤ m)
      (y : Fin n →
        Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op m), ⊤)),
      (∀ k, (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
          (op m)).appTop).hom (y k) = t k) ∧
      ∀ l, MvPolynomial.eval₂ (D.stageChartHom C hchart m) y
        (MvPolynomial.map (D.modelTransition j₀.1 m.1 hm) (q l)) = 0 := by
  have : IsDirectedOrder I := inferInstance
  have hds := D.directedSystem_appTop_stagesSchemeDiagram C
  have hdsm := D.directedSystem_modelTransition
  have hcol := LimitSituation.isStagesColimit_chartAppTop D.toLimitSituation C L
  have hmodel := D.isStagesColimit_modelProjection_of_siteContainsBaseChangeLimits hconv
  obtain ⟨m, hm, y, hy⟩ := Ring.exists_ge_forall_eq_of_directed hcol.map_trans
    hcol.exists_map_eq t j₀
  obtain ⟨m', hmm', hm'⟩ := Ring.exists_ge_forall_eq_zero_of_directed hcol.exists_map_eq_zero
    (fun l ↦ MvPolynomial.eval₂ (D.stageChartHom C hchart m) y
      (MvPolynomial.map (D.modelTransition j₀.1 m.1 hm) (q l))) fun l ↦ by
    rw [appTop_π_eval₂_stageChartHom, funext hy,
      MvPolynomial.map_map_eq_of_comp hmodel.map_trans hm]
    exact hrel l
  refine ⟨m', hm.trans hmm', fun k ↦
    ((((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
      (homOfLE hmm').op).appTop).hom) (y k),
    fun k ↦ (hcol.map_trans m m' hmm' (y k)).trans (hy k), fun l ↦ ?_⟩
  have hmap : MvPolynomial.map (D.modelTransition j₀.1 m'.1 (hm.trans hmm')) (q l) =
      MvPolynomial.map (D.modelTransition m.1 m'.1 hmm')
        (MvPolynomial.map (D.modelTransition j₀.1 m.1 hm) (q l)) :=
    (MvPolynomial.map_map_eq_map_of_directedSystem
      (f := fun i j (h : i ≤ j) ↦ D.modelTransition i j h)
      (show j₀.1 ≤ m.1 from hm) (show m.1 ≤ m'.1 from hmm') (q l)).symm
  rw [hmap, ← appTop_map_eval₂_stageChartHom]
  exact hm' l

/-- If the limit is affine, then the global functions of the limit chart are an algebra over those
of the limit which is presented by `n` polynomials in `n` variables over a stage `j`; over that
stage the presented algebra is étale with surjective spectrum. -/
private theorem exists_presentation_limitChartHom (L : AffineChartSystem.LimitBridge C)
    (hterminal : IsTerminal S) (hchartSurj : IsSurjective B S hS chart)
    (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (hX : IsAffineSpace B S hS D.limitSpace.obj) :
    ∃ (n : ℕ) (j : I) (_ : D.base ≤ j)
      (q : Fin n → MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage j)))
      (t : Fin n → Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤)),
      Algebra.Etale (globalFunctionsModel B S hS (D.stage j)) (presentationAlgebra q) ∧
      Function.Surjective (PrimeSpectrum.comap (presentationStructureHom q)) ∧
      (∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) t
        (MvPolynomial.map (D.modelProjection j) (q l)) = 0) ∧
      ∀ g (_ : (fun k ↦ MvPolynomial.map (D.modelProjection j) (q k)) = g) (h),
        Function.Bijective (coordinateHom g (D.limitChartHom C hchart L) t h) := by
  have : IsDirectedOrder I := inferInstance
  obtain ⟨hE, hs⟩ := etale_globalFunctionsChartRestriction B S hS hterminal
    D.limitSpace (canonicalGlobalFunctionsModel B S hS D.limitSpace) hX
    (D.toLimitSituation.limitEtaleChart C L hchart) L.isAffine_pt
    (D.toLimitSituation.isSurjective_limitEtaleChart C L hchart hchartSurj)
  let : Algebra (globalFunctionsModel B S hS D.limitSpace)
      (Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤) : Type u) :=
    (D.limitChartHom C hchart L).toAlgebra
  have : Algebra.Etale (globalFunctionsModel B S hS D.limitSpace)
      (Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤) : Type u) := hE
  have := D.directedSystem_modelTransition
  have hmodel := D.isStagesColimit_modelProjection_of_siteContainsBaseChangeLimits hconv
  obtain ⟨n, j, hj, q, hqE, hqS, ⟨e⟩⟩ :=
    MvPolynomial.exists_ge_etale_surjective_quotient_of_directed hmodel.map_trans
      hmodel.exists_map_eq
      hmodel.exists_map_eq_zero
        (Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤) : Type u)
      hs D.base
  exact ⟨n, j, hj, q, _, hqE, hqS, fun l ↦ eval₂_mk_X_eq_zero _ e l,
    fun g hg h ↦ bijective_coordinateHom_of_algEquiv e hg _ (fun _ ↦ rfl) h⟩

end Charts

/-! ### An affine stage of a descent situation with affine limit -/

/-- Over a terminal base scheme and under the site convention, if the limit `X` of a descent
situation is affine, then so is some stage `X_i` with `i` at or beyond the distinguished index
([Stacks Project, Tag 07SQ]). -/
theorem exists_isAffineSpace_system_obj_of_isTerminal_of_siteContainsBaseChangeLimits
    (hterminal : IsTerminal S)
    (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (hX : IsAffineSpace B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAffineSpace B S hS (D.system.obj (op i)) := by
  have : Nonempty I := ⟨D.base⟩
  have : IsCofiltered Iᵒᵖ := inferInstance
  obtain ⟨U₀, chart, hU₀, hchartS, hchartE⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS
      (D.system.obj (op D.base)) (D.algebraicSpace D.base)).mp (D.quasiCompact D.base)
  have hchart : IsEtaleChart B S hS (D.system.obj (op D.base)) (CostructuredArrow.mk chart) :=
    (isEtale_iff_presheaf_of_yoneda B S hS chart).mp hchartE
  have hchartSurj := isSurjective_of_presheafSurjective B S hS chart hchartS
  let C := D.toLimitSituation.chartSystem ⟨U₀, hU₀⟩ chart
  let L := C.limitBridgeOfLimitInSite (C.limitInSite_of_siteContainsBaseChangeLimits hconv)
  have := D.directedSystem_modelTransition
  have hmodel := D.isStagesColimit_modelProjection_of_siteContainsBaseChangeLimits hconv
  obtain ⟨n, j, hj, q, t, hqE, hqS, hrel, hbij⟩ :=
    D.exists_presentation_limitChartHom C hchart L hterminal hchartSurj hconv hX
  obtain ⟨m, hm, y, hyt, hyrel⟩ :=
    D.exists_ge_eval₂_map_eq_zero_of_siteContainsBaseChangeLimits C hchart L hconv ⟨j, hj⟩ q t hrel
  have hmap (l) := MvPolynomial.map_map_eq_of_comp hmodel.map_trans hm (q l)
  have hrel' (l) := (congrArg (MvPolynomial.eval₂ (D.limitChartHom C hchart L) t) (hmap l)).trans
    (hrel l)
  obtain ⟨i, hi, hiaff⟩ :=
    D.exists_isAffineSpace_system_obj_of_presentation_of_siteContainsBaseChangeLimits C hchart L
      hterminal hchartSurj hconv hX m
      (fun k ↦ MvPolynomial.map (D.modelTransition j m.1 hm) (q k)) y hyrel t hyt hrel'
      (hbij _ (funext fun k ↦ (hmap k).symm) hrel')
      (etale_presentationAlgebra_map_of_le
        (f := fun a b (h : a ≤ b) ↦ D.modelTransition a b h) (show j ≤ m.1 from hm) q hqE)
      (surjective_comap_presentationStructureHom_map (D.modelTransition j m.1 hm) q hqS)
  exact ⟨i, m.2.trans hi, hiaff⟩

/-- Under the site convention, if the limit `X` of a descent situation is affine, then so is some
stage `X_i` with `i` at or beyond the distinguished index. -/
@[stacks 07SQ]
theorem exists_isAffineSpace_system_obj_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (hX : IsAffineSpace B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAffineSpace B S hS (D.system.obj (op i)) := by
  obtain ⟨i, hi, hres⟩ :=
    exists_isAffineSpace_system_obj_of_isTerminal_of_siteContainsBaseChangeLimits
      (D := D.viewOverIntegers B S hS)
      terminalIsTerminal (D.siteContainsBaseChangeLimits_viewOverIntegers hconv)
      ((isAffineSpace_viewOverIntegers_iff B S hS (F := D.limitCone.pt)).2 hX)
  exact ⟨i, hi,
    (isAffineSpace_viewOverIntegers_iff B S hS (F := D.system.obj (op i))).1 hres⟩

end ChartModels

end DescentSituation

end AlgebraicGeometry.Space

end
