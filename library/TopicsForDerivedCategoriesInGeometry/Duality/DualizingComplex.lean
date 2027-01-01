/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.RepresentedDualizing
public import SchemeTheory.MoreOnFlatness.NagataCompactification.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.RepresentedShriek
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCharts

/-!
# The upper shriek functor preserves dualizing complexes

Let `f : Y ⟶ X` be a separated morphism of finite type between Noetherian algebraic spaces.  If `K`
is a dualizing complex on `X`, then `f^!K` is a dualizing complex on `Y` ([GL26b, Lemma 3.3]).  For
étale presentations `t : V ⟶ Y` and `s : U ⟶ X` by affine schemes, the restriction of `f^!K` to the
étale presentation `V ×_X U ⟶ Y` is `g^!Ls^*K` for the projection `g : V ×_X U ⟶ U`, and the
statement holds for morphisms of schemes ([Stacks, Tag 0AA3]).

## Main results

* `DCAG.Duality.isDualizingOnRepresented_upperShriek_obj`: the case of a morphism of
  schemes.
* `DCAG.Duality.isDualizingComplexOnSpace_representedSpace_iff`: dualizing complexes on
  the algebraic space of a scheme.
* `DCAG.Duality.dplusQc_of_isDualizingComplexOnSpace`: a dualizing complex on a
  Noetherian algebraic space is bounded below.
* `DCAG.Duality.isDualizingComplexOnSpace_upperShriek_obj`: `f^!K` is a dualizing complex if `K` is
  (Lemma 3.3).

## Implementation notes

`f^!` is `upperShriek c` for a Nagata compactification `c` of `f`; the statements hold for every
compactification.  Dualizing complexes on algebraic spaces are AxiomMath's
`AlgebraicGeometry.Space.IsDualizingComplexOnSpace` ([Stacks, Tag 0E4Z]).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Stacks Project, Tag 0AA3](https://stacks.math.columbia.edu/tag/0AA3)
* [Stacks Project, Tag 0E4Y](https://stacks.math.columbia.edu/tag/0E4Y)
* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace DCAG.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Morphisms of schemes -/

/-- Being a dualizing complex on a represented space depends only on the isomorphism class. -/
theorem isDualizingOnRepresented_of_iso {T : BigFppfOver B S hS}
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    {M N : D B S hS (representedSpace T)} (e : M ≅ N) (h : IsDualizingOnRepresented B S hS T M) :
    IsDualizingOnRepresented B S hS T N := by
  obtain ⟨ω, hω, ⟨i⟩⟩ := h
  exact ⟨ω, hω, ⟨e.symm ≪≫ i⟩⟩

section Schemes

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- A dualizing complex on a represented space `h_U` corresponds, under the equivalence
`D_QCoh(𝒪_U) ≌ D_qc(h_U)` of [Stacks, Tag 071Q], to a dualizing complex on the scheme `U`. -/
theorem exists_isDualizingComplex_of_isDualizingOnRepresented {U : BigFppfOver B S hS}
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    (K : (AlgebraicSpace.Dqc (representedSpace U)).FullSubcategory)
    (hK : IsDualizingOnRepresented B S hS U K.obj) :
    ∃ M : DCAG.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj U),
      DCAG.Duality.IsDualizingComplex M.obj ∧
        Nonempty ((representedDualityQuasicoherentDerivedEquivalence B S hS U).functor.obj M ≅
          K) := by
  obtain ⟨M, ⟨e⟩⟩ : ∃ M, Nonempty
      ((representedDualityQuasicoherentDerivedEquivalence B S hS U).functor.obj M ≅ K) :=
    ⟨_, ⟨(representedDualityQuasicoherentDerivedEquivalence B S hS U).counitIso.app K⟩⟩
  exact ⟨M, (isDualizingOnRepresented_equivalence_functor_iff U M).1
    (isDualizingOnRepresented_of_iso ((ObjectProperty.ι _).mapIso e.symm) hK), ⟨e⟩⟩

/-- Let `g : W ⟶ U` be a morphism of the big fppf site whose underlying morphism of schemes is
separated and of finite type, with `U` Noetherian.  If `K` is a dualizing complex on `h_U`, then
`h_g^!K` is a dualizing complex on `h_W` ([Stacks, Tag 0AA3]). -/
theorem isDualizingOnRepresented_upperShriek_obj
    {W U : BigFppfOver B S hS} (g : W ⟶ U)
    [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj W)]
    [AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g)]
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g)]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map g)]
    (hUN : Space.IsNoetherian B S hS (representedSpace U).1)
    (c : Compactification (representedSpaceMap B S hS g))
    (K : (AlgebraicSpace.Dqc (representedSpace U)).FullSubcategory)
    (hK : IsDualizingOnRepresented B S hS U K.obj) :
    IsDualizingOnRepresented B S hS W ((upperShriek c hUN.1 hUN.2.1).obj K).obj := by
  obtain ⟨M, hM, ⟨i⟩⟩ := exists_isDualizingComplex_of_isDualizingOnRepresented K hK
  obtain ⟨j, -⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    ((BigFppfOver.toScheme B S hS).map g)
  obtain ⟨e⟩ := nonempty_representedShriek_iso g j c
  have h := (isDualizingOnRepresented_equivalence_functor_iff W _).2
    (DCAG.Duality.isDualizingComplex_upperShriek_obj
      (DCAG.Duality.ftsHomToBase ((BigFppfOver.toScheme B S hS).map g)) j M hM)
  exact isDualizingOnRepresented_of_iso
    ((ObjectProperty.ι _).mapIso (e.app M ≪≫ (upperShriek c hUN.1 hUN.2.1).mapIso i)) h

/-- A dualizing complex on a scheme `U` has bounded below cohomology, as an object of
`D_qc(h_U)`. -/
theorem exists_isZero_homology_of_isDualizingOnRepresented {U : BigFppfOver B S hS}
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    (K : (AlgebraicSpace.Dqc (representedSpace U)).FullSubcategory)
    (hK : IsDualizingOnRepresented B S hS U K.obj) :
    ∃ n₀ : ℤ, ∀ n < n₀, IsZero ((DerivedCategory.homologyFunctor _ n).obj K.obj) := by
  obtain ⟨M, hM, ⟨i⟩⟩ := exists_isDualizingComplex_of_isDualizingOnRepresented K hK
  obtain ⟨n₀, h₀⟩ := DCAG.Duality.isBoundedBelow_of_isDualizingComplex _ hM
  refine ⟨n₀, fun n hn ↦ ?_⟩
  exact (((isZero_representedZariskiPullback_iff U _ (M.property n)).2 (h₀ n hn)).of_iso
    (C1764Prereq.representedDualityHomologyIso U M n)).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso ((ObjectProperty.ι _).mapIso i.symm))

end Schemes

/-! ### Restriction to étale charts -/

/-- For an étale morphism `φ : h_U ⟶ X` from a scheme, the restriction of `K` to `U` is a dualizing
complex if and only if `Lφ^*K` is one. -/
theorem isDualizingRestriction_iff_pull {X : AlgebraicSpaces B S hS}
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (K : D B S hS X) (U : BigFppfOver B S hS)
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)] (φ : representedSpace U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ.hom) :
    IsDualizingRestriction B S hS X.1 X.2 hN K U φ.hom hφ ↔
      IsDualizingOnRepresented B S hS U ((pull φ).obj K) := by
  let e := (smallEtaleDerivedModulePullbackIsoEtale B S hS φ
    (isEtale_of_presheaf_etale B S hS hφ)).app K
  exact ⟨isDualizingOnRepresented_of_iso e.symm, isDualizingOnRepresented_of_iso e⟩

/-- For a locally Noetherian scheme `U`, an object of `D_qc(h_U)` is a dualizing complex on the
algebraic space `h_U` if and only if it is one on the scheme `U`: the identity is an étale
presentation of `h_U` ([Stacks, Tag 0E4Y]). -/
theorem isDualizingComplexOnSpace_representedSpace_iff {U : BigFppfOver B S hS}
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    (hN : HasEtaleLocalProperty B S hS (representedSpace U).1
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (K : (AlgebraicSpace.Dqc (representedSpace U)).FullSubcategory) :
    IsDualizingComplexOnSpace B S hS (representedSpace U).1 (representedSpace U).2 hN K ↔
      IsDualizingOnRepresented B S hS U K.obj := by
  have hét := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj U))
  have h := isDualizingRestriction_iff_pull hN K.obj U (𝟙 (representedSpace U)) hét
  have e := (smallEtaleDerivedModulePullbackIdIso B S hS (representedSpace U)).app K.obj
  refine ⟨fun hK ↦ isDualizingOnRepresented_of_iso e (h.1 (hK U _ hét)), fun hK ↦ ?_⟩
  exact (forall_isDualizingOnChart_iff_exists_surjective B S hS _ _ hN K).2
    ⟨U, 𝟙 _, hét, (presheafSurjective_iff_isSurjective_yoneda B S hS _ (representedSpace U).2 U _).2
      fun x ↦ ⟨x, congrFun (pointsMap_id B S hS _) x⟩,
      h.2 (isDualizingOnRepresented_of_iso e.symm hK)⟩

/-- A dualizing complex `K` on a Noetherian algebraic space `X` lies in `D^+_qc(X)`: its restriction
to an étale presentation by an affine scheme is a dualizing complex, hence bounded below. -/
theorem dplusQc_of_isDualizingComplexOnSpace
    {X : AlgebraicSpaces B S hS} (hXN : Space.IsNoetherian B S hS X.1)
    (K : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hK : IsDualizingComplexOnSpace B S hS X.1 X.2 hXN.2.2 K) : DplusQc X K.obj := by
  obtain ⟨U, hU, -, hU₀, -, -⟩ := exists_noetherian_chart X hXN
  have : AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj U.1.left) := hU₀
  have h := (isDualizingRestriction_iff_pull hXN.2.2 K.obj U.1.left (chartToSpace B S hS X U)
    U.2).1 (hK U.1.left U.1.hom U.2)
  obtain ⟨n₀, h₀⟩ := exists_isZero_homology_of_isDualizingOnRepresented (U := U.1.left)
    ((pullQc (chartToSpace B S hS X U)).obj K) h
  exact ⟨⟨n₀, fun n hn ↦ AlgebraicSpace.isZero_homology_of_pull_chart X U hU K.obj K.property n
    (h₀ n hn)⟩, K.property⟩

/-! ### The upper shriek of a dualizing complex -/

section Lemma33

variable {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}

/-- For étale charts `t : V ⟶ Y` of a space over `X` and `s : U ⟶ X`, the fibre product `V ×_X U` is
represented by an object `W` of the site. -/
theorem exists_isPullback_representedSpace {V U : BigFppfOver B S hS}
    (g : representedSpace V ⟶ X) (s : representedSpace U ⟶ X) :
    ∃ (W : BigFppfOver B S hS) (q : W ⟶ V) (p : W ⟶ U),
      IsPullback (representedSpaceMap B S hS q) (representedSpaceMap B S hS p) g s := by
  have : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hs : yoneda.relativelyRepresentable s.hom :=
    Functor.relativelyRepresentable.of_diag X.2.diagonal_representable s.hom
  refine ⟨hs.pullback g.hom, hs.snd g.hom, yoneda.preimage (hs.fst g.hom), ?_⟩
  refine IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) ?_
  have h := (hs.isPullback g.hom).flip
  rw [← yoneda.map_preimage (hs.fst g.hom)] at h
  exact h

/-- Let `W = V ×_X U` for a morphism `g : V ⟶ X` separated of finite type and a separated étale
morphism `s : U ⟶ X`, with `V`, `U` quasi-compact schemes, `V` and `X` Noetherian.  Then the scheme
`W` is locally Noetherian, and the projection `p : W ⟶ U` is separated of finite type. -/
theorem isNoetherian_and_isSeparated_of_isPullback {W V U : BigFppfOver B S hS} {q : W ⟶ V}
    {p : W ⟶ U} {g : representedSpace V ⟶ X} {s : representedSpace U ⟶ X}
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    (hXN : Space.IsNoetherian B S hS X.1)
    (hVN : Space.IsNoetherian B S hS (representedSpace V).1)
    (hgsep : Space.IsSeparated B S hS g.hom) (hgft : Space.IsFiniteType B S hS g.hom)
    (hU : IsQuasiCompactSpace B S hS (representedSpace U).1)
    (hssep : Space.IsSeparated B S hS s.hom) (hsét : IsEtale B S hS s.hom)
    (sq : IsPullback (representedSpaceMap B S hS q) (representedSpaceMap B S hS p) g s) :
    IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj W) ∧
      AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map p) ∧
      LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map p) ∧
      QuasiCompact ((BigFppfOver.toScheme B S hS).map p) := by
  have hqét : IsEtale B S hS (representedSpaceMap B S hS q).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sq.flip hsét
  have hsqc : IsQuasiCompact B S hS s.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXN.2.1 hU s.hom
  have hWN : Space.IsNoetherian B S hS (representedSpace W).1 :=
    isNoetherian_of_isFiniteType_of_isQuasiSeparated (representedSpace W).2
      (representedSpace V).2 (representedSpaceMap B S hS q).hom
      ⟨isLocallyOfFiniteType_of_isEtale B S hS (representedSpace V).2 hqét,
        isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom _ _ _ sq).flip hsqc⟩
      (isQuasiSeparated_of_isSeparated B S hS
        (isSeparated_of_isPullback_algebraicSpaces B S hS sq.flip hssep)) hVN
  have hpsep := isSeparated_of_isPullback_algebraicSpaces B S hS sq hgsep
  have hpft := isFiniteType_of_isPullback_of_isAlgebraicSpace B S hS (representedSpace W).2
    (representedSpace V).2 (representedSpace U).2 X.2 (AlgebraicSpaces.isPullback_hom _ _ _ sq) hgft
  have h₂ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map p) :=
    (isLocallyOfFiniteType_yoneda_map_iff B S hS p).1 hpft.1
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj W) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hWN.1
  exact ⟨LocallyOfFiniteType.isLocallyNoetherian ((BigFppfOver.toScheme B S hS).map p),
    (isSeparated_yoneda_map_iff B S hS p).1 hpsep, h₂, quasiCompact_of_compactSpace _⟩

/-- Let `f : Y ⟶ X` be separated of finite type, `t : V ⟶ Y` étale and separated and `s : U ⟶ X`
étale, all spaces being Noetherian, and let `W = V ×_X U`, with projections `q` to `V` and `p` to
`U`.  Then `L(t ∘ q)^*f^!K ≅ p^!Ls^*K` for `K ∈ D^+_qc(X)`: the isomorphism is the composite
`Lq^*Lt^*f^!K ≅ Lq^*t^!f^!K ≅ Lq^*(f ∘ t)^!K ≅ p^!Ls^*K`. -/
theorem nonempty_pullQc_upperShriek_iso {V U W : AlgebraicSpaces B S hS} {t : V ⟶ Y} {s : U ⟶ X}
    {q : W ⟶ V} {p : W ⟶ U} (sq : IsPullback q p (t ≫ f) s)
    (hVN : Space.IsNoetherian B S hS V.1)
    (hYN : Space.IsNoetherian B S hS Y.1)
    (hUN : Space.IsNoetherian B S hS U.1)
    (hXN : Space.IsNoetherian B S hS X.1)
    (htsep : Space.IsSeparated B S hS t.hom) (htét : IsEtale B S hS t.hom)
    (hsét : IsEtale B S hS s.hom) (c : Compactification f) (c' : Compactification (t ≫ f))
    (K : (AlgebraicSpace.Dqc X).FullSubcategory) (hK : DplusQc X K.obj) :
    Nonempty ((upperShriek (compactificationBaseChange sq c') hUN.1 hUN.2.1).obj
        ((pullQc s).obj K) ≅
      (pullQc (q ≫ t)).obj ((upperShriek c hXN.1 hXN.2.1).obj K)) := by
  obtain ⟨ct⟩ := nonempty_compactification t hYN.1 hYN.2.1 htsep
    (isFiniteType_of_isNoethSepFpHom (isNoethSepFpHom_of_isEtale hVN hYN htsep htét))
  obtain ⟨e₂⟩ := nonempty_upperShriek_iso_pullQc_of_isEtale hVN hYN htsep htét ct
  obtain ⟨e₀⟩ := nonempty_upperShriek_comp_iso hVN hYN hXN ct c c' K hK
  have hbc := isIso_shriekBaseChange_app_of_isFlat sq c' hXN hUN
    (isFlat_of_isEtale B S hS hsét) K hK
  exact ⟨(asIso ((shriekBaseChange sq c' hXN hUN
      (isFlat_of_isEtale B S hS hsét)).app K)).symm ≪≫
    (pullQc q).mapIso (e₀ ≪≫ e₂.app _) ≪≫
    (quasicoherentDerivedModulePullbackCompIso q t).app _⟩

/-- The composition of a separated morphism of finite type with a separated étale morphism of
Noetherian spaces is separated of finite type. -/
private lemma isSeparated_and_isFiniteType_comp {V : AlgebraicSpaces B S hS} {t : V ⟶ Y}
    (ht : IsNoethSepFpHom t) (hsep : Space.IsSeparated B S hS f.hom)
    (hft : Space.IsFiniteType B S hS f.hom) :
    Space.IsSeparated B S hS (t ≫ f).hom ∧ Space.IsFiniteType B S hS (t ≫ f).hom :=
  ⟨isSeparated_comp B S hS t.hom f.hom ht.separated hsep,
    isFiniteType_comp B S hS V.2 Y.2 X.2 t.hom f.hom (isFiniteType_of_isNoethSepFpHom ht) hft⟩

/-- A complex on a locally Noetherian space is dualizing if its pullback along one étale surjective
morphism from a scheme is. -/
private lemma isDualizingComplexOnSpace_of_isDualizingOnRepresented
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {W : BigFppfOver B S hS}
    [AlgebraicGeometry.IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj W)]
    {w : representedSpace W ⟶ Y} (hw : IsEtale B S hS w.hom) (hw' : IsSurjective B S hS w.hom)
    (L : (AlgebraicSpace.Dqc Y).FullSubcategory)
    (h : IsDualizingOnRepresented B S hS W ((pullQc w).obj L).obj) :
    IsDualizingComplexOnSpace B S hS Y.1 Y.2 hY L :=
  (forall_isDualizingOnChart_iff_exists_surjective B S hS Y.1 Y.2 hY _).2
    ⟨W, w.hom, presheaf_etale_of_isEtale B S hS hw,
      (presheafSurjective_iff_isSurjective_yoneda B S hS Y.1 Y.2 W _).2 hw',
      (isDualizingRestriction_iff_pull hY _ W w _).2 h⟩

/-- **Lemma 3.3** (`lem:pullback_dualizing_complex`).  Let `f : Y ⟶ X` be a separated morphism of
finite type between Noetherian algebraic spaces.  If `K` is a dualizing complex on `X`, then `f^!K`
is a dualizing complex on `Y`, for every Nagata compactification of `f` defining `f^!`.

Source statement: Let $f\colon Y \to X$ be a separated morphism of finite type between Noetherian
algebraic spaces.  If $K$ is a dualizing complex on $X$, then $f^! K$ is a dualizing complex on
$Y$.

The proof uses Lemma 3.2 (`nonempty_upperShriek_iso_pullQc_of_isEtale`), [GL26, Lemma 2.21]
(`nonempty_upperShriek_comp_iso`), [GL26, Lemmas 2.19 and 2.23], and AxiomMath's
`DCAG.Duality.isDualizingComplex_upperShriek_obj` ([Stacks, Tag 0AA3]) and
`Space.forall_isDualizingOnChart_iff_exists_surjective` ([Stacks, Tag 0E4Y]). -/
@[paper GL26b "lem:pullback_dualizing_complex"]
theorem isDualizingComplexOnSpace_upperShriek_obj (hYN :
    Space.IsNoetherian B S hS Y.1)
    (hXN : Space.IsNoetherian B S hS X.1)
    (hsep : Space.IsSeparated B S hS f.hom)
    (hft : Space.IsFiniteType B S hS f.hom) (c : Compactification f)
    (K : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hK : IsDualizingComplexOnSpace B S hS X.1 X.2 hXN.2.2 K) :
    IsDualizingComplexOnSpace B S hS Y.1 Y.2 hYN.2.2
      ((upperShriek c hXN.1 hXN.2.1).obj K) := by
  -- étale presentations `t : V ⟶ Y` and `s : U ⟶ X` by affine schemes
  obtain ⟨V, hV, -, -, hVN, hVqa⟩ := exists_noetherian_chart Y hYN
  obtain ⟨U, hU, -, hU₀, hUN, hUqa⟩ := exists_noetherian_chart X hXN
  let t := chartToSpace B S hS Y V
  let s := chartToSpace B S hS X U
  have htét : IsEtale B S hS t.hom := isEtale_chartToSpace B S hS Y V
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X U
  have ht := isNoethSepFpHom_of_isEtale hVN hYN hVqa.isSeparated htét
  -- the fibre product `W = V ×_X U`, with projections `q` to `V` and `p` to `U`
  obtain ⟨W, q, p, sq⟩ := exists_isPullback_representedSpace (t ≫ f) s
  have : AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) := hU₀
  obtain ⟨hgsep, hgft⟩ := isSeparated_and_isFiniteType_comp ht hsep hft
  have hqét : IsEtale B S hS (representedSpaceMap B S hS q).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sq.flip hsét
  obtain ⟨hWN, hp₁, hp₂, hp₃⟩ := isNoetherian_and_isSeparated_of_isPullback hXN hVN hgsep hgft
    hUN.1 hUqa.isSeparated hsét sq
  obtain ⟨c'⟩ := nonempty_compactification (t ≫ f) hXN.1 hXN.2.1 hgsep hgft
  have hK' := dplusQc_of_isDualizingComplexOnSpace hXN K hK
  obtain ⟨e⟩ := nonempty_pullQc_upperShriek_iso sq hVN hYN hUN hXN ht.separated htét hsét c c' K hK'
  -- `Ls^*K` is a dualizing complex on `U`, hence `p^!Ls^*K` is one on `W`
  have hsK := (isDualizingRestriction_iff_pull hXN.2.2 K.obj U.1.left s U.2).1
    (hK U.1.left U.1.hom U.2)
  have hpK := isDualizingOnRepresented_upperShriek_obj p hUN (compactificationBaseChange sq c')
    ((pullQc s).obj K) hsK
  -- `t ∘ q` is an étale presentation of `Y`
  exact isDualizingComplexOnSpace_of_isDualizingOnRepresented hYN.2.2
    (isEtale_comp B S hS hqét htét)
    (isSurjective_comp B S hS (isSurjective_of_isPullback B S hS sq.flip hU) hV) _
    (isDualizingOnRepresented_of_iso ((Dqc _).ι.mapIso e) hpK)

end Lemma33

end DCAG.Duality
