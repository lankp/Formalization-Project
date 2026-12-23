/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import FourierMukai.WeakApproximability.AlgebraicSpace.RepresentedPushforward
import FourierMukai.BaseChange.ComparisonMaps
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSupportInvariance
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackBounded
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceComp
import FourierMukai.BaseChange.BaseChangeIsomorphisms
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedTfae

/-!
# LP26 Lemma 5.7: `Rj_*` along a quasi-compact open immersion, over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), **Lemma 5.7**
(`lem:qcqs_open_pushforward`): for `j : U ⟶ X` a quasi-compact open immersion of algebraic
spaces with `X` quasi-compact,

1. `Rj_* : D_qc(U) ⥤ D_qc(X)` (it lands in `D_qc(X)`) preserves small coproducts;
2. there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`;
3. for any open `V ⊆ |U|`, the same holds for the restriction
   `Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ V}(X)`.

`push_of_isOpenImmersion` states 1–2 and the fact that `Rj_*` sends `D_{qc,|U| ∖ V}(U)` into
`D_{qc,|X| ∖ V}(X)`; `push_of_isOpenImmersion_supported` states 1–2 for the restricted functor.

## Proof

An open immersion is a monomorphism, hence quasi-separated (`isQuasiSeparated_of_mono'`, AxiomMath's
two-line proof, reproduced).

* `Rj_*` maps `D_qc(U)` into `D_qc(X)` (Stacks 08FA,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`) and preserves
  coproducts (Stacks 08FB, `AlgebraicGeometry.Space.preservesColimit_derivedModulePushforward`).
* The bound.  `X` being quasi-compact, it has an étale surjective presentation `s : W ⟶ X` by an
  affine scheme (Stacks 03H6; AxiomMath's
  `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`).  In the fibered square
  `s' : U ×_X W ⟶ U`, `j' : U ×_X W ⟶ W`, the space `U ×_X W` is a scheme, as `j` is representable
  by schemes, `j'` is a quasi-compact open immersion and `s'` is étale
  (`exists_isPullback_representedSpaceMap`).  By Lipman's
  Proposition 3.9.2 (`exists_nonneg_forall_isLE_push_representedSpaceMap`) there is `r ≥ 0` with
  `Rj'_* D^{≤ 0}_qc(U ×_X W) ⊆ D^{≤ r}(W)`.  For `E ∈ D^{≤ 0}_qc(U)`, `L(s')^*E` lies in
  `D^{≤ 0}_qc(U ×_X W)` (Stacks 08F4,
  `AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`, and
  `isZero_homology_pull_of_isEtale`, `s'` being flat),
  and, `s` being flat, the square is Tor independent (Stacks 08IP,
  `AlgebraicGeometry.Space.torIndependent_of_isFlat_left`,
  `AlgebraicGeometry.Space.TorIndependent.symm`), so `Ls^* Rj_* E ≅ Rj'_* L(s')^* E` by Stacks 08IR
  (`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`) and `Ls^* Rj_*
  E ∈ D^{≤ r}(W)`.  As `s` is étale, `Hⁱ(Ls^* Rj_* E)` is the restriction of `Hⁱ(Rj_* E)` to `W`
  (`smallEtaleDerivedModulePullbackIsoEtale`, `Functor.mapDerivedCategoryHomologyIso`); its support
  is the preimage of that of `Hⁱ(Rj_* E)` (AxiomMath's
  `supportOfSheaf_toSheaf_etaleModulePullback`), so, `s` being surjective, a sheaf on `X` whose
  restriction to `W` vanishes has empty support and is zero (Stacks 04K5,
  `AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`). Hence `Hⁱ(Rj_* E) = 0` for `i > r`.
* The support (`push_dqcSupported`).  For `E ∈ D_{qc,|U| ∖ V}(U)`, let `ι : V ⟶ U` be the open
  subspace with points `V` (Stacks 03BZ, AxiomMath's `openSubspaceOfPoints`) and `v = ι ≫ j`, the
  open immersion of the open subspace of `X` with points `j(V)`.  As `v` factors through the
  monomorphism `j`, the base change of `j` along `v` is the identity of `V`; `v` being flat (étale),
  by Stacks 08IR `Lv^* Rj_* E ≅ R(𝟙)_* Lι^* E`, and `Lι^* E`, the restriction of `E` to `V`, is
  zero (Stacks 08GF, 04K5,
  `AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint`).  An object whose
  restriction along the étale `v` vanishes is supported off `|v|(|V|) = j(V)`
  (`AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback`).
* The restricted statements of `push_of_isOpenImmersion_supported` follow, since coproducts and the
  bound are computed in `D(𝒪)`.

## Rendering

* `Rj_*` is `Spaces.push j` (AxiomMath's `smallEtaleDerivedModulePushforward`) on all of `D(𝒪_U)`;
  that it lands in `D_qc(X)` is Stacks 08FA (1)
  (`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`).
* The declarations of this file state the lemma on `D(𝒪)`: "preserves small coproducts" is the
  preservation by `Rj_*` of the coproduct of every `Type u`-indexed family of objects of
  `D_qc(U)`.  They are variants; the statement as printed, for the functors
  `Rj_* : D_qc(U) ⥤ D_qc(X)` and `D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)`, is
  `preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion`
  (`FourierMukai/WeakApproximability/AlgebraicSpace/OpenPushforwardQc.lean`).
* `D^{≤ n}` is `E.IsLE n` (Mathlib's standard `t`-structure on `D(𝒪)`).
* `j(V)` is the image of `V` under the points map of `j`, and `|X| ∖ V` is `(j '' V)ᶜ`.

## Assumptions

`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`, the tagged AxiomMath
inputs `AlgebraicGeometry.Space.preservesColimit_derivedModulePushforward`,
the scheme bound `Stacks.Duality.exists_isLE_derivedPushforward_obj_anyModel` (Stacks 08D5 (2)),
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`,
`AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint`,
`AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback` and
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`,
`AlgebraicGeometry.Space.torIndependent_of_isFlat_left`,
`AlgebraicGeometry.Space.TorIndependent.symm` (`FourierMukai/BaseChange/TorIndependence.lean`);
nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.LP26

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

open Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An isomorphism of presheaves on the big fppf site is quasi-compact.  This is AxiomMath's
`AlgebraicGeometry.Space.isQuasiCompact_of_isIso` (`Stacks/QuasiSeparatedDiagonal.lean`,
outside the import list), reproduced with its proof (Apache 2.0). -/
theorem isQuasiCompact_of_isIso' {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G)
    [IsIso e] : IsQuasiCompact B S hS e := by
  intro Z _ hqc g
  have : IsIso (pullback.fst g e) := (IsPullback.of_hasPullback g e).isIso_fst_of_isIso
  exact hqc.of_iso B S hS (asIso (pullback.fst g e)).symm

/-- A monomorphism of presheaves on the big fppf site is quasi-separated: its diagonal is an
isomorphism.  AxiomMath's `AlgebraicGeometry.Space.isQuasiSeparated_of_mono`
(`Stacks/QuasiSeparatedDiagonal.lean`, outside the import list), reproduced with its proof. -/
theorem isQuasiSeparated_of_mono' {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ G)
    [Mono g] : IsQuasiSeparated B S hS g :=
  isQuasiCompact_of_isIso' (pullback.diagonal g)

/-- An open immersion of algebraic spaces is quasi-separated. -/
theorem isQuasiSeparated_of_isOpenImmersion {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) : IsQuasiSeparated B S hS j.hom :=
  have : Mono j.hom := mono_of_presheaf_isOpenImmersion hj
  isQuasiSeparated_of_mono' j.hom

/-- `Lf^*` along an étale `f` commutes with cohomology sheaves: if `Hʲ(E) = 0` then
`Hʲ(Lf^* E) = 0` (`Lf^* ≅ (f^*)_D`, `smallEtaleDerivedModulePullbackIsoEtale`, and an exact
functor commutes with cohomology, `Functor.mapDerivedCategoryHomologyIso`). -/
theorem isZero_homology_pull_of_isEtale {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) (j : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E)) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj E)) := by
  have e₁ := (smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).app E
  have e₂ := ((etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategoryHomologyIso j).app E
  exact (((etaleModulePullback.{u, u} B S hS f hf).map_isZero h).of_iso e₂).of_iso
    ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).mapIso e₁)

/-- `D^{≤ r}` is detected on an étale cover: for `s : W ⟶ X` étale and surjective, if `Ls^*F` lies
in `D^{≤ r}(W)` then `F` lies in `D^{≤ r}(X)`. -/
theorem isLE_of_isLE_pull_of_isEtale_of_isSurjective {W X : AlgebraicSpaces B S hS} (s : W ⟶ X)
    (hs : IsEtale B S hS s.hom) (hssurj : IsSurjective B S hS s.hom) (F : D B S hS X) (r : ℤ)
    (h1 : ((pull s).obj F).IsLE r) : F.IsLE r := by
  -- `Hⁱ(Ls^* F)` is the restriction of `Hⁱ(F)` to `W` (`s` étale), and a sheaf on `X`
  -- whose restriction to `W` vanishes is zero (`s` surjective)
  rw [DerivedCategory.isLE_iff]
  intro i hi
  let H := (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
    F
  have h2 : IsZero ((etaleModulePullback.{u, u} B S hS s hs).obj H) :=
    ((DerivedCategory.isLE_iff _ r).1 h1 i hi).of_iso
      ((((etaleModulePullback.{u, u} B S hS s hs).mapDerivedCategoryHomologyIso i).app
        F).symm ≪≫
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS W.1 W.2) i).mapIso
          ((smallEtaleDerivedModulePullbackIsoEtale B S hS s hs).app F)).symm)
  have h3 := ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) W _).2 h2
  rw [supportOfSheaf_toSheaf_etaleModulePullback B S hS s hs] at h3
  refine ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) X H).1
    (Set.eq_empty_of_forall_notMem fun x hx => ?_)
  obtain ⟨w, rfl⟩ := hssurj x
  exact Set.eq_empty_iff_forall_notMem.1 h3 w hx

/-- **A quasi-compact open immersion onto an affine scheme is a morphism of schemes.**  Let
`j : U ⟶ X` be a quasi-compact open immersion of algebraic spaces and `s : h_W ⟶ X` a morphism with
`W` affine.  As `j` is representable by schemes, `U ×_X W` is a scheme `W'`, and `W' ⟶ W` is a
quasi-compact open immersion of schemes. -/
theorem exists_isPullback_representedSpaceMap {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (W : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    (s : yonedaSpace B S hS W ⟶ X) :
    ∃ (W' : BigFppfOver B S hS) (g : W' ⟶ W) (s' : yonedaSpace B S hS W' ⟶ U),
      IsPullback s' (representedSpaceMap B S hS g) j s ∧
        _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map g) ∧
        QuasiCompact ((BigFppfOver.toScheme B S hS).map g) := by
  let g := hj.rep.snd s.hom
  have sq := hj.rep.isPullback s.hom
  have hgqc : IsQuasiCompact B S hS (yoneda.map g) := isQuasiCompact_of_isPullback B S hS sq hjqc
  refine ⟨_, g, ObjectProperty.homMk (hj.rep.fst s.hom),
    IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ sq.w) sq,
    hj.property_snd s.hom, ?_⟩
  -- `h_{W'}` is quasi-compact, as the base change of `h_{W'} ⟶ h_W` along the identity
  have hW' : IsQuasiCompactSpace B S hS (yoneda.obj (hj.rep.pullback s.hom)) := by
    have : IsIso (pullback.snd (𝟙 (yoneda.obj W)) (yoneda.map g)) :=
      (IsPullback.of_hasPullback (𝟙 (yoneda.obj W)) (yoneda.map g)).isIso_snd_of_isIso
    exact (hgqc _ (isAlgebraicSpace_yoneda B S hS W)
      (isQuasiCompact_yoneda_of_compact B S hS W inferInstance)
      (𝟙 (yoneda.obj W))).of_iso B S hS (asIso (pullback.snd (𝟙 _) (yoneda.map g)))
  have := compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hW'
  exact quasiCompact_of_compactSpace _

/-- The identity of an algebraic space is an open immersion. -/
theorem isOpenImmersion_id (X : AlgebraicSpaces B S hS) :
    IsOpenImmersion B S hS (𝟙 X.1) := by
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsMultiplicative := inferInstance
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso := inferInstance
  change MorphismProperty.presheaf _ (𝟙 X.1)
  exact MorphismProperty.id_mem _ _

section

variable {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)

/-- **Support under `Rj_*`** (part of Lemma 5.7, `lem:qcqs_open_pushforward`): for `j` a
quasi-compact open immersion and `V ⊆ |U|` open, `Rj_*` sends `D_{qc,|U| ∖ V}(U)` into
`D_{qc,|X| ∖ j(V)}(X)`.  Proof: with `v : V ⟶ X` the open subspace with points `j(V)`,
the base change of `j` along `v` is the identity of `V`, and `v` is flat, so by Stacks 08IR
`Lv^* Rj_* E` is the restriction of `E` to `V`, which is zero; hence `Rj_* E` is supported on
`|X| ∖ j(V)`.  `Rj_* E ∈ D_qc(X)` is Stacks 08FA (1). -/
theorem push_dqcSupported
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (V : Set (points B S hS U.1)) (hV : IsOpen V) {E : D B S hS U}
    (hE : DqcSupported U Vᶜ E) :
    DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E) := by
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  refine ⟨AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc hjqs E
    hE.1, ?_⟩
  -- the open subspace `ι : V ⟶ U` with points `V`, and `v = ι ≫ j`
  have hVsub := isOpenSubspace_openSubspaceOfPoints B S hS U.2 V hV
  let V' : AlgebraicSpaces B S hS := ⟨(openSubspaceOfPoints B S hS U.1 V).toFunctor, hVsub.1⟩
  let ι : V' ⟶ U := ObjectProperty.homMk (openSubspaceOfPoints B S hS U.1 V).ι
  have hrange : Set.range (pointsMap B S hS V'.1 ι.hom) = V :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS V
  have hjet := isEtale_of_isOpenImmersion B S hS hj
  have hv : IsEtale B S hS (ι ≫ j).hom :=
    isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hVsub.2) hjet
  -- `v` factors through the monomorphism `j`: the base change of `j` along `v` is `𝟙 V`
  have : Mono j := Functor.mono_of_mono_map (ObjectProperty.ι _)
    (mono_of_presheaf_isOpenImmersion hj)
  have sq : IsPullback ι (𝟙 V') j (ι ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  -- Stacks 08IR, the square being Tor independent as `v` is flat:
  -- `Lv^* Rj_* E ≅ R(𝟙)_* Lι^* E`
  have := Spaces.BaseChange.isIso_baseChange_map_of_torIndependent sq hjqc hjqs
    (Space.TorIndependent.symm B S hS
      (Space.torIndependent_of_isFlat_left (ι ≫ j) j (isFlat_of_isEtale B S hS hv))) E hE.1
  let e : (pull (ι ≫ j)).obj ((push j).obj E) ≅ (push (𝟙 V')).obj ((pull ι).obj E) :=
    asIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj j) (pullPushAdj (𝟙 V'))
      (BaseChange.moduleCompIso (𝟙 V') (ι ≫ j))
      (BaseChange.moduleCompIso ι j ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w)) E)
  -- the restriction `Lι^* E` of `E` to `V` is zero, as `E` is supported on `|U| ∖ V`
  have h0 : IsZero ((pull ι).obj E) :=
    AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint ι Vᶜ E hE.2
      (by rw [hrange]; exact disjoint_compl_right)
  have h1 : IsZero ((pull (ι ≫ j)).obj ((push j).obj E)) :=
    (isZero_push_obj (𝟙 V') h0).of_iso e
  -- hence `Rj_* E` is supported off `|v|(|V|) = j(V)`
  have h2 :=
    (AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS)
    (ι ≫ j) hv _
    (h1.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS _ hv).app _).symm)
  have hrange' : Set.range (pointsMap B S hS V'.1 (ι ≫ j).hom) =
      pointsMap B S hS U.1 j.hom '' V := by
    rw [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Set.range_comp, hrange]
  rwa [hrange'] at h2

end

/-- **Lemma 5.7** (`lem:qcqs_open_pushforward`), variant on `D(𝒪)`: let `j : U ⟶ X` be a
quasi-compact open immersion of algebraic spaces with `X` quasi-compact.  Then

1. `Rj_*` sends `D_qc(U)` into `D_qc(X)`;
2. `Rj_*` preserves the (`Type u`-indexed) coproducts of objects of `D_qc(U)`;
3. there is `r ≥ 0` with `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}(X)`;
4. for every open `V ⊆ |U|`, `Rj_*` sends `D_{qc,|U| ∖ V}(U)` into `D_{qc,|X| ∖ j(V)}(X)`.

The statement as printed, for the functors between the full subcategories, is
`preservesCoproducts_and_isLE_pushQc_of_isOpenImmersion`
(`FourierMukai/WeakApproximability/AlgebraicSpace/OpenPushforwardQc.lean`).  Proof (module
docstring, "Proof"): 1 and 2 are Stacks 08FA and 08FB; 3 is Lipman's Proposition 3.9.2
(`exists_nonneg_forall_isLE_push_representedSpaceMap`) on an affine étale presentation `s : W ⟶ X`,
transported by Stacks 08IR along the flat `s` and detected on cohomology sheaves along `s`; 4 is
`push_dqcSupported`. -/
@[paper LP26 "lem:qcqs_open_pushforward" "D(𝒪) form"]
theorem push_of_isOpenImmersion
    {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hX : IsQuasiCompactSpace B S hS X.1) :
    (∀ E : D B S hS U, Dqc U E → Dqc X ((push j).obj E)) ∧
      (∀ {I : Type u} (E : I → D B S hS U), (∀ i, Dqc U (E i)) →
        PreservesColimit (Discrete.functor E) (push j)) ∧
      (∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS U, Dqc U E → E.IsLE 0 → ((push j).obj E).IsLE r) ∧
      (∀ V : Set (points B S hS U.1), IsOpen V → ∀ E : D B S hS U, DqcSupported U Vᶜ E →
        DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E)) := by
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  refine ⟨fun E hE => AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc
    hjqs E hE, fun E hE => (AlgebraicGeometry.Space.preservesColimit_derivedModulePushforward B S
      hS) j hjqc hjqs E hE, ?_,
    fun V hV E hE => push_dqcSupported j hj hjqc V hV hE⟩
  -- an étale surjective presentation `s : W ⟶ X` by an affine scheme (Stacks 03H6)
  obtain ⟨W₀, s₀, hW₀, hs₀surj, hs₀⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  let W := yonedaSpace B S hS W₀
  let s : W ⟶ X := ObjectProperty.homMk s₀
  have hs : IsEtale B S hS s.hom := hs₀
  have hssurj : IsSurjective B S hS s.hom :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 W₀ s₀).1 hs₀surj
  -- the fibered square `s' : U ×_X W ⟶ U`, `j' : U ×_X W ⟶ W`; `j` being representable by schemes,
  -- `U ×_X W` is a scheme and `j'` a quasi-compact open immersion of schemes
  obtain ⟨W', g, s', sq, hg, hgqc⟩ := exists_isPullback_representedSpaceMap j hj hjqc W₀ s
  let j' := representedSpaceMap B S hS g
  have hsq := AlgebraicSpaces.isPullback_hom B S hS sq
  have hs' : IsEtale B S hS s'.hom :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS hsq (yonedaSpace B S hS W').2 U.2 W.2 X.2 hs
  -- Lipman, Proposition 3.9.2: `Rj'_* D^{≤ 0}_qc(U ×_X W) ⊆ D^{≤ r}(W)`
  obtain ⟨r, hr, hb⟩ := exists_nonneg_forall_isLE_push_representedSpaceMap g
    (isQuasiCompact_of_isPullback B S hS hsq hjqc)
    ((isQuasiSeparated_yoneda_map_iff B S hS g).2 inferInstance)
  refine ⟨r, hr, fun E hE h0 => ?_⟩
  -- `s'` being flat, `L(s')^* E ∈ D^{≤ 0}_qc(U ×_X W)`
  have hE' : Dqc _ ((pull s').obj E) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ E hE
  have h0' : ((pull s').obj E).IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i hi =>
    isZero_homology_pull_of_isEtale s' hs' E i ((DerivedCategory.isLE_iff _ _).1 h0 i hi)
  -- Stacks 08IR, the square being Tor independent as `s` is flat:
  -- `Ls^* Rj_* E ≅ Rj'_* L(s')^* E ∈ D^{≤ r}(W)`
  have := Spaces.BaseChange.isIso_baseChange_map_of_torIndependent sq hjqc hjqs
    (Space.TorIndependent.symm B S hS
      (Space.torIndependent_of_isFlat_left s j (isFlat_of_isEtale B S hS hs))) E hE
  let e : (pull s).obj ((push j).obj E) ≅ (push j').obj ((pull s').obj E) :=
    asIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj j) (pullPushAdj j')
      (BaseChange.moduleCompIso j' s)
      (BaseChange.moduleCompIso s' j ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w)) E)
  have h1 : ((pull s).obj ((push j).obj E)).IsLE r :=
    have := hb _ hE' h0'
    DerivedCategory.TStructure.t.isLE_of_iso e.symm r
  exact isLE_of_isLE_pull_of_isEtale_of_isSurjective s hs hssurj _ r h1

/-- **Lemma 5.7** (`lem:qcqs_open_pushforward`), last clause, variant on `D(𝒪)`: for `j : U ⟶ X`
a quasi-compact open immersion with `X` quasi-compact and `V ⊆ |U|` open, the restriction
`Rj_* : D_{qc,|U| ∖ V}(U) ⥤ D_{qc,|X| ∖ j(V)}(X)` is defined (lands in the target), preserves the
coproducts of families of objects of `D_{qc,|U| ∖ V}(U)`, and there is `r ≥ 0` with
`Rj_* D^{≤ 0}_{qc,|U| ∖ V}(U) ⊆ D^{≤ r}_{qc,|X| ∖ j(V)}(X)`. -/
@[paper LP26 "lem:qcqs_open_pushforward" "D(𝒪) form, restricted functor"]
theorem push_of_isOpenImmersion_supported
    {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hX : IsQuasiCompactSpace B S hS X.1)
    (V : Set (points B S hS U.1)) (hV : IsOpen V) :
    (∀ E : D B S hS U, DqcSupported U Vᶜ E →
        DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E)) ∧
      (∀ {I : Type u} (E : I → D B S hS U), (∀ i, DqcSupported U Vᶜ (E i)) →
        PreservesColimit (Discrete.functor E) (push j)) ∧
      (∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS U, DqcSupported U Vᶜ E → E.IsLE 0 →
        DqcSupported X (pointsMap B S hS U.1 j.hom '' V)ᶜ ((push j).obj E) ∧
          ((push j).obj E).IsLE r) := by
  obtain ⟨-, hcop, ⟨r, hr, hb⟩, hsupp⟩ :=
    push_of_isOpenImmersion j
      hj hjqc hX
  exact ⟨hsupp V hV, fun E hE => hcop E fun i => (hE i).1,
    ⟨r, hr, fun E hE h0 => ⟨hsupp V hV E hE, hb E hE.1 h0⟩⟩⟩

end RelativeFM.Spaces.LP26
