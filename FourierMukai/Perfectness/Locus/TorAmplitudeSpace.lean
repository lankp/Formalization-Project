/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Perfectness.Locus.Space
import FourierMukai.Perfectness.Locus.TorAmplitudeAffine
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeDualizingComplexUniqueness

/-!
# The perfect locus and bounded Tor-amplitude on an algebraic space

Let `Z` be an algebraic space and `C ∈ D_qc(Z)` pseudo-coherent with `Hⁱ(C) = 0` for `i < c`.  For
`n ≤ c` the set `V_n` of the points of `Z` in the image of a flat morphism `e : Spec R ⟶ Z` such
that `Le^*C` has Tor-amplitude in `[n, ∞)` is open, and the union of the sets `V_n` is the perfect
locus of `C`.

## Main definitions

* `torAmplitudeLocus C n`: the set `V_n`.

## Main results

* `isOpen_torAmplitudeLocus`: `V_n` is open for `n ≤ c`.
* `isOpen_and_iUnion_torAmplitudeLocus`: the union of the open sets `V_n`, `n ≤ c`, is the perfect
  locus ([Nee23, Lemma 5.14]).
* `range_pointsMap_subset_perfectLocus_of_isFlat`: a flat morphism `v : Y ⟶ Z` with `Lv^*C` perfect
  maps `|Y|` into the perfect locus.
* `exists_isQuasiCompactSpace_lift_isPerfect_of_isFlat`: for `Y` quasi-compact, such a `v` factors
  through a quasi-compact open subspace of `Z` on which `C` is perfect.

## References

* [Nee23], Lemma 5.14.
* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX),
  [Tag 03H4](https://stacks.math.columbia.edu/tag/03H4),
  [Tag 03IR](https://stacks.math.columbia.edu/tag/03IR).

## Tags

perfect locus, Tor-amplitude, perfect complex, pseudo-coherent, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Perfectness

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian SheafOfModules.hasBinBiprod
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Z : AlgebraicSpaces B S hS}
  (C : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.1 Z.2))

/-- **The locus of Tor-amplitude in `[n, ∞)`** of `C ∈ D(𝒪_Z)` ([Nee23, Lemma 5.14]): the points of
`Z` in the image of a flat morphism `e : Spec R ⟶ Z` such that `Le^*C` has Tor-amplitude in
`[n, ∞)`. -/
def torAmplitudeLocus (n : ℤ) : Set (points B S hS Z.1) :=
  {z | ∃ (T : BigFppfOver B S hS) (e : yoneda.obj T ⟶ Z.1),
    IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsFlat B S hS e ∧
    z ∈ Set.range (pointsMap B S hS _ e) ∧
    HasTorAmplitudeGE B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩
      ((smallEtaleDerivedModulePullback B S hS
        (ObjectProperty.homMk e : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :
          AlgebraicSpaces B S hS) ⟶ Z)).obj C) n}

/-- The loci `V_n` grow as `n` decreases. -/
theorem torAmplitudeLocus_antitone : Antitone (torAmplitudeLocus C) :=
  fun _ _ h _ ⟨T, e, hT, he, hz, ha⟩ ↦ ⟨T, e, hT, he, hz, ha.mono B S hS h⟩

/-- The pullbacks of `C` along the two composites of a commutative square are isomorphic. -/
def pullPullIso {W T U Z : AlgebraicSpaces B S hS} {a : W ⟶ T} {e : T ⟶ Z} {g : W ⟶ U} {s : U ⟶ Z}
    (h : a ≫ e = g ≫ s)
    (C : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.1 Z.2)) :
    (smallEtaleDerivedModulePullback B S hS a).obj
        ((smallEtaleDerivedModulePullback B S hS e).obj C) ≅
      (smallEtaleDerivedModulePullback B S hS g).obj
        ((smallEtaleDerivedModulePullback B S hS s).obj C) :=
  (smallEtaleDerivedModulePullbackCompIso B S hS a e).app C ≪≫
    (smallEtaleDerivedModulePullbackCongr B S hS h).app C ≪≫
    ((smallEtaleDerivedModulePullbackCompIso B S hS g s).app C).symm

/-- **Affine étale charts of a flat morphism at a point**: for `e : h_T ⟶ Z` flat and `t ∈ |h_T|`,
there are affine étale `s : h_U ⟶ Z` and `a : h_W ⟶ h_T` and a flat `g : W ⟶ U` over `e`, with a
point of `h_W` over `t` ([Stacks, Tag 03FX], [Stacks, Tag 03H4]). -/
theorem exists_affine_etale_square_at_point {T : BigFppfOver B S hS} (e : yoneda.obj T ⟶ Z.1)
    (he : IsFlat B S hS e) (t : points B S hS (yoneda.obj T)) :
    ∃ (U W : BigFppfOver B S hS) (s : yoneda.obj U ⟶ Z.1) (a : W ⟶ T) (g : W ⟶ U)
      (w : points B S hS (yoneda.obj W)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
      IsEtale B S hS s ∧ Flat ((BigFppfOver.toScheme B S hS).map a) ∧
      Flat ((BigFppfOver.toScheme B S hS).map g) ∧ yoneda.map a ≫ e = yoneda.map g ≫ s ∧
      pointsMap B S hS _ (yoneda.map a) w = t := by
  obtain ⟨U, s, hUa, hs, u, hu⟩ :=
    exists_affine_etale_chart_at_point B S hS Z.1 Z.2 (pointsMap B S hS _ e t)
  have hP := isAlgebraicSpace_pullback B S hS e s (isAlgebraicSpace_yoneda B S hS T)
    (isAlgebraicSpace_yoneda B S hS U) Z.2
  obtain ⟨p, hp, -⟩ := exists_point_of_isPullback_presheaf B S hS
    (IsPullback.of_hasPullback e s) t u hu.symm
  obtain ⟨W, a, hWa, ha, w, hw⟩ := exists_affine_etale_chart_at_point B S hS _ hP p
  let a' : W ⟶ T := yoneda.preimage (a ≫ pullback.fst e s)
  let g : W ⟶ U := yoneda.preimage (a ≫ pullback.snd e s)
  have ha' : yoneda.map a' = a ≫ pullback.fst e s := yoneda.map_preimage _
  have hg : yoneda.map g = a ≫ pullback.snd e s := yoneda.map_preimage _
  have hsq : yoneda.map a' ≫ e = yoneda.map g ≫ s := by
    rw [ha', hg, Category.assoc, Category.assoc, pullback.condition]
  have := isMultiplicative_presheaf_etale B S hS
  have haet : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map a') := ha' ▸
    MorphismProperty.comp_mem _ _ _ ha
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback e s).flip hs)
  have hid (V : BigFppfOver B S hS) : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (𝟙 (yoneda.obj V)) := MorphismProperty.id_mem _ _
  refine ⟨U, W, s, a', g, w, hUa, hWa, isEtale_of_presheaf_etale B S hS hs, ?_,
    he W U (yoneda.map a') s g haet hs hsq.symm, hsq, by rw [ha', pointsMap_comp_apply, hw, hp]⟩
  exact isFlat_of_isEtale B S hS (isEtale_of_presheaf_etale B S hS haet) W T (𝟙 _) (𝟙 _) a'
    (hid _) (hid _) (by simp)

/-- **Étale neighborhoods in the locus `V_n`** ([Nee23, Lemma 5.14]): let `C ∈ D_qc(Z)` be
pseudo-coherent with `Hⁱ(C) = 0` for `i < n`.  Every point of `V_n` lies in the image of an étale
`e : h_T ⟶ Z`, `T` affine, such that `Le^*C` is perfect of Tor-amplitude in `[n, ∞)`. -/
theorem exists_etale_isPerfect_of_mem_torAmplitudeLocus (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (n : ℤ) (hCn : C.IsGE n)
    {z : points B S hS Z.1} (hz : z ∈ torAmplitudeLocus C n) :
    ∃ (T : BigFppfOver B S hS) (e : yoneda.obj T ⟶ Z.1),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsEtale B S hS e ∧
      z ∈ Set.range (pointsMap B S hS _ e) ∧
      (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS
          (ObjectProperty.homMk e : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :
            AlgebraicSpaces B S hS) ⟶ Z)).obj C) ∧
      HasTorAmplitudeGE B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩
        ((smallEtaleDerivedModulePullback B S hS
          (ObjectProperty.homMk e : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :
            AlgebraicSpaces B S hS) ⟶ Z)).obj C) n := by
  obtain ⟨T, e, hTa, he, ⟨t, rfl⟩, hT⟩ := hz
  obtain ⟨U, W, s, a, g, w, hUa, hWa, hs, ha, hg, hsq, rfl⟩ :=
    exists_affine_etale_square_at_point e he t
  let eS : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ Z :=
    ObjectProperty.homMk e
  let sS : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) ⟶ Z :=
    ObjectProperty.homMk s
  have hcomm : representedSpaceMap B S hS a ≫ eS = representedSpaceMap B S hS g ≫ sS :=
    ObjectProperty.hom_ext _ hsq
  have hW := HasTorAmplitudeGE.of_iso B S hS (hasTorAmplitudeGE_pull_of_flat B S hS _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ eS C hCq)
    (isPseudoCoherent_smallEtaleDerivedModulePullback eS C hCpc) a ha n hT)
    (pullPullIso hcomm C)
  let x := pointsToScheme B S hS W w
  obtain ⟨f, hf, hperf, hamp⟩ := exists_basicOpen_isPerfect_of_hasTorAmplitudeGE B S hS _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ sS C hCq) g hg
    (isPseudoCoherent_smallEtaleDerivedModulePullback sS C hCpc) n
    (isGE_smallEtaleDerivedModulePullback_obj_of_isEtale sS hs C n hCn) hW
    ((isAffineOpen_top _).primeIdealOf ⟨x, trivial⟩).asIdeal
  set D := ((BigFppfOver.toScheme B S hS).obj U).basicOpen f
  have : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (openSubHom U D)) := by
    rw [toScheme_map_openSubHom]; exact inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι _))
  let c := (smallEtaleDerivedModulePullbackCompIso B S hS
      (representedSpaceMap B S hS (openSubHom U D)) sS).app C ≪≫
    (smallEtaleDerivedModulePullbackCongr B S hS (ObjectProperty.hom_ext _ rfl)).app C
  refine ⟨openSub U D, yoneda.map (openSubHom U D) ≫ s, isAffine_openSub_basicOpen B S hS f,
    isEtale_yoneda_map_comp_of_isOpenImmersion B S hS
      ⟨CostructuredArrow.mk s, (isEtale_iff_presheaf_of_yoneda B S hS _).1 hs⟩ (openSubHom U D), ?_,
    RingedSite.IsPerfect.of_iso _ hperf c, hamp.of_iso B S hS c⟩
  have hgx : (BigFppfOver.toScheme B S hS).map g x ∈ D :=
    mem_basicOpen_of_notMem_comap_primeIdealOf _ x f hf
  obtain ⟨y, hy⟩ := mem_range_pointsMap_yoneda_map B S hS (openSubHom U D)
    (pointsMap B S hS _ (yoneda.map g) w) (by
      rw [pointsToScheme_pointsMap_yoneda, toScheme_map_openSubHom]
      exact (Scheme.Opens.range_ι D).symm.subset hgx)
  refine ⟨y, ?_⟩
  rw [pointsMap_comp_apply, hy, ← pointsMap_comp_apply, ← hsq, pointsMap_comp_apply]

/-- **The locus `V_n` is open** ([Nee23, Lemma 5.14]), for `C ∈ D_qc(Z)` pseudo-coherent with
`Hⁱ(C) = 0` for `i < n`. -/
theorem isOpen_torAmplitudeLocus (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (n : ℤ) (hCn : C.IsGE n) :
    IsOpen (torAmplitudeLocus C n) := by
  refine isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  obtain ⟨T, e, hT, he, hzr, -, ha⟩ :=
    exists_etale_isPerfect_of_mem_torAmplitudeLocus C hCq hCpc n hCn hz
  exact ⟨_, fun z' hz' ↦ ⟨T, e, hT, isFlat_of_isEtale B S hS he, hz', ha⟩,
    isOpen_range_pointsMap_of_isEtale B S hS e (isAlgebraicSpace_yoneda B S hS T) Z.2 he, hzr⟩

/-- `C` is perfect at the points of `V_n`. -/
theorem torAmplitudeLocus_subset_perfectLocus (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (n : ℤ) (hCn : C.IsGE n) :
    torAmplitudeLocus C n ⊆ perfectLocus C := fun _ hz ↦
  have ⟨T, e, _, he, hzr, hp, _⟩ :=
    exists_etale_isPerfect_of_mem_torAmplitudeLocus C hCq hCpc n hCn hz
  ⟨T, e, (isEtale_iff_presheaf_of_yoneda B S hS e).1 he, hzr, hp⟩

/-- **A flat morphism along which `C` becomes perfect lands in the loci `V_n`** ([Nee23,
Lemma 5.14]): if `v : Y ⟶ Z` is flat and `Lv^*C` is perfect, every point in the image of `v` lies in
`V_n` for some `n ≤ c`. -/
theorem range_pointsMap_subset_iUnion_torAmplitudeLocus (c : ℤ) {Y : AlgebraicSpaces B S hS}
    (v : Y ⟶ Z) (hvf : IsFlat B S hS v.hom)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    Set.range (pointsMap B S hS Y.1 v.hom) ⊆ ⋃ n ≤ c, torAmplitudeLocus C n := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨T, t, hTa, ht, x, rfl⟩ := exists_affine_etale_chart_at_point B S hS Y.1 Y.2 y
  let tS : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ Y :=
    ObjectProperty.homMk t
  have hp : (smallEtaleRingedSite B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T)).IsPerfect ((smallEtaleDerivedModulePullback B S hS
        (ObjectProperty.homMk (t ≫ v.hom) : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :
          AlgebraicSpaces B S hS) ⟶ Z)).obj C) :=
    RingedSite.IsPerfect.of_iso _ (isPerfect_smallEtaleDerivedModulePullback tS _ hv)
      ((smallEtaleDerivedModulePullbackCompIso B S hS tS v).app C)
  obtain ⟨n, hn⟩ := exists_hasTorAmplitudeGE_of_isPerfect B S hS _ hp
  have := isMultiplicative_presheaf_etale B S hS
  have hf : IsFlat B S hS (t ≫ v.hom) := fun V' V a b g ha hb h ↦
    hvf V' V (a ≫ t) b g (MorphismProperty.comp_mem _ _ _ ha ht) hb (by rw [h, Category.assoc])
  exact Set.mem_iUnion₂.2 ⟨min n c, min_le_right n c, torAmplitudeLocus_antitone C (min_le_left n c)
    ⟨T, t ≫ v.hom, hTa, hf, ⟨x, pointsMap_comp_apply _ _ _ _ _ _⟩, hn⟩⟩

/-- **Lemma 5.14** of [Nee23], for algebraic spaces: let `C ∈ D_qc(Z)` be pseudo-coherent with
`Hⁱ(C) = 0` for `i < c`.  The union of the open sets `V_n`, `n ≤ c`, of the points in the image of
a flat `e : Spec R ⟶ Z` such that `Le^*C` has Tor-amplitude in `[n, ∞)` is the set of the points at
which `C` is perfect.

Source statement: "Let `X` be a quasi-compact, quasi-separated stack and `C ∈ D^b_qc(X)` a
pseudo-coherent object. Then the locus where `C` is perfect is open. More precisely: let `V_n` be
the set of `x ∈ X` such that there exists a flat map `f : Spec(R) ⟶ X` with `x ∈ f(Spec(R))` and
with `f^*C` having Tor-amplitude contained in `[-n, ∞)`. Then for `n ≫ 0` the sets `V_n` are open.
Therefore so is `V = ⋃_{n ≫ 0} V_n`, which is the set of points at which `C` is perfect."

Here `V_n` is `torAmplitudeLocus C (-n)`, it is open for `-n ≤ c`, and `Z` is any algebraic
space. -/
@[paper Nee23 "5.14" "algebraic spaces"]
theorem isOpen_and_iUnion_torAmplitudeLocus (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c) :
    (∀ n ≤ c, IsOpen (torAmplitudeLocus C n)) ∧
      ⋃ n ≤ c, torAmplitudeLocus C n = perfectLocus C := by
  have hge (n : ℤ) (hn : n ≤ c) : C.IsGE n := DerivedCategory.TStructure.t.isGE_of_ge C n c hn
  refine ⟨fun n hn ↦ isOpen_torAmplitudeLocus C hCq hCpc n (hge n hn), Set.Subset.antisymm
    (Set.iUnion₂_subset fun n hn ↦
      torAmplitudeLocus_subset_perfectLocus C hCq hCpc n (hge n hn)) ?_⟩
  rintro z ⟨T, e, he, hz, hC⟩
  let eS : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ Z :=
    ObjectProperty.homMk e
  exact range_pointsMap_subset_iUnion_torAmplitudeLocus C c eS
    (isFlat_of_isEtale B S hS (isEtale_of_presheaf_etale B S hS he)) hC hz

/-- **A flat morphism along which `C` becomes perfect lands in the perfect locus** ([Nee23,
Lemma 5.14]). -/
theorem range_pointsMap_subset_perfectLocus_of_isFlat (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z) (hvf : IsFlat B S hS v.hom)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    Set.range (pointsMap B S hS Y.1 v.hom) ⊆ perfectLocus C :=
  (isOpen_and_iUnion_torAmplitudeLocus C hCq hCpc c hCc).2 ▸
    range_pointsMap_subset_iUnion_torAmplitudeLocus C c v hvf hv

/-- **A quasi-compact open subspace on which `C` is perfect** ([Nee23, Lemma 5.14], in the form used
in [Nee23, Lemma 5.19]): if `v : Y ⟶ Z` is flat, `Y` quasi-compact and `Lv^*C` perfect, then `v`
factors through a quasi-compact open subspace `j : V ⟶ Z` with `Lj^*C` perfect. -/
theorem exists_isQuasiCompactSpace_lift_isPerfect_of_isFlat (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z) (hvf : IsFlat B S hS v.hom)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    ∃ (V : AlgebraicSpaces B S hS) (j : V ⟶ Z) (v' : Y ⟶ V), IsOpenImmersion B S hS j.hom ∧
      IsQuasiCompactSpace B S hS V.1 ∧ v' ≫ j = v ∧
      (smallEtaleRingedSite B S hS V.1 V.2).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS j).obj C) :=
  exists_isQuasiCompactSpace_lift_isPerfect_of_range_subset C v hYqc
    (range_pointsMap_subset_perfectLocus_of_isFlat C hCq hCpc c hCc v hvf hv)

end FourierMukai.Perfectness
