/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.PullbackFiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import Preliminaries.DerivedCategories.Triangulated.Generators
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.Reflecting
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.QuasicoherentBound

/-!
# Étale pullback of boundedness of `𝐑ℋom(E, Ri_*𝒪)` at the points

Let `X` be a quasi-compact quasi-separated algebraic space, `E` a pseudo-coherent object of
`D(𝒪_X)` and `s : U ⟶ X` an étale morphism from an affine scheme.  If
$\mathbf{R}\mathcal{H}om(E, \mathbf{R}i_*\mathcal{O}) \in D^b_{qc}(X)$ for every representative
$i : \operatorname{Spec} k \to X$ of every point, then the same holds for `Ls^*E` on `U`.

## Main results

* `DCAG.Perfectness.triangEnvelope_push_of_section`: for a section `h` of a smooth
  separated morphism from an affine space to the spectrum of a field, `Rh_*𝒪` lies in the thick
  envelope of the structure sheaf.
* `DCAG.Perfectness.homPointBounded_pull_of_isEtale`: the statement above.

## References

* [GL26], Lemma 3.6 (`lem:61`).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04NX, 08IR, 09TF.

## Tags

perfect complex, pseudo-coherent, internal Hom, étale morphism
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Perfectness

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `T` be an affine algebraic space, étale over the spectrum of a field `k` by `s'`, and `h` a
section of `s'`.  Then `h` is proper (Stacks 04NX), so `Rh_*𝒪 ∈ D^b_{coh}(T)`, and since `T` is
regular, `Rh_*𝒪` lies in the thick envelope of `𝒪_T` ([GL26, Example 2.1]). -/
theorem triangEnvelope_push_of_section
    {X T : AlgebraicSpaces B S hS} (x : Representative X) (hT : IsAffineSpace B S hS T.1)
    (s' : T ⟶ x.space) (hs' : IsEtale B S hS s'.hom) (h : x.space ⟶ T) (hh : h ≫ s' = 𝟙 _) :
    (ObjectProperty.singleton (structureDerived T)).triangEnvelope
      ((push h).obj (structureDerived x.space)) := by
  have hk := BaseChange.isNoetherianSpace_space x
  have hka : IsAffineSpace B S hS x.space.1 :=
    isAffineSpace_yoneda B S hS _ (isAffine_toScheme_obj_siteObject B S hS x)
  have hreg : IsRegularSpace T :=
    AlgebraicSpace.isRegularSpace_of_isSmoothHom (hk := x.contained) (σ := x.toBase) s'
      (isSmooth_of_isEtale B S hS x.space.2 hs')
  have hTn : IsNoetherianSpace T :=
    ⟨hT.isQuasiCompactSpace, IsAffineSpace.isAbsolutelyQuasiSeparated B S hS B.contains_terminal hT,
      hasEtaleLocalProperty_of_isEtale B S hS T.2 x.space.2 hs' hk.2.2⟩
  have hsep : IsSeparated B S hS s'.hom :=
    isSeparated_of_isAffineHom B S hS s'.hom T.2 x.space.2
      (isAffineHom_of_isAffineSpace B S hS s'.hom hT hka)
  have hprop : IsProperHom h := by
    refine isProper_of_comp_of_isSeparated B S hS x.space.2 T.2 x.space.2 h.hom s'.hom ?_ hsep
    have := isProper_of_isIso B S hS (𝟙 x.space.1)
    rwa [← ObjectProperty.FullSubcategory.id_hom, ← hh] at this
  rw [← IntegralTransform.structureObj_eq_structureDerived,
    triangEnvelope_structureObj_eq_dbCoh hT hreg]
  exact BaseChange.dbCoh_push_of_isProper h hTn hprop
    (perf_le_dbCoh hk.1 _ (isPerfect_unit x.space))

/-- Let `r : T ⟶ U` and `h : W ⟶ T` be morphisms with `r ∘ h = i`, and let `P ∈ D(𝒪_U)` satisfy
`𝐑ℋom(P, Rr_*𝒪_T) ∈ D^b_{qc}(U)`.  If `Rh_*𝒪_W` lies in the thick envelope of `𝒪_T`, then
`𝐑ℋom(P, Ri_*𝒪_W) ∈ D^b_{qc}(U)`, because `D^b_{qc}(U)` is thick. -/
theorem dbqc_sheafHomObj_push_of_triangEnvelope {U T W : AlgebraicSpaces B S hS} (P : D B S hS U)
    (r : T ⟶ U) (h : W ⟶ T) (i : W ⟶ U) (hi : h ≫ r = i)
    (hb : Dbqc U (sheafHomObj P ((push r).obj (structureDerived T))))
    (henv : (ObjectProperty.singleton (structureDerived T)).triangEnvelope
      ((push h).obj (structureDerived W))) :
    Dbqc U (sheafHomObj P ((push i).obj (structureDerived W))) := by
  subst hi
  let _ : ((tensor U).flip.obj P).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS U).commShift_left P
  have : ((tensor U).flip.obj P).IsTriangulated :=
    (smallEtaleDerivedTensorProduct B S hS U).exact_left P
  let _ : ((AlgebraicSpace.sheafHom U).obj (op P)).CommShift ℤ :=
    (tensorSheafHomAdj P).rightAdjointCommShift ℤ
  have := (tensorSheafHomAdj P).commShift_of_leftAdjoint ℤ
  have : ((AlgebraicSpace.sheafHom U).obj (op P)).IsTriangulated :=
    (tensorSheafHomAdj P).isTriangulated_rightAdjoint
  let _ : (push r).CommShift ℤ := instCommShiftPush r
  have := push_isTriangulated r
  have := Dbqc_isTriangulated U
  have : (Dbqc U).IsStableUnderRetracts :=
    DerivedCategoryB.derivedCategoryBBounded_isStableUnderRetracts _
      (isWeakSerre_isQuasicoherentOnSite U)
  let F := push r ⋙ (AlgebraicSpace.sheafHom U).obj (op P)
  have hle : ((ObjectProperty.singleton (structureDerived T)).map F).triangEnvelope ≤ Dbqc U := by
    refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
    rintro _ ⟨_, ⟨⟩, ⟨e⟩⟩
    exact dbqc_of_iso e hb
  exact dbqc_of_iso
    (((AlgebraicSpace.sheafHom U).obj (op P)).mapIso ((BaseChange.canonicalPushComp h r).app
      (structureDerived W)).symm)
    (hle _ (ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map _ F _ henv))

/-- **Étale pullback of `𝐑ℋom(E, Rt_*𝒪)`.**  Let `X` be quasi-compact and quasi-separated,
`s : U ⟶ X` flat with `U` quasi-compact, `t : W ⟶ X` affine with `Rt_*𝒪_W ∈ D^b_{qc}(X)`, and `E` a
pseudo-coherent object of `D(𝒪_X)`.  With `r : W ×_X U ⟶ U` the projection,
`𝐑ℋom(Ls^*E, Rr_*𝒪) ≅ Ls^*𝐑ℋom(E, Rt_*𝒪)`, by flat base change and [GL26, Lemma 2.16]. -/
private theorem nonempty_pull_sheafHomObj_push_iso
    {U X W : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (s : U ⟶ X) (hflat : IsFlatHom s)
    (hU : IsQuasiCompactSpace B S hS U.1) {E : D B S hS X}
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (t : W ⟶ X)
    (ht : Space.IsAffineHom B S hS t.hom) (hG : Dbqc X ((push t).obj (structureDerived W))) :
    Nonempty ((pull s).obj (sheafHomObj E ((push t).obj (structureDerived W))) ≅
      sheafHomObj ((pull s).obj E)
        ((push (pullback.snd t s)).obj (structureDerived (pullback t s)))) := by
  -- flat base change
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _
    (IsPullback.of_hasPullback t s)
    (isQuasiCompact_of_isAffineHom_hom t ht) (isQuasiSeparated_of_isAffineHom_hom t ht)
    (TorIndependent.symm B S hS (torIndependent_of_isFlat_left s t hflat)) (structureDerived W)
    (dbqc_structureDerived W).2
  let e₁ : (pull s).obj ((push t).obj (structureDerived W)) ≅
      (push (pullback.snd t s)).obj (structureDerived (pullback t s)) :=
    @asIso _ _ _ _ _ hbc ≪≫ (push _).mapIso (smallEtaleDerivedPullbackUnitIso B S hS _)
  -- Lemma 2.16
  have hρ := AlgebraicSpace.isIso_sheafHomPullbackMap_of_hasFiniteTorDimension s
    (HasFiniteTorDimension.of_isFlat hflat) hXqc hXqs hU E hpc _ ⟨hG.1.1, hG.2⟩
  exact ⟨@asIso _ _ _ _ _ hρ ≪≫ ((AlgebraicSpace.sheafHom U).obj (op ((pull s).obj E))).mapIso e₁⟩

/-- **Étale pullback of the boundedness of `𝐑ℋom(E, Ri_*𝒪)`.**  Let `X` be a quasi-compact
quasi-separated algebraic space, `s : U ⟶ X` an étale morphism from an affine scheme and `E` a
pseudo-coherent object of `D(𝒪_X)`.  If `𝐑ℋom(E, Ri_*𝒪_{Spec k}) ∈ D^b_{qc}(X)` for every
representative `i : Spec k ⟶ X` of every point, then `𝐑ℋom(Ls^*E, Ri_*𝒪_{Spec k}) ∈ D^b_{qc}(U)`
for every representative `i : Spec k ⟶ U` of every point.

For `T = Spec k ×_X U` with projection `r : T ⟶ U` and the section `h : Spec k ⟶ T` given by `i`,
one has `r ∘ h = i` and `Rh_*𝒪 ∈ ⟨𝒪_T⟩`, while flat base change and [GL26, Lemma 2.16] give
`𝐑ℋom(Ls^*E, Rr_*𝒪_T) ≅ Ls^*𝐑ℋom(E, R(s ∘ i)_*𝒪)`. -/
theorem homPointBounded_pull_of_isEtale
    {U X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (s : U ⟶ X) (hs : IsEtale B S hS s.hom) (hU : IsAffineSpace B S hS U.1) {E : D B S hS X}
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (h : HomPointBounded X E) :
    HomPointBounded U ((pull s).obj E) := by
  intro x
  let t : x.space ⟶ X := x.hom ≫ s
  let y : Representative X := ofHom (hk := x.contained) (σ := x.toBase) t
  have hy : y.hom = t := hom_ofHom t
  have ht : Space.IsAffineHom B S hS t.hom := hy ▸ isAffineHom_representative hXqs y
  have sq := IsPullback.of_hasPullback t s
  have hr : Space.IsAffineHom B S hS (pullback.snd t s).hom :=
    isAffineHom_of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq) ht
  have hT : IsAffineSpace B S hS (pullback t s).1 := hr.isAffineSpace_source hU
  have hs' : IsEtale B S hS (pullback.fst t s).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sq.flip hs
  let i' : x.space ⟶ pullback t s := pullback.lift (𝟙 _) x.hom (by simp [t])
  have henv := triangEnvelope_push_of_section x hT _ hs' i' (pullback.lift_fst _ _ _)
  have hflat : IsFlatHom s := isFlat_of_isEtale B S hS hs
  have hG : Dbqc X ((push t).obj (structureDerived x.space)) :=
    hy ▸ dbqc_push_representative hXqs y (dbqc_structureDerived y.space)
  obtain ⟨e₂⟩ := nonempty_pull_sheafHomObj_push_iso hXqc hXqs s hflat hU.isQuasiCompactSpace hpc
    t ht hG
  have hb : Dbqc U (sheafHomObj ((pull s).obj E)
      ((push (pullback.snd t s)).obj (structureDerived (pullback t s)))) :=
    dbqc_of_iso e₂ (RelativelyPerfect.dbqc_pull_of_isFlat s hflat (hy ▸ h y))
  exact dbqc_sheafHomObj_push_of_triangEnvelope _ _ i' x.hom (pullback.lift_snd _ _ _) hb henv

end DCAG.Perfectness
