/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.BaseChange
public import FourierMukai.Mates.SplitUnit
public import FourierMukai.AlgebraicSpace.Conservative.Flat

/-!
# Two complementary open and closed subspaces split `D_qc`

The derived-category step of **[Lan26c, Proposition 1.4]**, as used in GL26 Lemma 7.20
(`lem:characterize_tor-independence`), (1) ⟹ (3) (`FourierMukai/Mates/EssentiallyDense.lean`).

## Main results

`exists_section_unit_of_clopen_pair`: let `i : U ⟶ W`, `j : V ⟶ W` be monomorphisms of algebraic
spaces, flat, quasi-compact and quasi-separated, whose images in `|W|` are disjoint and cover
`|W|` (two complementary open and closed subspaces).  Then for every `G ∈ D_qc(W)` the unit
`G ⟶ Ri_* Li^* G` has a section; moreover the pair of units `G ⟶ Ri_* Li^* G ⊞ Rj_* Lj^* G` is an
isomorphism (`isIso_unitPair_of_clopen_pair`).

## Implementation notes

### Proof

All in `D(𝒪)` and `D_qc`, with no computation on sheaves:

1. `isIso_counit_app_of_mono`: for a flat quasi-compact quasi-separated monomorphism `i`, the
   counit `Li^* Ri_* E ⟶ E` is invertible on `D_qc(U)`: the square `𝟙 ≫ i = 𝟙 ≫ i` is cartesian,
   flat base change (Stacks 08IR) makes its base change map invertible, and that map is the
   counit up to isomorphisms (`PullPushData.isIso_counit_app_of_isIso_theta_app`).
2. `isZero_pull_push_of_disjoint`: `Li^* Rj_* N = 0` for `N ∈ D_qc(V)`: by flat base change it is
   `Rp_* Lq^* N` for the projections of `U ×_W V`, an algebraic space without points, on which
   every object of `D(𝒪)` is zero (`isZero_of_isEmpty_points`: cohomology sheaves have empty
   support, Stacks 04K5).
3. `isIso_of_isIso_pull_pair`: `(Li^*, Lj^*)` jointly reflect isomorphisms of `D_qc(W)`
   (`isZero_of_isZero_pull_pair`; for one surjective morphism this is GL26 Lemma 2.14,
   `FourierMukai/AlgebraicSpace/Conservative/Flat.lean`).
4. The cone `C` of the unit `G ⟶ Ri_* Li^* G` vanishes on `U`, so `C ≅ Rj_* Lj^* C`; by 2 there is
   no nonzero morphism `Ri_* Li^* G ⟶ C`, and the unit has a section.
5. The pair of units `G ⟶ Ri_*Li^*G ⊞ Rj_*Lj^*G` is invertible on both pieces
   (`isIso_map_unitPair`), hence invertible.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`,
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`,
`AlgebraicGeometry.Space.torIndependent_of_isFlat_left`,
`AlgebraicGeometry.Space.TorIndependent.symm` (flat base change, as in `isIso_theta_app_of_isFlat`),
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`.

### Non-vacuity

The hypotheses hold for the diagonal of a separated étale morphism and its complement
(`SepEtale.exists_complement`, `FourierMukai/Mates/EssentiallyDense.lean`).

## References

* [Lan26c] Proposition 1.4.
* [GL26] Lemmas 2.14 and 7.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04K5, 08IR.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Mates

open FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Empty

/-- On an algebraic space without points, every object of `D(𝒪)` is zero. -/
theorem isZero_of_isEmpty_points (P : AlgebraicSpaces B S hS)
    (hP : IsEmpty (points B S hS P.1)) (E : D B S hS P) : IsZero E :=
  AlgebraicSpace.isZero_of_isZero_homology E fun _ ↦
    ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) P _).1
      (Set.eq_empty_of_isEmpty _)

end Empty

section Pair

variable {W U V : AlgebraicSpaces B S hS} (i : U ⟶ W) (j : V ⟶ W)

/-- Two flat morphisms that are jointly surjective on points detect zero objects of `D_qc(W)`
(GL26 Lemma 2.14, `lem:faithfully_flat_is_conservative`, for a pair). -/
theorem isZero_of_isZero_pull_pair (hi : IsFlatHom i) (hj : IsFlatHom j)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    (E : D B S hS W) (hE : Dqc W E) (h₁ : IsZero ((pull i).obj E))
    (h₂ : IsZero ((pull j).obj E)) : IsZero E := by
  refine AlgebraicSpace.isZero_of_isZero_homology E fun n ↦
    ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) W _).1 ?_
  have e₁ := ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) U _).2
    (((DerivedCategory.homologyFunctor _ n).map_isZero h₁).of_iso
    (AlgebraicSpace.homologyPullIsoOfIsFlat i hi n E).symm)
  have e₂ := ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) V _).2
    (((DerivedCategory.homologyFunctor _ n).map_isZero h₂).of_iso
    (AlgebraicSpace.homologyPullIsoOfIsFlat j hj n E).symm)
  have e₁' := (AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat B S hS i hi _ (hE
    n)).symm.trans e₁
  have e₂' := (AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat B S hS j hj _ (hE
    n)).symm.trans e₂
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (Set.eq_empty_iff_forall_notMem.1 e₁') y hx
  · exact (Set.eq_empty_iff_forall_notMem.1 e₂') y hx

/-- Two flat morphisms that are jointly surjective on points jointly reflect isomorphisms between
objects of `D_qc(W)`. -/
theorem isIso_of_isIso_pull_pair (hi : IsFlatHom i)
    (hj : IsFlatHom j)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    {E F : D B S hS W} (φ : E ⟶ F) (hE : Dqc W E) (hF : Dqc W F)
    (h₁ : IsIso ((pull i).map φ)) (h₂ : IsIso ((pull j).map φ)) : IsIso φ := by
  obtain ⟨G, g, δ, hT⟩ := distinguished_cocone_triangle φ
  have : (Dqc W).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc W
  have hG : Dqc W G := (Dqc W).ext_of_isTriangulatedClosed₃ _ hT hE hF
  have z₁ : IsZero ((pull i).obj G) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pull i).map_distinguished _ hT)).2 h₁
  have z₂ : IsZero ((pull j).obj G) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pull j).map_distinguished _ hT)).2 h₂
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_isZero_pull_pair i j hi hj hcov G hG z₁ z₂)

end Pair

section Split

variable {W U V : AlgebraicSpaces B S hS} (i : U ⟶ W) (j : V ⟶ W)

/-- For a flat, quasi-compact, quasi-separated monomorphism `i`, the counit `Li^* Ri_* E ⟶ E` is
invertible for `E ∈ D_qc(U)` (flat base change along the kernel pair `U = U ×_W U`). -/
theorem isIso_counit_app_of_mono [Mono i] (hfl : IsFlatHom i)
    (hqc : IsQuasiCompact B S hS i.hom) (hqs : IsQuasiSeparated B S hS i.hom)
    (E : D B S hS U) (hE : Dqc U E) : IsIso ((pullPushAdj i).counit.app E) := by
  have sq : IsPullback (𝟙 U) (𝟙 U) i i := IsKernelPair.id_of_mono i
  have h := isIso_theta_app_of_isFlat sq hqc hqs hfl E hE
  exact (tensorPullPushData B S hS).toPullPushData.isIso_counit_app_of_isIso_theta_app i
    sq.toCommSq.flip E h

/-- If the images of `i` and `j` in `|W|` are disjoint, `Li^* Rj_* N = 0` for `N ∈ D_qc(V)`: flat
base change over `U ×_W V`, which has no points. -/
theorem isZero_pull_push_of_disjoint (hfl : IsFlatHom i)
    (hqc : IsQuasiCompact B S hS j.hom) (hqs : IsQuasiSeparated B S hS j.hom)
    (hdisj : ∀ (x : points B S hS U.1) (y : points B S hS V.1),
      pointsMap B S hS U.1 i.hom x ≠ pointsMap B S hS V.1 j.hom y)
    (N : D B S hS V) (hN : Dqc V N) : IsZero ((pull i).obj ((push j).obj N)) := by
  have sq : IsPullback (pullback.snd i j) (pullback.fst i j) j i :=
    (IsPullback.of_hasPullback i j).flip
  obtain ⟨θ', hθ, hθ'⟩ := isIso_theta_app_of_isFlat sq hqc hqs hfl N hN
  have hP : IsEmpty (points B S hS (pullback i j).1) := ⟨fun x ↦
    hdisj (pointsMap B S hS _ (pullback.fst i j).hom x)
      (pointsMap B S hS _ (pullback.snd i j).hom x) (by
        have hw := congrArg (fun m : pullback i j ⟶ W ↦ pointsMap B S hS _ m.hom x)
          (pullback.condition (f := i) (g := j))
        simpa only [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp,
          Function.comp_apply] using hw)⟩
  have z : IsZero ((pull (pullback.snd i j)).obj N) := isZero_of_isEmpty_points _ hP _
  have := delta_push (pullback.fst i j)
  exact ((push (pullback.fst i j)).map_isZero z).of_iso ⟨_, θ', hθ, hθ'⟩

/-- For flat, quasi-compact, quasi-separated monomorphisms `i : U ⟶ W`, `j : V ⟶ W` with
disjoint images covering `|W|`, the pair of units `G ⟶ Ri_* Li^* G ⊞ Rj_* Lj^* G` is invertible,
for every `G ∈ D_qc(W)`. -/
theorem isIso_unitPair_of_clopen_pair [Mono i] [Mono j] (hi : IsFlatHom i)
    (hiqc : IsQuasiCompact B S hS i.hom) (hiqs : IsQuasiSeparated B S hS i.hom)
    (hj : IsFlatHom j) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    (hdisj : ∀ (x : points B S hS U.1) (y : points B S hS V.1),
      pointsMap B S hS U.1 i.hom x ≠ pointsMap B S hS V.1 j.hom y)
    (G : D B S hS W) (hG : Dqc W G) :
    IsIso (unitPair (pullPushAdj i) (pullPushAdj j) G) := by
  have := delta_pull i
  have := delta_pull j
  have hGi : Dqc U ((pull i).obj G) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS i G hG
  have hGj : Dqc V ((pull j).obj G) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS j G hG
  have hci := isIso_counit_app_of_mono i hi hiqc hiqs _ hGi
  have hcj := isIso_counit_app_of_mono j hj hjqc hjqs _ hGj
  have z₁ : IsZero ((pull i).obj ((push j).obj ((pull j).obj G))) :=
    isZero_pull_push_of_disjoint i j hi hjqc hjqs hdisj _ hGj
  have z₂ : IsZero ((pull j).obj ((push i).obj ((pull i).obj G))) :=
    isZero_pull_push_of_disjoint j i hj hiqc hiqs
      (fun y x h ↦ hdisj x y h.symm) _ hGi
  have e₁ := isIso_map_unitPair (pullPushAdj i) (pullPushAdj j) G z₁
  have e₂ := isIso_map_unitPair_right (pullPushAdj i) (pullPushAdj j) G z₂
  have : (Dqc W).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc W
  have hT : Dqc W ((push i).obj ((pull i).obj G) ⊞ (push j).obj ((pull j).obj G)) :=
    (Dqc W).prop_of_iso (biprod.isoProd _ _).symm
      ((Dqc W).prop_prod _ _ (AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S
        hS i hiqc hiqs _ hGi) (AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S
        hS j hjqc hjqs _ hGj))
  exact isIso_of_isIso_pull_pair i j hi hj hcov
    (unitPair (pullPushAdj i) (pullPushAdj j) G) hG hT e₁ e₂

/-- **Two complementary open and closed subspaces split `D_qc`**: for flat, quasi-compact,
quasi-separated monomorphisms `i : U ⟶ W`, `j : V ⟶ W` with disjoint images covering `|W|`, the
unit `G ⟶ Ri_* Li^* G` has a section, for every `G ∈ D_qc(W)`. -/
theorem exists_section_unit_of_clopen_pair [Mono i] [Mono j] (hi : IsFlatHom i)
    (hiqc : IsQuasiCompact B S hS i.hom) (hiqs : IsQuasiSeparated B S hS i.hom)
    (hj : IsFlatHom j) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom)
    (hcov : ∀ x : points B S hS W.1, x ∈ Set.range (pointsMap B S hS U.1 i.hom) ∨
      x ∈ Set.range (pointsMap B S hS V.1 j.hom))
    (hdisj : ∀ (x : points B S hS U.1) (y : points B S hS V.1),
      pointsMap B S hS U.1 i.hom x ≠ pointsMap B S hS V.1 j.hom y)
    (G : D B S hS W) (hG : Dqc W G) :
    ∃ τ : (push i).obj ((pull i).obj G) ⟶ G, τ ≫ (pullPushAdj i).unit.app G = 𝟙 _ := by
  have := delta_pull i
  have := delta_pull j
  have : (Dqc W).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc W
  have hGi : Dqc U ((pull i).obj G) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS i G hG
  have hP : Dqc W ((push i).obj ((pull i).obj G)) :=
    AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS i hiqc hiqs _ hGi
  obtain ⟨C, π, δ, hT⟩ := distinguished_cocone_triangle ((pullPushAdj i).unit.app G)
  have hC : Dqc W C := (Dqc W).ext_of_isTriangulatedClosed₃ _ hT hG hP
  -- the cone `C` of the unit vanishes on `U`, so `C ≅ Rj_*Lj^*C`
  have hci := isIso_counit_app_of_mono i hi hiqc hiqs _ hGi
  have z₁ : IsZero ((pull i).obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pull i).map_distinguished _ hT)).2
      (isIso_map_unit_app (pullPushAdj i) G hci)
  have hCj : Dqc V ((pull j).obj C) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS j C hC
  have hcj := isIso_counit_app_of_mono j hj hjqc hjqs _ hCj
  have hu : IsIso ((pullPushAdj j).unit.app C) := isIso_of_isIso_pull_pair i j hi hj hcov _ hC
    (AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc hjqs _ hCj)
    (z₁.isIso (isZero_pull_push_of_disjoint i j hi hjqc hjqs hdisj _ hCj) _)
    (isIso_map_unit_app (pullPushAdj j) C hcj)
  -- there is no nonzero morphism `Ri_*Li^*G ⟶ Rj_*Lj^*C`, since `Lj^*Ri_* = 0`
  exact exists_section_unit_of_distTriang (pullPushAdj i) (pullPushAdj j) hT hu
    (isZero_pull_push_of_disjoint j i hj hiqc hiqs (fun y x h ↦ hdisj x y h.symm) _ hGi)

end Split

end FourierMukai.Mates
