/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Reflexivity.Basic
public import FourierMukai.Duality.RhoProper
public import StacksFrontier.AlgebraicGeometry.Spaces.NagataCompactification.OffDiagonalClosure
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparationCancellation

/-!
# GL26 Lemma 2.21, case (3): `ρ(f,g)` is invertible when `g ∘ f` is proper

Guisado Villalgordo–Lank (GL26), **Lemma 2.21** (`lem:neeman186`; [Nee23, Theorem 1.8.6]),
**case (3)**: for composable `f : Z ⟶ Y`, `g : Y ⟶ X` with `g ∘ f` proper, `ρ(f,g)` is an
isomorphism on all of `D_qc(X)`.

## Main results

* `isZero_upperTimes_of_range_subset`: `h^×` kills what vanishes on an open containing the image of
  `h`.
* `isZero_pull_pull_upperTimes_of_range_subset`: The same for `Lk^*Lw^*p^×`, when `w ∘ k` is an open
  immersion with closed image.
* `isIso_pull_upperTimesBaseChange_app_of_isZero`: The reduction of Stacks 0A9N, after a
  restriction.
* `isIso_rho_app_of_isProper_comp`: Lemma 2.21, case (3) (`lem:neeman186`; [Nee23, Theorem 1.8.6]).

## Implementation notes

### Proof

* `isZero_upperTimes_of_range_subset`: for `h : Z ⟶ X` with closed image contained in the image of
  an open immersion `j : Y ⟶ X`, `h^×C = 0` whenever `Lj^*C = 0`: the counit `Rh_*h^×C ⟶ C` goes
  from an object supported on `h(|Z|)` (0AFJ) to one supported off `j(|Y|)` (08GF), so it vanishes
  (`hom_eq_zero_of_supported`),
  and then so does `𝟙_{h^×C}` (a triangle identity).
* `ρ` (`Rho.lean`) is invertible as soon as `Lk^*` of the base change map `γ` of the square
  `(u', p', p₃, j₂)` is, `k = i ∘ j₁ : Z ⟶ U'`.  By the reduction of Stacks 0A9N applied after
  `Lk^*` (`isIso_pull_upperTimesBaseChange_app_of_isZero`), it suffices that
  `Lk^*Lu'^*p₃^×C = 0` whenever `Lj₂^*C = 0`.  Now `u' ∘ k = j₃ ∘ j₁ =: m` is an open immersion
  which is proper (`g ∘ f = (p₂ ∘ p₃) ∘ m` is proper; Stacks 04NX), so
  `Lm^* ≅ m^×` (`upperTimesIsoPullQc`) and `Lm^*p₃^×C ≅ (p₃ ∘ m)^×C`, with
  `p₃ ∘ m = j₂ ∘ f` proper and its image inside `j₂(|Y|)`: the previous point applies.

  As for the other cases, the statement is for any datum `RhoData`; such a datum exists for
composable separated morphisms of finite type between quasi-compact quasi-separated spaces (Nagata,
Stacks 0F4D: `nonempty_rhoData`, `Duality/Nagata.lean`).

## References

* [Nee23] Theorem 1.8.6.
* [GL26] Lemma 2.21.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04NX, 08GF, 08GG, 0A9N, 0AFJ, 0F4D.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

open FourierMukai.IntegralTransform FourierMukai.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`h^×` kills what vanishes on an open containing the image of `h`**: for `h : Z ⟶ X` with
closed image contained in the image of an open immersion `j : Y ⟶ X`, and `C ∈ D_qc(X)` with
`Lj^*C = 0`, `h^×C = 0`. -/
theorem isZero_upperTimes_of_range_subset {Z Y X : AlgebraicSpaces B S hS} (h : Z ⟶ X)
    (hh : IsQcqsHom h) (hcl : IsClosed (Set.range (pointsMap B S hS Z.1 h.hom)))
    (j : Y ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hsub : Set.range (pointsMap B S hS Z.1 h.hom) ⊆ Set.range (pointsMap B S hS Y.1 j.hom))
    (C : (AlgebraicSpace.Dqc X).FullSubcategory) (hC : IsZero ((pull j).obj C.obj)) :
    IsZero ((upperTimes h hh).obj C) := by
  have hét := isEtale_of_isOpenImmersion B S hS hj
  have hCs : CohomologySupportedOn B S hS X.1 X.2
      (Set.range (pointsMap B S hS Y.1 j.hom))ᶜ C.obj :=
    AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS j
      hét C.obj
      (hC.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS j hét).app C.obj).symm)
  let adj := upperTimesAdj h hh
  have hA : CohomologySupportedOn B S hS X.1 X.2 (Set.range (pointsMap B S hS Z.1 h.hom))
      ((pushQc h hh.qc hh.qs).obj ((upperTimes h hh).obj C)).obj :=
    push_supported _ h hcl (fun i ↦ by
      rw [Set.preimage_range]
      exact Set.subset_univ _)
  have h1 : (adj.counit.app C).hom = 0 :=
    hom_eq_zero_of_supported _ _ hcl
      (isOpenMap_pointsMap_of_isOpenImmersion B S hS j.hom hj).isOpen_range hsub hA hCs _
  have hε : adj.counit.app C = 0 := ObjectProperty.hom_ext _ <|
    h1.trans (ObjectProperty.zero_hom _ _ _).symm
  have : (upperTimes h hh).IsRightAdjoint := adj.isRightAdjoint
  rw [IsZero.iff_id_eq_zero]
  have htri := adj.right_triangle_components C
  rw [hε, Functor.map_zero, comp_zero] at htri
  exact htri.symm

/-- **`Lk^*Lw^*p^×` kills what vanishes on an open containing the image**: let `p : X' ⟶ X` and
`k : Z ⟶ W`, `w : W ⟶ X'` be such that `m = w ∘ k` is an open immersion with closed image and
`p ∘ m` has a closed image contained in that of an open immersion `j : Y ⟶ X`.  If `C ∈ D_qc(X)`
and `Lj^*C = 0`, then `Lk^*Lw^*p^×C ≅ Lm^*p^×C ≅ m^×p^×C ≅ (p ∘ m)^×C` vanishes. -/
theorem isZero_pull_pull_upperTimes_of_range_subset {Z W X' X Y : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (w : W ⟶ X') (p : X' ⟶ X) (hp : IsQcqsHom p) (hm : IsQcqsHom (k ≫ w))
    (hmp : IsQcqsHom ((k ≫ w) ≫ p)) (hmo : IsOpenImmersion B S hS (k ≫ w).hom)
    (hmcl : IsClosed (Set.range (pointsMap B S hS Z.1 (k ≫ w).hom)))
    (hcl : IsClosed (Set.range (pointsMap B S hS Z.1 ((k ≫ w) ≫ p).hom))) (j : Y ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom)
    (hsub : Set.range (pointsMap B S hS Z.1 ((k ≫ w) ≫ p).hom) ⊆
      Set.range (pointsMap B S hS Y.1 j.hom))
    (C : (AlgebraicSpace.Dqc X).FullSubcategory) (hC : IsZero ((pull j).obj C.obj)) :
    IsZero ((pullQc k).obj ((pullQc w).obj ((upperTimes p hp).obj C))) := by
  have h0 := isZero_upperTimes_of_range_subset ((k ≫ w) ≫ p) hmp hcl j hj hsub C hC
  let eM : upperTimes (k ≫ w) hm ≅ pullQc (k ≫ w) := upperTimesIsoPullQc (k ≫ w) hm hmo hmcl
  let eF : pullQc w ⋙ pullQc k ≅ pullQc (k ≫ w) := quasicoherentDerivedModulePullbackCompIso k w
  let e : (pullQc k).obj ((pullQc w).obj ((upperTimes p hp).obj C)) ≅
      (upperTimes ((k ≫ w) ≫ p) hmp).obj C :=
    eF.app _ ≪≫ (eM.app _).symm ≪≫ ((upperTimesCompIso (k ≫ w) p hm hp hmp).app C).symm
  exact h0.of_iso e

section Reduction

variable {W X Y Z V : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **The reduction of Stacks 0A9N, after a restriction**: in a cartesian square `W = X ×_Z Y`
with `v` a quasi-compact open immersion, and `k : V ⟶ W` a quasi-compact open immersion,
`Lk^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is invertible as soon as `Lk^*Lu^*g^×C = 0`
for every `C` vanishing on `Y` that is bounded below when `E` is
(`isIso_upperTimesBaseChange_app_of_isZero` is the case `k = 𝟙`). -/
theorem isIso_pull_upperTimesBaseChange_app_of_isZero (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hvf : IsFlat B S hS v.hom)
    (k : V ⟶ W) (hk : IsOpenImmersion B S hS k.hom) (hkqc : IsQuasiCompact B S hS k.hom)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (hker : ∀ C : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2,
      IsZero ((pull v).obj C.obj) →
        (DerivedCategoryB.IsBoundedBelow E.obj → DerivedCategoryB.IsBoundedBelow C.obj) →
          IsZero ((quasicoherentDerivedModulePullback k).obj
            ((quasicoherentDerivedModulePullback u).obj ((upperTimesQ g hg).obj C)))) :
    IsIso ((pullQc k).map ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E)) := by
  have hu : IsOpenImmersion B S hS u.hom := isOpenImmersion_of_isPullback _ _ _ sq.flip hv
  have huqc : IsQuasiCompact B S hS u.hom := isQuasiCompact_hom_of_isPullback sq.flip hvqc
  -- `Lk^*Lu^*g^×` inverts the unit `E ⟶ Rv_*Lv^*E`
  refine isIso_map_upperTimesBaseChange_app_of_isIso_map_unit (pullQc k) sq hg hv hvqc hYqc
    hYqs hvf E ?_
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) u).IsTriangulated :=
    (openAdj u hu huqc).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) k).IsTriangulated :=
    (openAdj k hk hkqc).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedRightAdjoint B.contains_terminal g hg.srcQc hg.srcQs
    hg.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction B.contains_terminal g hg.srcQc hg.srcQs
      hg.tgtQs).isTriangulated_rightAdjoint
  obtain ⟨C, a, b, hT, hCv, hCb⟩ := exists_distinguished_unit hv hvqc hg.tgtQs hYqc hYqs E
  have hT1 := (quasicoherentDerivedRightAdjoint B.contains_terminal g hg.srcQc hg.srcQs
    hg.tgtQs).map_distinguished
    _ hT
  have hT2 := (quasicoherentDerivedModulePullback u).map_distinguished _ hT1
  have hT3 := (quasicoherentDerivedModulePullback k).map_distinguished _ hT2
  exact (Triangle.isZero₁_iff_isIso₂ _ hT3).1 (hker C hCv hCb)

end Reduction

section Rho

variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)
  (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hYN :
    IsNoetherian B S hS B.contains_terminal Y.1)

/-- For `g ∘ f` proper, the open immersion `m = j₃ ∘ j₁ : Z ⟶ X₃` and its composition with
`p₃ : X₃ ⟶ X₂` are proper: both are followed by a separated morphism to `X` with composition `g ∘ f`
(Stacks 04NX). -/
private theorem isProper_comp_j_and_comp_j_comp_p (hgf : IsProper B S hS (f ≫ g).hom) :
    IsProper B S hS (D.c₁.j ≫ D.c₃.j).hom ∧
      IsProper B S hS ((D.c₁.j ≫ D.c₃.j) ≫ D.c₃.p).hom := by
  have hmfac : (D.c₁.j ≫ D.c₃.j) ≫ (D.c₃.p ≫ D.c₂.p) = f ≫ g := D.comp.fac
  constructor
  · exact AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated B S hS Z.2 D.c₃.space.2 X.2
      (D.c₁.j ≫ D.c₃.j).hom (D.c₃.p ≫ D.c₂.p).hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, hmfac]; exact hgf) D.comp.isProper_p.1
  · exact AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated B S hS Z.2 D.c₂.space.2 X.2
      ((D.c₁.j ≫ D.c₃.j) ≫ D.c₃.p).hom D.c₂.p.hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hmfac]; exact hgf)
      D.c₂.isProper_p.1

include hXN hYN in
/-- For `g ∘ f` proper and `k = i ∘ j₁ : Z ⟶ U'`, `Lk^*Lu'^*p₃^×C = 0` whenever `Lj₂^*C = 0`: the
image of `p₃ ∘ j₃ ∘ j₁ = j₂ ∘ f` is closed and contained in that of `j₂`. -/
private theorem isZero_pull_pull_upperTimes_of_isProper_comp
    (hgf : IsProper B S hS (f ≫ g).hom) (hp₃ : IsQcqsHom D.c₃.p)
    (C : (AlgebraicSpace.Dqc D.c₂.space).FullSubcategory)
    (hC : IsZero ((pull D.c₂.j).obj C.obj)) :
    IsZero ((pullQc (D.c₁.j ≫ D.i)).obj ((pullQc (pullback.fst D.c₃.p D.c₂.j)).obj
      ((upperTimes D.c₃.p hp₃).obj C))) := by
  have hZN := BaseChange.isNoetherianSpace_of_isProperHom (f ≫ g) hXN hgf
  have hF := D.facts hXN hYN
  have hkm : (D.c₁.j ≫ D.i) ≫ pullback.fst D.c₃.p D.c₂.j = D.c₁.j ≫ D.c₃.j := by
    simp only [Category.assoc, pullback.lift_fst]
  have hhfac : ((D.c₁.j ≫ D.i) ≫ pullback.fst D.c₃.p D.c₂.j) ≫ D.c₃.p = f ≫ D.c₂.j := by
    rw [hkm, Category.assoc, D.c₃.fac, ← Category.assoc, D.c₁.fac]
  have hmo : IsOpenImmersion B S hS (D.c₁.j ≫ D.c₃.j).hom := D.comp.isOpenImmersion_j
  obtain ⟨hmp, hhp⟩ := isProper_comp_j_and_comp_j_comp_p D hgf
  rw [← hkm] at hmo hmp hhp
  refine isZero_pull_pull_upperTimes_of_range_subset _ _ _ hp₃
    (isQcqsHom_of_qcqs _ hZN.1 hZN.2.1 hF.2.2.1.2.1)
    (isQcqsHom_of_qcqs _ hZN.1 hZN.2.1 hF.2.1.2.1) hmo
    (isClosed_range_pointsMap_of_isProper B S hS D.c₃.space.2 hmp)
    (isClosed_range_pointsMap_of_isProper B S hS D.c₂.space.2 hhp) D.c₂.j
    D.c₂.isOpenImmersion_j ?_ C hC
  rw [hhfac, ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp]
  exact Set.range_comp_subset_range _ _

include hXN hYN in
/-- **Lemma 2.21, case (3)** (`lem:neeman186`; [Nee23, Theorem 1.8.6]): for `g ∘ f` proper,
`ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` is an isomorphism on all of `D_qc(X)`.

Source statement: Let $f\colon Z \to Y$ and $g\colon Y \to X$ be a pair of composable $1$-morphisms
in $(\operatorname{Sp}/S)_{Noeth,sep,fp}$. Then the morphism $\rho(f,g)\colon (g \circ f)^! \to f^!
\circ g^!$ is an isomorphism if one of the following holds: […] (3) $g\circ f$ is proper -/
@[paper GL26 "lem:neeman186" "(3)"]
theorem isIso_rho_app_of_isProper_comp (hgf : IsProper B S hS (f ≫ g).hom)
    (E : (AlgebraicSpace.Dqc X).FullSubcategory) : IsIso ((rho D hXN hYN).app E) := by
  have hF := D.facts hXN hYN
  have hp₂ := D.c₂.isQcqsHom_p hXN.1 hXN.2.1
  have hp₃ : IsQcqsHom D.c₃.p := isQcqsHom_of_qcqs _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  have hj₂qc : IsQuasiCompact B S hS D.c₂.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal D.c₂.space.2 hF.2.1.2.1 hYN.1
      D.c₂.j.hom
  have hZN := BaseChange.isNoetherianSpace_of_isProperHom (f ≫ g) hXN hgf
  have hsq := IsPullback.of_hasPullback D.c₃.p D.c₂.j
  -- `k = i ∘ j₁ : Z ⟶ U'`
  have hk : IsOpenImmersion B S hS (D.c₁.j ≫ D.i).hom :=
    isOpenImmersion_comp B S hS _ _ D.c₁.isOpenImmersion_j hF.2.2.2.2.2.2.1
  have hkqc : IsQuasiCompact B S hS (D.c₁.j ≫ D.i).hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal D.U'.2 hF.2.2.2.1.2.1 hZN.1 _
  have hγ : IsIso ((pullQc (D.c₁.j ≫ D.i)).map
      ((upperTimesBaseChange hsq hp₃ hYN.1 hYN.2.1 hj₂f).app ((upperTimes D.c₂.p hp₂).obj E))) :=
    isIso_pull_upperTimesBaseChange_app_of_isZero hsq hp₃ D.c₂.isOpenImmersion_j hj₂qc
      hYN.1 hYN.2.1 hj₂f _ hk hkqc _ fun C hC _ ↦
        isZero_pull_pull_upperTimes_of_isProper_comp D hXN hYN hgf hp₃ C hC
  have hγ' := (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso D.c₁.j D.i) _).2 hγ
  simp only [rho, rhoOfIso]
  refine IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' ?_ (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)))
  exact hγ'

end Rho

end FourierMukai.Duality

#print axioms FourierMukai.Duality.isZero_upperTimes_of_range_subset
#print axioms FourierMukai.Duality.isIso_pull_upperTimesBaseChange_app_of_isZero
#print axioms FourierMukai.Duality.isIso_rho_app_of_isProper_comp
