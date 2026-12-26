/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Regular
import FourierMukai.Perfectness.Regular
import FourierMukai.Perfectness.RegularStalk
import FourierMukai.Perfectness.ResidualFibre

/-!
# Regularity and perfect complexes

A Noetherian algebraic space `X` is regular if and only if `Perf(X) = Dᵇ_coh(X)`.

## Main results

* `FourierMukai.Perfectness.isRegularSpace_of_dbCoh_le_perf`: `X` is regular if every object
  of `Dᵇ_coh(X)` is perfect.
* `FourierMukai.Perfectness.isRegularSpace_iff_perf_eq_dbCoh`: the criterion
  (`lem:regular_iff_perfect_is_dbcoh`).

## References

* [GL26b, Lemma 5.6]
* [Stacks Project, Tag 0AH9](https://stacks.math.columbia.edu/tag/0AH9)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

namespace FourierMukai.Perfectness

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- A Noetherian algebraic space `X` with `Dᵇ_coh(X) ⊆ Perf(X)` is regular.  It suffices to treat a
closed point `p`.  For an étale presentation `s : U ⟶ X` with `U` affine, the closed subscheme
`U ×_X Spec κ(p)` of `U` is regular and nonempty and its structure sheaf has perfect direct image on
`U`, so `U` is regular at the points of this subscheme, which lie over `p`. -/
theorem isRegularSpace_of_dbCoh_le_perf {hZ : B.Contains (⊤_ Scheme.{u})}
    (hX : IsNoetherianSpace hZ X) (hperf : DbCoh X ≤ Perf X) : IsRegularSpace X := by
  rw [isRegularSpace_iff_forall_isClosedPt hX]
  intro p hp
  obtain ⟨x, hxp, hx⟩ := AlgebraicSpace.exists_representative_isClosedImmersion hX hp
  obtain ⟨T, c, hT, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX.1
  let s : Space.yonedaSpace B S hS T ⟶ X := ObjectProperty.homMk c
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W)
      X.2).1 hX.2.2 T c ((isEtale_iff_presheaf_of_yoneda B S hS c).1 het)
  have : _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := {}
  have sq : IsPullback (pullback.fst s x.hom) (pullback.snd s x.hom) s x.hom :=
    .of_hasPullback _ _
  obtain ⟨haff, hreg⟩ := isAffineSpace_and_isRegularSpace_of_isPullback hX.2.1 T sq het
  obtain ⟨z⟩ := nonempty_pts_of_isPullback sq
    ((surjective_iff_surjective_pointsMap B S hS X.1 X.2 T c).1 hsurj)
  have hr := isRegularLocalRing_stalk_of_perf_push hZ T (isClosedImmersion_of_isPullback sq hx)
    haff hreg (perf_push_structureObj_of_isPullback hX hperf sq hx het) z
  obtain ⟨q, hq⟩ := Quot.exists_rep (pointsMap B S hS _ (pullback.fst s x.hom).hom z)
  refine (isRegularAt_iff_exists_etale_chart B S hS X.1 X.2 p).2
    ⟨T, c, (isEtale_iff_presheaf_of_yoneda B S hS c).1 het, q, ?_, ?_⟩
  · have h : pointsMap B S hS _ s.hom (pointsMap B S hS _ (pullback.fst s x.hom).hom z) =
        pointsMap B S hS _ x.hom.hom (pointsMap B S hS _ (pullback.snd s x.hom).hom z) :=
      (congrFun (pointsMap_comp B S hS _ _ _) z).symm.trans ((congrArg
        (fun f : pullback s x.hom ⟶ X ↦ pointsMap B S hS _ f.hom z) sq.w).trans
          (congrFun (pointsMap_comp B S hS _ _ _) z))
    have hx' : pointsMap B S hS _ x.hom.hom (pointsMap B S hS _ (pullback.snd s x.hom).hom z) ∈
        Set.range (ptsMap x.hom) := ⟨_, rfl⟩
    rw [AlgebraicSpace.range_ptsMap, AlgebraicSpace.ofHom_hom] at hx'
    exact (congrArg _ hq).trans (h.trans (hx'.trans hxp))
  · rw [← hq] at hr
    exact hr

/-- **Lemma 5.6** (`lem:regular_iff_perfect_is_dbcoh`).  A Noetherian algebraic space `X` is regular
if and only if `Perf(X) = Dᵇ_coh(X)`.

Source statement: A Noetherian algebraic space $X$ is regular if, and only if,
$\operatorname{Perf}(X) = D^b_{\operatorname{coh}}(X)$. -/
@[paper GL26b "lem:regular_iff_perfect_is_dbcoh"]
theorem isRegularSpace_iff_perf_eq_dbCoh {hZ : B.Contains (⊤_ Scheme.{u})}
    (hX : IsNoetherianSpace hZ X) : IsRegularSpace X ↔ Perf X = DbCoh X :=
  ⟨fun h ↦ le_antisymm (perf_le_dbCoh hX.1) (dbCoh_le_perf_of_isRegularSpace hX.1 h),
    fun h ↦ isRegularSpace_of_dbCoh_le_perf hX h.ge⟩

end FourierMukai.Perfectness
