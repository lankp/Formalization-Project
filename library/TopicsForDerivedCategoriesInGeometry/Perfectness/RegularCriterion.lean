/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
public import TopicsForDerivedCategoriesInGeometry.Perfectness.RegularStalk
public import TopicsForDerivedCategoriesInGeometry.Perfectness.ResidualFibre

/-!
# Regularity and perfect complexes

A Noetherian algebraic space `X` is regular if and only if `Perf(X) = Dᵇ_coh(X)`.

## Main results

* `DCAG.Perfectness.isRegularSpace_of_dbCoh_le_perf`: `X` is regular if every object
  of `Dᵇ_coh(X)` is perfect.
* `DCAG.Perfectness.isRegularSpace_iff_perf_eq_dbCoh`: the criterion
  (`lem:regular_iff_perfect_is_dbcoh`).

## References

* [GL26b, Lemma 5.6]
* [Stacks Project, Tag 0AH9](https://stacks.math.columbia.edu/tag/0AH9)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

namespace DCAG.Perfectness

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- A Noetherian algebraic space `X` with `Dᵇ_coh(X) ⊆ Perf(X)` is regular.  It suffices to treat a
closed point `p`.  For an étale presentation `s : U ⟶ X` with `U` affine, the closed subscheme
`U ×_X Spec κ(p)` of `U` is regular and nonempty and its structure sheaf has perfect direct image on
`U`, so `U` is regular at the points of this subscheme, which lie over `p`. -/
theorem isRegularSpace_of_dbCoh_le_perf
    (hX : IsNoetherianSpace X) (hperf : DbCoh X ≤ Perf X) : IsRegularSpace X := by
  rw [isRegularSpace_iff_forall_isClosedPt hX]
  intro p hp
  obtain ⟨x, hxp, hx⟩ := AlgebraicSpace.exists_representative_isClosedImmersion hX hp
  obtain ⟨T, c, hT, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX.1
  let s : yonedaSpace B S hS T ⟶ X := ObjectProperty.homMk c
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun W : Scheme.{u} ↦ IsLocallyNoetherian W)
      X.2).1 hX.2.2 T c ((isEtale_iff_presheaf_of_yoneda B S hS c).1 het)
  have : _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := {}
  have sq : IsPullback (pullback.fst s x.hom) (pullback.snd s x.hom) s x.hom :=
    .of_hasPullback _ _
  obtain ⟨haff, hreg⟩ := isAffineSpace_and_isRegularSpace_of_isPullback hX.2.1 T sq het
  obtain ⟨z⟩ := nonempty_pts_of_isPullback sq
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 T c).1 hsurj)
  have hr := isRegularLocalRing_stalk_of_perf_push T
    (isClosedImmersion_of_isPullback B S hS sq.flip hx)
    haff hreg (perf_push_structureObj_of_isPullback hX hperf sq hx het) z
  obtain ⟨q, hq⟩ := Quot.exists_rep (pointsMap B S hS _ (pullback.fst s x.hom).hom z)
  refine (isRegularAt_iff_exists_etale_chart B S hS X.1 X.2 p).2
    ⟨T, c, (isEtale_iff_presheaf_of_yoneda B S hS c).1 het, q, ?_, ?_⟩
  · exact (congrArg _ hq).trans ((AlgebraicSpace.ptsMap_ptsMap_fst s x z).trans hxp)
  · rw [← hq] at hr
    exact hr

/-- **Lemma 5.6** (`lem:regular_iff_perfect_is_dbcoh`).  A Noetherian algebraic space `X` is regular
if and only if `Perf(X) = Dᵇ_coh(X)`.

Source statement: A Noetherian algebraic space $X$ is regular if, and only if,
$\operatorname{Perf}(X) = D^b_{\operatorname{coh}}(X)$. -/
@[paper GL26b "lem:regular_iff_perfect_is_dbcoh"]
theorem isRegularSpace_iff_perf_eq_dbCoh
    (hX : IsNoetherianSpace X) : IsRegularSpace X ↔ Perf X = DbCoh X :=
  ⟨fun h ↦ le_antisymm (perf_le_dbCoh hX.1) (dbCoh_le_perf_of_isRegularSpace hX.1 h),
    fun h ↦ isRegularSpace_of_dbCoh_le_perf hX h.ge⟩

end DCAG.Perfectness
