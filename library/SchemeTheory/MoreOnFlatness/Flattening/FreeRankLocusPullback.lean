/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankLocusPullback.lean and
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/GenericFibrePointFreeness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericFreeNeighbourhood
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.MoreOnFlatness.Flattening.FreeRankLocus
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFromBasis

/-!
# Modules that are free of a given rank near a point, under pullback

## Main results

* `AlgebraicGeometry.freeAtPointOfRank_of_over_iso_free`,
  `AlgebraicGeometry.freeAtPointOfRank_of_restrict_iso_free`: a module that is free of rank `n` on
  an open is free of rank `n` near its points.
* `AlgebraicGeometry.freeAtPointOfRank_pullback`: if `M` is free of rank `r` near `h y`, then its
  pullback is so near `y`.
* `AlgebraicGeometry.freeAtPointOfRank_of_isOpenImmersion`: the converse for an open immersion.

## References

* [Stacks Project, Tag 05MP](https://stacks.math.columbia.edu/tag/05MP)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A module that is isomorphic to a module that is free of rank `r` near `x` is free of rank `r`
near `x`. -/
theorem freeAtPointOfRank_of_moduleIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) {x : X}
    {r : ℕ} (hM : FreeAtPointOfRank M x r) : FreeAtPointOfRank N x r := by
  obtain ⟨U, hU, hdata⟩ := hM
  exact ⟨U, hU, invertibleRank_of_moduleIso ((Scheme.Modules.pullback U.ι).mapIso e) r hdata⟩

/-- A module whose restriction to an open `W` is free of rank `n` is free of rank `n` near the
points of `W`. -/
theorem freeAtPointOfRank_of_restrict_iso_free {X : Scheme.{u}} (M : X.Modules) {x : X}
    {W : X.Opens} (hx : x ∈ W) (n : ℕ)
    (e : M.restrict W.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) :
    FreeAtPointOfRank M x n := by
  have h2 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (M.restrict W.ι) n :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} e.symm
      (SheafOfModules.isFiniteLocallyFreeOfRank_free.{u, u, u} n)
  have h3 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback W.ι).obj M) n :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
      ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M) h2
  exact ⟨W, hx, { exists_isFiniteLocallyFreeOfRankData :=
    h3.exists_isFiniteLocallyFreeOfRankData }⟩

/-- A module that is free of rank `n` over an open `U` is free of rank `n` near the points of `U`.
-/
theorem freeAtPointOfRank_of_over_iso_free {X : Scheme.{u}} (F : X.Modules)
    {x : X} {U : X.Opens} (hU : x ∈ U) (n : ℕ)
    (e : F.over U ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) :
    FreeAtPointOfRank F x n :=
  freeAtPointOfRank_of_restrict_iso_free F hU n
    ((DCAG.AlgebraicGeometry.IrreducibleDevissage.restrictFunctorIsoOfOverIso
        U (ULift.{u} (Fin n)) F e).symm ≪≫
      _root_.AlgebraicGeometry.Scheme.Modules.restrictFunctorObjFreeIso U.ι _)

/-- If `M` is free of rank `r` near `h y`, then its pullback along `h` is free of rank `r` near `y`.
-/
theorem freeAtPointOfRank_pullback {Y Z : Scheme.{u}} (h : Y ⟶ Z) (M : Z.Modules) (y : Y)
    (r : ℕ) (hM : FreeAtPointOfRank M (h.base y) r) :
    FreeAtPointOfRank ((Scheme.Modules.pullback h).obj M) y r := by
  obtain ⟨U, hU, hdata⟩ := hM
  refine ⟨h ⁻¹ᵁ U, hU, ?_⟩
  have h1 : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback ((h ⁻¹ᵁ U).ι ≫ h)).obj M) r :=
    invertibleRank_pullback_comp M r (morphismRestrict_ι h U) hdata
  exact invertibleRank_of_moduleIso
    ((Scheme.Modules.pullbackComp (h ⁻¹ᵁ U).ι h).app M).symm r h1

/-- Let `j : Y ⟶ Z` be an open immersion.  If the pullback of `M` along `j` is free of rank `r` near
`y`, then `M` is free of rank `r` near `j y`. -/
theorem freeAtPointOfRank_of_isOpenImmersion {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
    (M : Z.Modules) (y : Y) (r : ℕ)
    (hM : FreeAtPointOfRank ((Scheme.Modules.pullback j).obj M) y r) :
    FreeAtPointOfRank M (j.base y) r := by
  obtain ⟨U, hyU, hU⟩ := hM
  refine ⟨j ''ᵁ U, (Scheme.Hom.apply_mem_image_iff j).mpr hyU, ?_⟩
  refine invertibleRank_pullback_comp M r (a := (j.isoImage U).inv) (b := U.ι ≫ j)
    (d := (j ''ᵁ U).ι) ?_
    (invertibleRank_of_moduleIso ((Scheme.Modules.pullbackComp U.ι j).app M) r hU)
  rw [← Scheme.Hom.isoImage_hom_ι]
  simp

end AlgebraicGeometry
