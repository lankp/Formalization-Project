/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiberRank/ConstantRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite locally free modules of constant fibre rank

## Main results

* `AlgebraicGeometry.Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank`: a finite locally
  free module of rank `r` has fibre rank `r` at every point.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_restrict_of_fiberRank_eq`: a finite
  locally free module with fibre rank `r` at the points of an open `U` is finite locally free of
  rank `r` over `U`.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_unique`: the rank is unique.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A finite locally free module of rank `r` has fibre rank `r` at every point. -/
theorem fiberRank_eq_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}} (F : X.Modules)
    (r : ℕ) [h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r] (x : X) :
    fiberRank F x = r := by
  obtain ⟨q, hq, hr⟩ := h.exists_isFiniteLocallyFreeOfRankData
  obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff X q.X).mp q.coversTop).exists_mem x
  have : Finite (q.generators i).I := Finite.of_equiv _ (hr i).some.symm
  rw [DCAG.FiniteLocallyFree.ModuleTFAE.fiberRank_eq_card_of_trivialization F q hq i x hxi,
    Nat.card_eq_of_equiv_fin (hr i).some]

/-- A finite locally free module with fibre rank `r` at every point of an open `U` is finite locally
free of rank `r` over `U`. -/
theorem isFiniteLocallyFreeOfRank_restrict_of_fiberRank_eq {X : Scheme.{u}}
    (F : X.Modules) [h : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F] (U : X.Opens) (r : ℕ)
    (hr : ∀ x : X, x ∈ U → fiberRank F x = r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (F.restrict U.ι) r := by
  classical
  obtain ⟨q, hq, hfin⟩ := h.exists_isFiniteLocallyFreeData
  have hpt : ∀ z : U.toScheme, ∃ (W : U.toScheme.Opens) (_ : z ∈ W) (I : Type u),
      Nonempty (I ≃ Fin r) ∧
      Nonempty ((F.restrict U.ι).restrict W.ι ≅ _root_.SheafOfModules.free.{u} I) := by
    intro z
    obtain ⟨i, hzi⟩ := ((Opens.coversTop_iff X q.X).mp q.coversTop).exists_mem (U.ι.base z)
    have : Finite (q.generators i).I := (hfin.isFiniteType i).finite
    have hcard : Nat.card (q.generators i).I = r :=
      (DCAG.FiniteLocallyFree.ModuleTFAE.fiberRank_eq_card_of_trivialization
          F q hq i _ hzi).symm.trans (hr _ z.2)
    obtain ⟨e⟩ := nonempty_restrict_iso_free_of_isLocallyFreeData F q hq i
    have hrange : Set.range ((U.ι ⁻¹ᵁ q.X i).ι ≫ U.ι).base ⊆
        Set.range (Scheme.Opens.ι (q.X i)).base := by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨y.1.1, y.2⟩, rfl⟩
    obtain ⟨e'⟩ := DCAG.Modules.nonempty_restrictIsoFree_of_range_subset
      (Scheme.Opens.ι (q.X i)) ((U.ι ⁻¹ᵁ q.X i).ι ≫ U.ι) F (q.generators i).I hrange e
    exact ⟨U.ι ⁻¹ᵁ q.X i, hzi, (q.generators i).I, ⟨Finite.equivFinOfCardEq hcard⟩,
      ⟨((Scheme.Modules.restrictFunctorComp (U.ι ⁻¹ᵁ q.X i).ι U.ι).app F).symm ≪≫ e'⟩⟩
  exact SheafOfModules.IsFiniteLocallyFreeOfRank.mk.{u, u, u}
    (exists_isFiniteLocallyFreeOfRankData_of_pointwise (F.restrict U.ι) r hpt)

/-- A module on a nonempty scheme that is finite locally free of ranks `r` and `s` has `r = s`. -/
@[sga "6 I 6.10" "special case"]
theorem isFiniteLocallyFreeOfRank_unique {X : Scheme.{u}} (F : X.Modules) {r s : ℕ}
    (hr : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r)
    (hs : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F s) (x : X) : r = s :=
  (fiberRank_eq_of_isFiniteLocallyFreeOfRank F r x).symm.trans
    (fiberRank_eq_of_isFiniteLocallyFreeOfRank F s x)

end AlgebraicGeometry.Scheme.Modules
