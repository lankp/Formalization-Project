/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/Degree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import Preliminaries.SheavesOfModules.StalkFreeBridge.Comparison
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The degree of a finite locally free morphism

## Main results

* `DCAG.Morphisms.exists_isClopenDecomposition_isFiniteLocallyFreeOfRank`: the target of a finite
  locally free morphism is a disjoint union of opens `S_d` over which the morphism has degree `d`.
* `DCAG.Morphisms.IsFiniteLocallyFreeOfRank.rank_eq_of_point`: the degree over a nonempty scheme is
  unique.

## References

* [Stacks Project, Tag 04MH](https://stacks.math.columbia.edu/tag/04MH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Morphisms

/-- A bijection of sets gives an isomorphism of the free modules on them. -/
private def freeIsoFreeOfEquiv {S : Scheme.{u}} {I J : Type u} (e : I ≃ J) :
    SheafOfModules.free.{u} (R := S.ringCatSheaf) I ≅ SheafOfModules.free.{u} J :=
  Sigma.whiskerEquiv (f := fun _ : I ↦ SheafOfModules.unit S.ringCatSheaf)
    (g := fun _ : J ↦ SheafOfModules.unit S.ringCatSheaf) e fun _ ↦ Iso.refl _

/-- If a module is free of rank `d` on one neighbourhood of a point and of rank `e` on another, then
`d = e`. -/
private theorem eq_of_restrict_iso_free {S : Scheme.{u}} (M : S.Modules) {x : S}
    {U V : S.Opens} (hU : x ∈ U) (hV : x ∈ V) {d e : ℕ}
    (εU : M.restrict U.ι ≅ SheafOfModules.free.{u} (ULift.{u, 0} (Fin d)))
    (εV : M.restrict V.ι ≅ SheafOfModules.free.{u} (ULift.{u, 0} (Fin e))) :
    d = e := by
  obtain ⟨σU, hσU, ⟨qU⟩⟩ :=
    Scheme.Modules.exists_generatingSections_of_restrict_iso_of_rank M U d εU
  obtain ⟨σV, hσV, ⟨qV⟩⟩ :=
    Scheme.Modules.exists_generatingSections_of_restrict_iso_of_rank M V e εV
  have := hσU
  have := hσV
  have hrank := LocallyFreeRank.Trivialization.rank_eq_of_mem S.toTopCat S.sheaf
    (LocallyFreeRank.scheme_stalksNontrivial S) M x hU hV
    (DCAG.StalkFreeBridge.trivializationOfGeneratingSections U M σU)
    (DCAG.StalkFreeBridge.trivializationOfGeneratingSections V M σV)
  have hU' : Cardinal.mk σU.I = (d : Cardinal.{u}) := Cardinal.mk_eq_nat_iff.mpr ⟨qU⟩
  have hV' : Cardinal.mk σV.I = (e : Cardinal.{u}) := Cardinal.mk_eq_nat_iff.mpr ⟨qV⟩
  have : (d : Cardinal.{u}) = (e : Cardinal.{u}) := by
    rw [← hU', ← hV']
    exact hrank
  exact Nat.cast_injective this

/-- A morphism to a nonempty scheme is finite locally free of at most one degree. -/
theorem IsFiniteLocallyFreeOfRank.rank_eq_of_point {X S : Scheme.{u}} (f : X ⟶ S) (x : S)
    {d e : ℕ} (hd : IsFiniteLocallyFreeOfRank f d) (he : IsFiniteLocallyFreeOfRank f e) :
    d = e := by
  obtain ⟨U, hU, ⟨εU⟩⟩ := ((isFiniteLocallyFreeOfRank_iff_pointwise f d).mp hd).2 x
  obtain ⟨V, hV, ⟨εV⟩⟩ := ((isFiniteLocallyFreeOfRank_iff_pointwise f e).mp he).2 x
  exact eq_of_restrict_iso_free _ hU hV εU εV

/-- The largest open over which a module is locally free of rank `d`. -/
@[sga "5 VII 3.2"]
private def freeOfRankLocus {S : Scheme.{u}} (M : S.Modules) (d : ℕ) : S.Opens :=
  ⨆ W : {W : S.Opens //
    Nonempty (M.restrict W.ι ≅ SheafOfModules.free.{u} (ULift.{u, 0} (Fin d)))}, W.1

/-- A point lies in `freeOfRankLocus M d` if and only if `M` is free of rank `d` on a neighbourhood
of it. -/
private theorem mem_freeOfRankLocus_iff {S : Scheme.{u}} (M : S.Modules) (d : ℕ) (x : S) :
    x ∈ freeOfRankLocus M d ↔ ∃ W : S.Opens, x ∈ W ∧
      Nonempty (M.restrict W.ι ≅ SheafOfModules.free.{u} (ULift.{u, 0} (Fin d))) := by
  rw [freeOfRankLocus, Opens.mem_iSup]
  exact ⟨fun ⟨W, hW⟩ ↦ ⟨W.1, hW, W.2⟩, fun ⟨W, hW, hfree⟩ ↦ ⟨⟨W, hfree⟩, hW⟩⟩

/-- The restriction of `M` to `freeOfRankLocus M d` is finite locally free of rank `d`. -/
private theorem isFiniteLocallyFreeOfRank_restrict_freeOfRankLocus {S : Scheme.{u}}
    (M : S.Modules) (d : ℕ) :
    Scheme.Modules.IsFiniteLocallyFreeOfRank (M.restrict (freeOfRankLocus M d).ι) d := by
  intro x
  obtain ⟨W, hW, ⟨ε⟩⟩ := (mem_freeOfRankLocus_iff M d x.1).mp x.2
  refine ⟨(freeOfRankLocus M d).ι ⁻¹ᵁ W, hW, ⟨?_⟩⟩
  exact ((Scheme.Modules.restrictFunctorComp
      ((freeOfRankLocus M d).ι ⁻¹ᵁ W).ι (freeOfRankLocus M d).ι).app M).symm ≪≫
    ((Scheme.Modules.restrictFunctorCongr
      (morphismRestrict_ι (freeOfRankLocus M d).ι W)).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp ((freeOfRankLocus M d).ι ∣_ W) W.ι).app M ≪≫
    (Scheme.Modules.restrictFunctor ((freeOfRankLocus M d).ι ∣_ W)).mapIso ε ≪≫
    (Scheme.Modules.restrictFreeIso ((freeOfRankLocus M d).ι ∣_ W)
      (ULift.{u, 0} (Fin d))).symm

/-- **Stacks 04MH.** Let `f : X ⟶ S` be finite locally free. There are pairwise disjoint opens `S_d`
of `S`, for `d ≥ 0`, that cover `S` and over which `f` is finite locally free of degree `d`. -/
@[stacks 04MH]
theorem exists_isClopenDecomposition_isFiniteLocallyFreeOfRank {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFiniteLocallyFree f] :
    ∃ U : ℕ → S.Opens, DCAG.Chow.IsClopenDecomposition U ∧
      ∀ d, IsFiniteLocallyFreeOfRank (f ∣_ U d) d := by
  obtain ⟨hfAff, hM⟩ := (isFiniteLocallyFree_iff_pointwise f).mp ‹_›
  set M := pushforwardStructureSheaf f with hMdef
  refine ⟨freeOfRankLocus M, ⟨fun d e hde ↦ ?_, ?_⟩, fun d ↦ ?_⟩
  · refine disjoint_iff_inf_le.2 fun x hx ↦ ?_
    obtain ⟨W, hW, ⟨εW⟩⟩ := (mem_freeOfRankLocus_iff M d x).mp hx.1
    obtain ⟨W', hW', ⟨εW'⟩⟩ := (mem_freeOfRankLocus_iff M e x).mp hx.2
    exact absurd (eq_of_restrict_iso_free M hW hW' εW εW') hde
  · refine le_antisymm le_top fun x _ ↦ ?_
    obtain ⟨W, hW, I, hIfin, ⟨ε⟩⟩ := hM x
    have : Finite I := hIfin
    obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin I
    rw [Opens.mem_iSup]
    exact ⟨n, (mem_freeOfRankLocus_iff M n x).mpr
      ⟨W, hW, ⟨ε ≪≫ freeIsoFreeOfEquiv (q.trans Equiv.ulift.symm)⟩⟩⟩
  · have : IsAffineHom (f ∣_ freeOfRankLocus M d) :=
      isAffineHom_isStableUnderBaseChange.of_isPullback
        (isPullback_morphismRestrict f (freeOfRankLocus M d)).flip hfAff
    rw [isFiniteLocallyFreeOfRank_iff_pointwise]
    exact ⟨‹_›, Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso
      (pushforwardStructureSheafRestrictIso f (freeOfRankLocus M d))
      (isFiniteLocallyFreeOfRank_restrict_freeOfRankLocus M d)⟩

end DCAG.Morphisms

end
