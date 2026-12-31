/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardLocallyTrivial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Preliminaries.SheavesOfModules.PicardGroup.Basic

/-!
# Invertible modules on a scheme are locally trivial

## Main results

* `DCAG.Picard.exists_mem_schemePullbackClass_eq_zero`: every point of a scheme has an open
  neighbourhood on which a given Picard class is zero.
* `DCAG.Picard.exists_openCover_schemePullbackClass_eq_zero`: There is an open covering of a scheme
  on whose members a given Picard class is zero.
* `DCAG.Picard.eq_zero_iff_nonempty_iso_unit`: a Picard class is zero if and only if the invertible
  module that represents it is trivial.
* `DCAG.Picard.schemePullbackClass_eq_zero_iff_nonempty_iso_unit`: the inverse image of a Picard
  class along `g` is zero if and only if that of the invertible module that represents it is
  trivial.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Picard

/-- The inverse image of a Picard class along `g` is zero if and only if that of the invertible
module that represents it is trivial. -/
private theorem schemePullbackClass_eq_zero_iff_nonempty_iso_unit_aux {Y Z : Scheme.{u}}
    (g : Y ⟶ Z) (x : ofScheme Z) :
    schemePullbackClass g x = 0 ↔
      Nonempty ((Scheme.Modules.pullback g).obj (picardRepresentative Z.toRingedSpace x).obj ≅
        SheafOfModules.unit Y.ringCatSheaf) := by
  have key := pullbackClass_classOf g.toLRSHom.toShHom
    (picardRepresentative Z.toRingedSpace x).obj
    (picardRepresentative Z.toRingedSpace x).property
  rw [classOf_picardRepresentative] at key
  rw [show schemePullbackClass g x = _ from key]
  exact DCAG.SheafOfModules.picardClass_eq_zero_iff _ _ _ _

/-- Every point of a scheme has an open neighbourhood on which a given Picard class is zero. -/
theorem exists_mem_schemePullbackClass_eq_zero {Y : Scheme.{u}} (N : ofScheme Y) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ schemePullbackClass U.ι N = 0 := by
  classical
  have hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (picardRepresentative Y.toRingedSpace N).obj :=
    (picardRepresentative Y.toRingedSpace N).property
  have hL' : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (picardRepresentative Y.toRingedSpace N).obj :=
    hL
  have hrk : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (picardRepresentative Y.toRingedSpace N).obj 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible Y _
  obtain ⟨U, hyU, ⟨e⟩⟩ :=
    AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_of_sheafOfModules
      (picardRepresentative Y.toRingedSpace N).obj 1 hrk y
  refine ⟨U, hyU, ?_⟩
  have efree : SheafOfModules.free.{u} (R := (U : Scheme.{u}).ringCatSheaf) (ULift (Fin 1)) ≅
      SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf :=
    Limits.coproductUniqueIso (fun _ : ULift (Fin 1) ↦ SheafOfModules.unit _)
  have epull : (Scheme.Modules.pullback U.ι).obj (picardRepresentative Y.toRingedSpace N).obj ≅
      SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫ e ≪≫ efree
  exact (schemePullbackClass_eq_zero_iff_nonempty_iso_unit_aux U.ι N).mpr ⟨epull⟩

/-- There is an open covering of a scheme on whose members a given Picard class is zero. -/
theorem exists_openCover_schemePullbackClass_eq_zero {Y : Scheme.{u}} (N : ofScheme Y) :
    ∃ 𝒰 : Y.OpenCover.{u, u}, ∀ i, schemePullbackClass (𝒰.f i) N = 0 := by
  classical
  choose U hU hzero using fun y : Y ↦ exists_mem_schemePullbackClass_eq_zero N y
  have hcov : IsOpenCover U :=
    .mk <| top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hU y⟩
  exact ⟨Scheme.openCoverOfIsOpenCover (s := (↥Y : Type u)) Y U hcov, hzero⟩

/-! ### Vanishing of a class read off its representative -/

/-- A Picard class is zero if and only if the invertible module that represents it is trivial. -/
theorem eq_zero_iff_nonempty_iso_unit {Y : Scheme.{u}} (x : ofScheme Y) :
    x = 0 ↔ Nonempty ((picardRepresentative Y.toRingedSpace x).obj ≅
      SheafOfModules.unit Y.ringCatSheaf) := by
  have h := DCAG.SheafOfModules.picardClass_eq_zero_iff _ _
    (picardRepresentative Y.toRingedSpace x).obj
    (picardRepresentative Y.toRingedSpace x).property
  rwa [classOf_picardRepresentative] at h

/-- The inverse image of a Picard class along `g` is zero if and only if that of the invertible
module that represents it is trivial. -/
theorem schemePullbackClass_eq_zero_iff_nonempty_iso_unit {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (x : ofScheme Z) :
    schemePullbackClass g x = 0 ↔
      Nonempty ((Scheme.Modules.pullback g).obj (picardRepresentative Z.toRingedSpace x).obj ≅
        SheafOfModules.unit Y.ringCatSheaf) :=
  schemePullbackClass_eq_zero_iff_nonempty_iso_unit_aux g x

end DCAG.Picard

end
