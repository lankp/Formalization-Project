/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TrivialNearFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyAndBaseChangeVanishing
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.SheavesOfModules.PicardGroup.PullbackHom
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.Flat
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.DegreeZero
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion

/-!
# Sections of trivial modules

## Main results

* `mem_nonvanishingLocus_of_iso_unit`: if the global functions on a scheme form a field, then a
  nonzero section of a trivial module has no zero.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BDK
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.ProjectiveBundle

open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver twistZeroIsoUnit)

/-- Let `M ≅ 𝒪_Y` be a module on a scheme whose global functions form a field.  A nonzero global
section of `M` generates `M` at every point. -/
theorem mem_nonvanishingLocus_of_iso_unit {Y : Scheme.{u}} (M : Y.Modules)
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf) (hfield : IsField Γ(Y, ⊤)) (t : Γ(M, ⊤))
    (ht : t ≠ 0) (y : Y) : y ∈ DCAG.Ample.nonvanishingLocus M t := by
  have hcomp' : ∀ z, e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) z) = z := fun z ↦
    congrArg (fun φ ↦ (φ.val.app (op ⊤)).hom z) e.hom_inv_id
  set c : Γ(Y, ⊤) := e.hom.val.app (op ⊤) t with hc_def
  have hc0 : c ≠ 0 := fun h ↦ ht (by rw [← hcomp' t, ← hc_def, h]; exact map_zero _)
  have hcu : IsUnit c := by
    obtain ⟨d, hd⟩ := hfield.mul_inv_cancel hc0
    exact ⟨⟨c, d, hd, by rw [mul_comm]; exact hd⟩, rfl⟩
  let gO : GeneratorSections Y.toRingedSpace (SheafOfModules.unit Y.ringCatSheaf) ⊤ :=
    ⟨c, fun V h ↦ by
      change Function.Bijective (fun r : Γ(Y, V) ↦ r * Y.presheaf.map (homOfLE h).op c)
      exact IsUnit.isUnit_iff_mulRight_bijective.mp
        (hcu.map (Y.presheaf.map (homOfLE h).op).hom)⟩
  let gM : GeneratorSections Y.toRingedSpace M ⊤ :=
    generatorMapIso (X := Y.toRingedSpace) e.symm ⊤ gO
  have hgM : gM.val = t := hcomp' t
  have : ∀ w : Y.toRingedSpace.carrier, IsLocalRing
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y.toRingedSpace w) :=
    fun w ↦ Y.isLocalRing w
  have : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property M :=
    isInvertible_of_isTrivial ⟨e⟩
  rw [← DCAG.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq Y M t]
  have h := DCAG.SheafOfModules.notMem_maximalIdeal_smul_top_of_generator M gM y
    (Opens.mem_top y)
  rw [hgM] at h
  change _ ∉ _
  rw [DCAG.NonvanishingSpelling.sectionsEquiv_symm_eval,
    show (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  exact h

end DCAG.ProjectiveBundle
