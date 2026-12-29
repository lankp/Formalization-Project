/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TrivialNearFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyAndBaseChangeVanishing
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Trivialize
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.FlatAndRelativeDimension
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.AffineBaseSectionsNatIndexed
public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.SerreFiniteness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HomogeneousBasis
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.DegreeZero
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import Preliminaries.SheavesOfModules.PicardGroup.PullbackHom

/-!
# An invertible module on projective space trivial on a fibre is trivial near that fibre

Let `A` be a Noetherian ring, `π : X ⟶ Spec A` proper and flat (for instance `X = ℙᵐ_A`), and
`ℒ` an invertible `𝒪_X`-module. Let `p` be a prime of `A` such that the pullback of `ℒ` to the
fibre `X_p` is trivial, and such that `X_p` has no higher cohomology of `𝒪` and only constant
global functions (for `X_p = ℙᵐ_{κ(p)}` these are the cohomology of projective space, Stacks
01XT). Then `ℒ` has a generating section over `π⁻¹(D(g))` for some `g ∉ p`.

This is the local content of the step of the proof of Stacks 0FH9 which the source attributes to
the projective space bundle formula: an invertible module on a projective space bundle which is
trivial on a fibre is trivial on a neighbourhood of that fibre.

## The argument

By cohomology and base change at a point with no higher fibre cohomology
(`DCAG.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_cohomologyBaseChange`) the
pullback of sections `Γ(X, ℒ) ⟶ Γ(X_p, ℒ|_{X_p})` is a base change along `A ⟶ κ(p)`. The target
is `Γ(X_p, 𝒪) ≠ 0`, so some global section `s` of `ℒ` has nonzero restriction to the fibre. A
nonzero global section of the trivial module on a scheme whose global functions form a field
generates it, so `s` vanishes nowhere on `X_p`, hence (Stacks 0H78) nowhere along `π⁻¹(p)`. The
locus where `s` vanishes is closed, its image under the proper `π` is closed and misses `p`, so a
basic open `D(g) ∋ p` misses it, and `s` generates `ℒ` over `π⁻¹(D(g))` (Stacks 01CY).

## Main results

* `DCAG.ProjectiveBundle.mem_nonvanishingLocus_of_iso_unit`: a nonzero global section of a
  trivial module vanishes nowhere, when the global functions form a field.

## References

* [Stacks Project, Tag 0FH9](https://stacks.math.columbia.edu/tag/0FH9)
* [Stacks Project, Tag 0BDK](https://stacks.math.columbia.edu/tag/0BDK)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.ProjectiveBundle

open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver twistZeroIsoUnit)

/-- **A nonzero global section of a trivial module vanishes nowhere**, on a scheme whose global
functions form a field: it corresponds to a nonzero, hence invertible, global function. -/
theorem mem_nonvanishingLocus_of_iso_unit {Y : Scheme.{u}} (M : Y.Modules)
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf) (hfield : IsField Γ(Y, ⊤)) (t : Γ(M, ⊤))
    (ht : t ≠ 0) (y : Y) : y ∈ DCAG.Ample.nonvanishingLocus M t := by
  have hcomp' : ∀ z, e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) z) = z := fun z =>
    congrArg (fun φ => (φ.val.app (op ⊤)).hom z) e.hom_inv_id
  set c : Γ(Y, ⊤) := e.hom.val.app (op ⊤) t with hc_def
  have hc0 : c ≠ 0 := fun h => ht (by rw [← hcomp' t, ← hc_def, h]; exact map_zero _)
  have hcu : IsUnit c := by
    obtain ⟨d, hd⟩ := hfield.mul_inv_cancel hc0
    exact ⟨⟨c, d, hd, by rw [mul_comm]; exact hd⟩, rfl⟩
  let gO : GeneratorSections Y.toRingedSpace (SheafOfModules.unit Y.ringCatSheaf) ⊤ :=
    ⟨c, fun V h => by
      change Function.Bijective (fun r : Γ(Y, V) => r * Y.presheaf.map (homOfLE h).op c)
      exact IsUnit.isUnit_iff_mulRight_bijective.mp
        (hcu.map (Y.presheaf.map (homOfLE h).op).hom)⟩
  let gM : GeneratorSections Y.toRingedSpace M ⊤ :=
    generatorMapIso (X := Y.toRingedSpace) e.symm ⊤ gO
  have hgM : gM.val = t := hcomp' t
  have : ∀ w : Y.toRingedSpace.carrier, IsLocalRing
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y.toRingedSpace w) :=
    fun w => Y.isLocalRing w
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

end
