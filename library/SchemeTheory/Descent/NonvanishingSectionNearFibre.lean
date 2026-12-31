/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/NonvanishingSectionNearFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection

/-!
# A section that vanishes nowhere on a fibre of a closed morphism

Let `p : P ⟶ S` be a morphism of schemes whose underlying map is closed, `L` an invertible module on
`P` and `σ` a global section of `L` that vanishes at no point over `s ∈ S`. Then `L` is trivial over
`P ×[S] U` for an open neighbourhood `U` of `s`.

## Main results

* `AlgebraicGeometry.SheafOfModules.exists_isTrivial_modulePullback_fst_ι_of_mem_nonvanishingLocus`:
  the statement above.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0BF1](https://stacks.math.columbia.edu/tag/0BF1)
* [Stacks Project, Tag 0BF2](https://stacks.math.columbia.edu/tag/0BF2)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {S P : Scheme.{u}} (p : P ⟶ S)
  (L : _root_.SheafOfModules.{u} (structureSheafRing P.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible P.presheaf
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) P.IsSheaf) L]

/-- Let `p : P ⟶ S` be a morphism whose underlying map is closed, `L` an invertible module on `P`
and `σ` a global section of `L` that vanishes at no point over `s`. Then `L` is trivial over
`P ×[S] U` for an open neighbourhood `U` of `s`. -/
theorem exists_isTrivial_modulePullback_fst_ι_of_mem_nonvanishingLocus
    (hp : IsClosedMap p.base) (σ : L.sections) (s : S)
    (hσ : ∀ x : P, p.base x = s →
      x ∈ DCAG.SheafOfModules.nonvanishingLocus (X := P.toRingedSpace) L σ) :
    ∃ U : S.Opens, s ∈ U ∧
      DCAG.SheafOfModules.IsTrivial (pullback p U.ι).presheaf
        (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat)
          (pullback p U.ι).IsSheaf)
        ((modulePullback (pullback.fst p U.ι).toLRSHom.toShHom).obj L) := by
  have _ : ∀ x : P.toRingedSpace.carrier,
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk P.toRingedSpace x) :=
    fun x ↦ P.isLocalRing x
  have : DCAG.SheafOfModules.IsInvertible P.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) P.IsSheaf) L :=
    inferInstance
  obtain ⟨V, hVo, hsV, hVsub⟩ := DCAG.SheafOfModules.exists_isOpen_mem_preimage_subset hp
    (DCAG.SheafOfModules.isOpen_nonvanishingLocus (X := P.toRingedSpace) L σ) (y := s)
    (fun x hx ↦ hσ x hx)
  let U : S.Opens := ⟨V, hVo⟩
  refine ⟨U, hsV, ?_⟩
  let q : pullback p U.ι ⟶ P := pullback.fst p U.ι
  have hinv : DCAG.SheafOfModules.IsInvertible (pullback p U.ι).presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat)
        (pullback p U.ι).IsSheaf)
      ((modulePullback q.toLRSHom.toShHom).obj L) :=
    DCAG.RingedSpace.modulePullback_isInvertible_algebraicGeometry _ L ‹_›
  refine isTrivial_of_nonvanishingLocus_eq_univ (X := pullback p U.ι)
    ((modulePullback q.toLRSHom.toShHom).obj L)
    (DCAG.SheafOfModules.modulePullbackSection q.toLRSHom L σ) ?_
  refine (DCAG.SheafOfModules.preimage_nonvanishingLocus q.toLRSHom L σ).symm.trans
    (Set.eq_univ_of_forall fun y ↦ hVsub ?_)
  change p.base (q.base y) ∈ V
  have hy : p.base (q.base y) = U.ι.base ((pullback.snd p U.ι).base y) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  rw [hy]
  exact ((pullback.snd p U.ι).base y).2

end AlgebraicGeometry.SheafOfModules

end
