/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleSliceBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtalePseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleSliceConservativity
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.ZeroLocality
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Local boundedness of a complex with pseudo-coherent pullback

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site, and let
`E` be an object of `D(𝒪_S)` with `ε^*E` `m`-pseudo-coherent.  The opens of `S` on which the
cohomology of `E` vanishes in high degrees cover `S`.

## Main results

* `AlgebraicGeometry.SmallEtale.exists_opens_isZero_homology_gt_of_isPseudoCoherentFromSmallEtale`
* `AlgebraicGeometry.SmallEtale.boundedOpens_mem_grothendieckTopology`

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u d d'

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))]

omit [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))] in
/-- A module on the small étale site of `S` that vanishes on an object `T` vanishes on the image of
`T` in `S`. -/
public theorem isZero_over_opensObj_imageOpen_of_isZero_over
    (T : SmallEtale B S hS) (M : SheafOfModules.{u} (structureSheaf B S hS))
    (h : IsZero (M.over T)) :
    IsZero (M.over ((opensToSmallEtale B S hS).obj (imageOpen B S hS T))) :=
  DCAG.SheafOfModules.isZero_of_coversTop
    (DCAG.SheafOfModules.coversTop_over_of_ofArrows_mem (topology B S hS)
      ((opensToSmallEtale B S hS).obj (imageOpen B S hS T)) (fun _ : Unit ↦ T)
      (fun _ ↦ toImageOpen B S hS T) (ofArrows_toImageOpen_mem_topology B S hS T))
    _ fun _ ↦ DCAG.SheafOfModules.isZero_over_over_of_isZero_over M _ _ h

/-- Let `E` be an object of `D(𝒪_S)` with `ε^*E` `m`-pseudo-coherent on the small étale site.  Every
point `x` of an open `U` of `S` has an open neighborhood `V ≤ U` and an integer `b` with `H^j(E)|_V
= 0` for `j > b`. -/
public theorem exists_opens_isZero_homology_gt_of_isPseudoCoherentFromSmallEtale
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS).IsPseudoCoherentFrom
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj E) m)
    (U : S.Opens) (x : ↥S) (hx : x ∈ U) :
    ∃ V : S.Opens, V ≤ U ∧ x ∈ V ∧ ∃ b : ℤ, ∀ j : ℤ, b < j →
      IsZero ((((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} S.ringCatSheaf) j).obj E)).over V) := by
  obtain ⟨S₀, hS₀, hdata⟩ :=
    AlgebraicGeometry.RingedSite.exists_local_isZero_homology_gt
      (smallEtaleRingedSite B S hS) hE
      ((opensToSmallEtale B S hS).obj U)
  obtain ⟨Z, g, hg, hxZ⟩ := exists_mem_arrows_mem_range B S hS hS₀
    (⟨x, hx⟩ : (toScheme B S hS).obj ((opensToSmallEtale B S hS).obj U))
  obtain ⟨T, q, f₀, hf₀, rfl⟩ := hg
  obtain ⟨b, hb⟩ := hdata f₀ hf₀
  refine ⟨imageOpen B S hS Z, ?_, ?_, b, fun j hj ↦ ?_⟩
  · calc imageOpen B S hS Z ≤ imageOpen B S hS T := imageOpen_le_imageOpen B S hS q
      _ ≤ imageOpen B S hS ((opensToSmallEtale B S hS).obj U) :=
        imageOpen_le_imageOpen B S hS f₀
      _ = U := imageOpen_opensObj B S hS U
  · obtain ⟨z, hz⟩ := hxZ
    refine ⟨z, ?_⟩
    rw [BigEtaleOver.hom_hom_eq B S hS (q ≫ f₀).hom]
    exact congrArg Subtype.val hz
  · exact isZero_homology_over_of_isZero_homology_over_associatedModule B S hS _ E j
      (isZero_over_opensObj_imageOpen_of_isZero_over B S hS Z _
        (DCAG.SheafOfModules.isZero_over_of_hom _ q (hb j hj)))

/-- Let `E` be an object of `D(𝒪_S)` with `ε^*E` `m`-pseudo-coherent on the small étale site.  The
opens on which the cohomology of `E` vanishes in high degrees cover every open `U` of `S`. -/
public theorem boundedOpens_mem_grothendieckTopology
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS).IsPseudoCoherentFrom
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj E) m)
    (U : S.Opens) :
    Sieve.ofObjects
      (Subtype.val : {V : S.Opens // ∃ b : ℤ, ∀ j : ℤ, b < j →
        IsZero ((((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} S.ringCatSheaf) j).obj E)).over V)} → S.Opens) U ∈
      Opens.grothendieckTopology ↥S U := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨V, hVU, hxV, b, hb⟩ :=
    exists_opens_isZero_homology_gt_of_isPseudoCoherentFromSmallEtale B S hS E m hE U x hx
  exact ⟨V, homOfLE hVU, ⟨⟨V, b, hb⟩, ⟨𝟙 _⟩⟩, hxV⟩

end AlgebraicGeometry.SmallEtale
