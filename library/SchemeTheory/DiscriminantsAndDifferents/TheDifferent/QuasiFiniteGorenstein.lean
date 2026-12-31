/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/QuasiFiniteGorenstein.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import SchemeTheory.DiscriminantsAndDifferents.TheDifferent.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationIndependence
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Noetherian.Basic
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule0BVG
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement.FiniteFlat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Flat.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.Pairing
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentTFAE.Local
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherentIffFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.LocalRing.Module
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.PairingIndependence
public import Mathlib.Algebra.FiveLemma
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
public import SchemeTheory.Divisors.EffectiveCartier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.CommutativeAlgebra.InvertibleRankOneModule.Basic
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree

/-!
# Quasi-finite Gorenstein morphisms and the different

Let `f : Y ⟶ X` be a flat locally quasi-finite morphism of locally Noetherian schemes with
relative dualizing module `ω_{Y/X}` and trace element `τ_{Y/X}`.  Such an `f` is Gorenstein
exactly when `ω_{Y/X}` is an invertible `𝒪_Y`-module, and this file collects what the different
`𝔇_f` and the closed subscheme `R ⊆ Y` it cuts out look like in that case.

## Main results

* `DCAG.Discriminant.isInvertible_iff_forall_module_invertible`: an invertible module on a
  scheme is exactly a quasi-coherent module whose sections over every affine open form an
  invertible module over the functions there.

## Implementation notes

The statements about the different are made for a flat quasi-finite morphism with invertible
`ω_{Y/X}`, the setting of [Stacks, Tag 0BWA]; invertibility is condition (3) of
[Stacks, Tag 0C16], which
`DCAG.Discriminant.isInvertible_iff_exists_chart_dualizingModule_invertible` relates to the
chartwise condition (4).  Conditions (1) and (2) of that tag, Gorensteinness of `f` and
Gorensteinness of its fibres, are related to each other by
`AlgebraicGeometry.Scheme.Hom.isGorenstein_iff_flat_and_isGorenstein_fiber`, and (1) implies (3)
is `DCAG.Discriminant.isInvertible_of_isGorenstein`, downstream of this file.  The parts of
[Stacks, Tag 0C17], for a quasi-finite Gorenstein morphism, are deduced from the statements here
in `StacksFrontier.AlgebraicGeometry.Different.TheDifferent.GorensteinInvertible`.

## References

* [Stacks Project, Tag 0C17](https://stacks.math.columbia.edu/tag/0C17)
* [Stacks Project, Tag 0C16](https://stacks.math.columbia.edu/tag/0C16)
* [Stacks Project, Tag 0C05](https://stacks.math.columbia.edu/tag/0C05)
* [Stacks Project, Tag 0BW6](https://stacks.math.columbia.edu/tag/0BW6)
* [Stacks Project, Tag 0BW7](https://stacks.math.columbia.edu/tag/0BW7)
* [Stacks Project, Tag 0BWA](https://stacks.math.columbia.edu/tag/0BWA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open scoped AlgebraicGeometry

attribute [local implicit_reducible] SheafOfModules.unit PresheafOfModules.unit
  PresheafOfModules.presheaf TopCat.Sheaf structureSheafRing Scheme.Modules

universe u

namespace DCAG.Discriminant

/-! ### Invertibility of a module sheaf is affine-local on sections -/

/-- A quasi-coherent module is invertible once every point has an affine open neighbourhood over
which its sections form an invertible module. -/
private theorem isInvertible_of_forall_exists_module_invertible {Y : Scheme.{u}} (L : Y.Modules)
    [L.IsQuasicoherent]
    (h : ∀ y : Y, ∃ V : Y.affineOpens, y ∈ V.1 ∧ Module.Invertible Γ(Y, V.1) Γ(L, V.1)) :
    DCAG.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L := by
  refine (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).mpr ?_
  refine DCAG.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one Y L ?_
  refine (Scheme.Modules.isFiniteLocallyFreeOfRank_iff L 1).mp ?_
  refine DCAG.Modules.isFiniteLocallyFreeOfRank_of_module_affineOpens L 1 fun y ↦ ?_
  obtain ⟨V, hyV, _⟩ := h y
  exact ⟨V, hyV, Module.isFiniteLocallyFreeOfRank_one_of_invertible⟩

/-- **An invertible module is affine-locally an invertible module of sections.** A
quasi-coherent `𝒪_Y`-module `L` on a scheme is invertible exactly when, for every affine open
`V = Spec B` of `Y`, the `B`-module `Γ(L, V)` is invertible.

Invertibility of `L` is the same as being finite locally free of rank one, and that property is
affine-local on sections because the restriction of a quasi-coherent module to `Spec Γ(Y, V)` is
the sheaf associated to `Γ(L, V)`. -/
theorem isInvertible_iff_forall_module_invertible {Y : Scheme.{u}} (L : Y.Modules)
    [L.IsQuasicoherent] :
    DCAG.SheafOfModules.IsInvertible Y.presheaf
        (structureSheafRing
          Y.toRingedSpace).property L ↔
      ∀ V : Y.affineOpens, Module.Invertible Γ(Y, V.1) Γ(L, V.1) := by
  constructor
  · intro h V
    have hAG : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj
        Y.ringCatSheaf.property L :=
      (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).mp h
    have hrank : Scheme.Modules.IsFiniteLocallyFreeOfRank L 1 :=
      (Scheme.Modules.isFiniteLocallyFreeOfRank_iff L 1).mpr
        (DCAG.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible Y L hAG)
    have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
    refine Module.invertible_of_isFiniteLocallyFreeOfRank_one ?_
    refine (_root_.tilde_isFiniteLocallyFreeOfRank_iff Γ(Y, V.1) Γ(L, V.1) 1).mp ?_
    exact Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso
      (DCAG.Modules.tildeIsoRestrictFromSpec L V.2).symm
      (Scheme.Modules.IsFiniteLocallyFreeOfRank.restrict V.2.fromSpec hrank)
  · intro h
    refine isInvertible_of_forall_exists_module_invertible L fun y ↦ ?_
    obtain ⟨V, hyV⟩ := DCAG.Divisors.exists_affineOpens_mem y
    exact ⟨V, hyV, h V⟩

end DCAG.Discriminant

end
