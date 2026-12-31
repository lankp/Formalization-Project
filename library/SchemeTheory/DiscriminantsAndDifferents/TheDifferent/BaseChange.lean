/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.FiniteCase
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.LocalStructure
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.TargetAway
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.FiniteProjectiveTarget
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.Bijective
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.PairingIndependence
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Smooth.Flat
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange
public import Mathlib.RingTheory.Flat.Basic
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
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.Pairing
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Noetherian.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.FiveLemma
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement.FiniteFlat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationIndependence
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule0BVG
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Ideal.Maximal
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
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
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Preliminaries.CommutativeAlgebra.Support.Basic

/-!
# Base change of the different

Let `f : Y ⟶ X` be a flat locally quasi-finite morphism of locally Noetherian schemes and let
`g : X' ⟶ X` be arbitrary, with `Y' = X' ×_X Y` and `f' : Y' ⟶ X'` the base change of `f`. Let
`R ⊆ Y` and `R' ⊆ Y'` be the closed subschemes cut out by the differents `𝔇_f` and `𝔇_{f'}`.
This file proves [Stacks, Tag 0BW7]: the projection `Y' → Y` induces a bijective closed
immersion `R' → R ×_Y Y'`, which is an isomorphism when `g` is flat and also when `ω_{Y/X}` is
invertible.

## Implementation notes

As in `StacksFrontier.AlgebraicGeometry.Different.TheDifferent.Basic`, the relative dualizing
module of Tag 0BVG and its trace element of Tag 0BVJ are taken as data, namely a
`DCAG.Discriminant.RelativeDualizingModuleData` together with a
`DCAG.Discriminant.RelativeTraceSection`; the sheaf itself is not constructed anywhere in this
library. Both `f` and `f'` therefore carry their own such data, and no compatibility between the
two is assumed: the chart identifications of the data pin the sections over every affine chart
to the algebraic relative dualizing module of that chart, and the trace-section condition pins
the trace element there by the uniqueness of Tag 0BT7, so the comparison of the two differents
is forced.

`R` and `R'` are not constructed either: the hypothesis on a closed immersion `i : R ⟶ Y` is
`i.ker = differentIdealSheaf ω τ`, i.e. that `R` is the closed subscheme of `Y` cut out by the
different. `AlgebraicGeometry.Scheme.IdealSheafData.subschemeι` of `differentIdealSheaf ω τ`
satisfies it, by `AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι`.

Invertibility of `ω_{Y/X}` is spelled as invertibility of the module of sections over every
affine open of `Y`. For a quasi-coherent module that is the same condition as being an
invertible sheaf, since over an affine open the sheaf is the tilde of its sections.

The commutative algebra is in
`StacksFrontier.RingTheory.Ideal.Annihilator.QuotientSpanBaseChange`: the different of a chart
is the ideal `DCAG.Annihilator.cokerSpanIdeal` of the relative dualizing module and its trace
element, and all four assertions of the tag are the behaviour of that ideal under base change.
Tag 0BVF identifies `ω_{B'/A'}` with `B' ⊗_B ω_{B/A}` and Tag 0BT9 says the trace element
matches; the chart of `Y'` is identified with `Spec(A' ⊗_A B)` through
`AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen`.

## References

* [Stacks Project, Tag 0BW7](https://stacks.math.columbia.edu/tag/0BW7)
* [Stacks Project, Tag 0BVF](https://stacks.math.columbia.edu/tag/0BVF)
* [Stacks Project, Tag 0BT9](https://stacks.math.columbia.edu/tag/0BT9)
* [Stacks Project, Tag 0BT7](https://stacks.math.columbia.edu/tag/0BT7)
* [Stacks Project, Tag 00L2](https://stacks.math.columbia.edu/tag/00L2)
* [Stacks Project, Tag 0BUR](https://stacks.math.columbia.edu/tag/0BUR)
* [Stacks Project, Tag 07T8](https://stacks.math.columbia.edu/tag/07T8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open scoped AlgebraicGeometry TensorProduct

attribute [local implicit_reducible] SheafOfModules.unit PresheafOfModules.unit
  PresheafOfModules.presheaf TopCat.Sheaf structureSheafRing Scheme.Modules

universe u

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-! ### Ideal sheaves, inverse images and affine charts -/

section Gluing

/-- Every point of a scheme lies in an affine open contained in a given open neighbourhood. -/
theorem exists_affine_subset {Y : Scheme.{u}} (y : Y) (O : Y.Opens) (hy : y ∈ O) :
    ∃ V : Y.affineOpens, y ∈ V.1 ∧ V.1 ≤ O := by
  obtain ⟨-, ⟨V, hV, rfl⟩, hyV, hVO⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy O.isOpen
  exact ⟨⟨V, hV⟩, hyV, hVO⟩

end Gluing

end DCAG.Discriminant

end
