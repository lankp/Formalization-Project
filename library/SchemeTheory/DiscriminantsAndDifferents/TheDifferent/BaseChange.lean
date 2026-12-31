/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleFinite
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteOpenFactorizationExistence
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherentIffFinitePresentation
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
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
