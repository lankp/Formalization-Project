/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperSupportSerre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteEpi
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The empty set and the zero module have proper support

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type.  A closed subset of `|X|` is proper over `Y` if the closed subspaces with this set of points
are ([Stacks, Tag 0CZD]).  The empty subset is proper over `Y`, and so is the support of a zero
module.

## Main results

* `AlgebraicGeometry.Space.isProperOver_empty`
* `AlgebraicGeometry.Space.hasProperSupport_of_isZero`

## References

* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The empty support -/

/-- **The empty subset of the point set of `X` is proper over `Y`.** -/
theorem isProperOver_empty (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f) :
    IsProperOver B S hS hX hY f hf (∅ : Set (points B S hS X)) isClosed_empty := by
  refine isProperOver_of_subset B S hS hX hY f hf ∅
    (⋃ _ : Fin 0, (∅ : Set (points B S hS X))) isClosed_empty
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_empty) (Set.empty_subset _) ?_
  exact isProperOver_iUnion B S hS hX hY f hf (fun _ : Fin 0 ↦ ∅)
    (fun _ ↦ isClosed_empty) (fun i ↦ i.elim0)

/-- **A zero `𝒪_X`-module has support proper over `Y`.** -/
theorem hasProperSupport_of_isZero (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    {M : Modules.{u, u} B S hS X hX} (hM : IsZero M) :
    HasProperSupport B S hS hX hY f hf ((SheafOfModules.toSheaf _).obj M) := by
  have hsupp : supportOfSheaf B S hS X ((SheafOfModules.toSheaf _).obj M) = ∅ :=
    (supportOfSheaf_eq_empty_iff_isZero B S hS ⟨X, hX⟩ M).2 hM
  have hcl : IsClosed (supportOfSheaf B S hS X ((SheafOfModules.toSheaf _).obj M)) := by
    rw [hsupp]; exact isClosed_empty
  exact ⟨hcl, isProperOver_of_subset B S hS hX hY f hf _ ∅ hcl isClosed_empty hsupp.subset
    (isProperOver_empty B S hS hX hY f hf)⟩

end AlgebraicGeometry.Space

end
