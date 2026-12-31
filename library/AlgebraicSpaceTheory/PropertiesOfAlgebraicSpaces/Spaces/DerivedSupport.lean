/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Objects of the derived category supported on a subset

## Main definitions

* `AlgebraicGeometry.Space.CohomologySupportedOn`: the cohomology sheaves of an object of `D(𝒪_F)`
  are supported on a subset of the points of `F`.

## References

* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- An object `E` of `D(𝒪_F)` is supported on a subset `T` of the points of `F` if every cohomology
sheaf of `E` is. -/
@[stacks 08GF]
abbrev CohomologySupportedOn
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    (T : Set (points B S hS F))
    (E : DerivedCategory (Modules.{u, m} B S hS F hF)) : Prop :=
  ∀ i : ℤ,
    supportOfSheaf B S hS F
      ((SheafOfModules.toSheaf
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, m} B S hS F hF) i).obj E)) ⊆ T

/-- An object supported on a subset is supported on every larger subset. -/
theorem CohomologySupportedOn.mono
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    {T T' : Set (points B S hS F)} {E : DerivedCategory (Modules.{u, m} B S hS F hF)}
    (hE : CohomologySupportedOn B S hS F hF T E) (hT : T ⊆ T') :
    CohomologySupportedOn B S hS F hF T' E :=
  fun i ↦ (hE i).trans hT

end AlgebraicGeometry.Space
