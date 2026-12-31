/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactlySupportedCohomology/ShriekTrianglesData.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.DeligneSystemTriangleExtensionCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeProper
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Noetherian

/-!
# Compactifications over a Noetherian base

The ambient scheme of a compactification of a scheme over a Noetherian base is Noetherian.

## Main results

* `AlgebraicGeometry.CompactificationOf.isNoetherian_space`: the statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

attribute [local instance] CategoryTheory.uliftCategory

universe v u₁ u₂ u₃

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {U X : Scheme.{u}}

variable {X' Y : Scheme.{u}}

/-- The ambient scheme of a compactification of a scheme over a Noetherian base is Noetherian: it
is proper over the base, hence of finite type over it, so locally Noetherian, and quasi-compact
over a quasi-compact scheme. -/
instance CompactificationOf.isNoetherian_space {B : Scheme.{u}} [IsNoetherian B]
    {X₀ : Over B} (c : CompactificationOf X₀) : IsNoetherian c.space :=
  have : IsLocallyNoetherian c.space := LocallyOfFiniteType.isLocallyNoetherian (Y := B) c.toBase
  have : CompactSpace c.space := QuasiCompact.compactSpace_of_compactSpace (Y := B) c.toBase
  {}

end AlgebraicGeometry
