/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentAbelian/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Coherence of the direct image in degree zero

For a morphism of schemes `f : X ⟶ S` and a sheaf of modules `F` on `X`, `R⁰ f_* F ≅ f_* F`.

## Main results

* `AlgebraicGeometry.CoherentAbelian.isCoherent_higherDirectImage_zero_iff`: `R⁰ f_* F` is coherent
  if and only if `f_* F` is.

## References

* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 02O4](https://stacks.math.columbia.edu/tag/02O4)
* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.CoherentAbelian

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)

/-- The sheaf of modules `R⁰ f_* F` is coherent if and only if `f_* F` is. -/
theorem isCoherent_higherDirectImage_zero_iff :
    (((Scheme.Modules.pushforward f).rightDerivedPlus 0).obj F).IsCoherent ↔
      ((Scheme.Modules.pushforward f).obj F).IsCoherent :=
  ObjectProperty.prop_iff_of_iso
    (P := fun M : SheafOfModules.{u} S.ringCatSheaf => M.IsCoherent)
    (DCAG.AlgebraicGeometry.HigherDirectImage.higherDirectImageZeroIso f F)

end AlgebraicGeometry.CoherentAbelian

end
