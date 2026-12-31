/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CoherentSectionUniverseLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; names of modules and
docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift

/-!
# Coherence under the universe lift of the sections

`SheafOfModules.uliftForPresentation` raises the universe of the sections of a sheaf of modules and
keeps the sheaf of rings.

## Main results

* `SheafOfModules.isCoherentOnSite_uliftForPresentation`: the lift of a coherent module is coherent.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{r}}

/-- If `M` is coherent on the site, then so is the module of the sections of `M` lifted to a higher
universe. -/
theorem isCoherentOnSite_uliftForPresentation (M : SheafOfModules.{m} R)
    (h : IsCoherentOnSite M) :
    IsCoherentOnSite (uliftForPresentation.{u, v, r, m, t} M) :=
  .mk'
    (DCAG.SheafOfModules.isFiniteType_of_sectionwiseEquiv
      (fun _ ↦ RingEquiv.refl _) (fun _ ↦ AddEquiv.ulift.symm) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ rfl) h.isFiniteType) fun U n s ↦
    DCAG.SheafOfModules.CoherentLift.relations_isFiniteType_of_sectionwiseEquiv
      (fun _ ↦ RingEquiv.refl _) (fun _ _ ↦ rfl) (fun _ ↦ AddEquiv.ulift.symm)
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) s (h.kernel_isFiniteType U n _)

end SheafOfModules

end
