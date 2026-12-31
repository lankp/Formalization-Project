/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/FreePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Basic

/-!
# Generating global sections as a presentation by a free module

Let `X` be a scheme and `(s_i)` a family of global sections of an invertible `𝒪_X`-module `M` whose
germs generate every stalk. The corresponding morphism from the free module on the index set to `M`
is an epimorphism.

## Main results

* `epi_freeHomEquiv_symm_of_generatesStalks`: a family of global sections of an invertible module
  that generates every stalk presents the module as a quotient of the free module on the index set.

## References

* [Stacks Project, Tag 01AN](https://stacks.math.columbia.edu/tag/01AN)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 089S](https://stacks.math.columbia.edu/tag/089S)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped DCAG.ModuleStalk DCAG.FinGenFromCover

universe u

namespace DCAG.ProjectiveFromSections

attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Modules.Hom AlgebraicGeometry.Scheme.Modules.pullback
  AlgebraicGeometry.Scheme.Modules.pushforward
  TopCat.Sheaf CategoryTheory.sheafCompose
  SheafOfModules.unit PresheafOfModules.unit

/-! ### Invertibility and rank one -/

/-- The value over `X` of the global section that corresponds to `t` is `t`. -/
private theorem eval_sectionsEquiv_symm {X : Scheme.{u}} (M : X.Modules) (t : Γ(M, ⊤)) :
    ((DCAG.NonvanishingSpelling.sectionsEquiv X M).symm t).eval (op ⊤) = t :=
  (DCAG.NonvanishingSpelling.sectionsEquiv X M).apply_symm_apply t

/-- A family of global sections of an invertible module that generates every stalk presents the
module as a quotient of the free module on the index set. -/
theorem epi_freeHomEquiv_symm_of_generatesStalks {X : Scheme.{u}} {M : X.Modules}
    [DCAG.Ample.IsInvertibleModule X M] {ι : Type u} (s : ι → Γ(M, ⊤))
    (hs : DCAG.ProjectiveFromSections.GeneratesStalks s) :
    Epi (M.freeHomEquiv.symm
      (fun i ↦ (DCAG.NonvanishingSpelling.sectionsEquiv X M).symm (s i))) := by
  refine (AlgebraicGeometry.generates_iff_stalkwise_generates X.ringCatSheaf M _).mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := DCAG.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hs x
  simp only [eval_sectionsEquiv_symm]
  exact DCAG.FinGenFromCover.span_eq_top_of_mem_nonvanishingLocus M s hi

end DCAG.ProjectiveFromSections

end
