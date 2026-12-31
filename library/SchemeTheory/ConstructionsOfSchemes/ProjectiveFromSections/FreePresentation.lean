/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/FreePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Basic
public import Preliminaries.SheavesOfModules.InvertibleLocallyFree.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic

/-!
# Generation by global sections as a presentation by a free module

Let `X` be a scheme and `M` an `𝒪_X`-module. A family `(s_i)` of global sections of `M` indexed
by a type `ι` determines a morphism `free ι ⟶ M` out of the free module, and Mathlib's
`SheafOfModules.freeHomEquiv` is the bijection between the two data. This module compares two
conditions on such a family:

* `DCAG.ProjectiveFromSections.GeneratesStalks`, the hypothesis of Stacks Tag 01NE: the germs
  of the `s_i` generate every stalk of `M` over `𝒪_{X,x}`;
* `Epi` of the associated morphism out of the free module, which is how a *quotient* of the free
  module is presented, for instance in the Grassmannian functor of Stacks Tag 089S.

It also proves that invertibility is finite local freeness of rank one, and the compatibility of
the morphism out of the free module with pullback along a morphism of schemes.

## Main results

* `DCAG.ProjectiveFromSections.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule` and
  `DCAG.ProjectiveFromSections.isInvertibleModule_of_isFiniteLocallyFreeOfRank_one`:
  invertibility of an `𝒪_X`-module is finite local freeness of rank one.
* `DCAG.ProjectiveFromSections.epi_freeHomEquiv_symm_of_generatesStalks` and
  `DCAG.ProjectiveFromSections.generatesStalks_of_epi_freeHomEquiv_symm`: for an invertible
  module, generation of the stalks by a family of global sections is exactly surjectivity of the
  associated morphism out of the free module; the second direction needs no invertibility.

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

/-- An invertible `𝒪_X`-module is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertibleModule {X : Scheme.{u}} (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (R := X.ringCatSheaf) M 1 :=
  DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X M

open DCAG.InvertibleLocallyFree in
/-- An `𝒪_X`-module that is finite locally free of rank one is invertible. -/
theorem isInvertibleModule_of_isFiniteLocallyFreeOfRank_one {X : Scheme.{u}} (M : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (R := X.ringCatSheaf) M 1] :
    DCAG.Ample.IsInvertibleModule X M := by
  have h := (isFiniteLocallyFreeOfRank_iff_invertible_isFiniteLocallyFreeOfRank
      X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) M 1).mp (by assumption)
  exact DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (DCAG.SheafOfModules.Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one' M h)

/-- The global section of the module attached to a section by `sectionsEquiv.symm` evaluates back
to that section. -/
private theorem eval_sectionsEquiv_symm {X : Scheme.{u}} (M : X.Modules) (t : Γ(M, ⊤)) :
    ((DCAG.NonvanishingSpelling.sectionsEquiv X M).symm t).eval (op ⊤) = t :=
  (DCAG.NonvanishingSpelling.sectionsEquiv X M).apply_symm_apply t

/-- A family of global sections of an invertible module that generates every stalk presents the
module as a quotient of the free module on the index set. -/
theorem epi_freeHomEquiv_symm_of_generatesStalks {X : Scheme.{u}} {M : X.Modules}
    [DCAG.Ample.IsInvertibleModule X M] {ι : Type u} (s : ι → Γ(M, ⊤))
    (hs : DCAG.ProjectiveFromSections.GeneratesStalks s) :
    Epi (M.freeHomEquiv.symm
      (fun i => (DCAG.NonvanishingSpelling.sectionsEquiv X M).symm (s i))) := by
  refine (AlgebraicGeometry.generates_iff_stalkwise_generates X.ringCatSheaf M _).mpr fun x => ?_
  obtain ⟨i, hi⟩ := DCAG.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hs x
  simp only [eval_sectionsEquiv_symm]
  exact DCAG.FinGenFromCover.span_eq_top_of_mem_nonvanishingLocus M s hi

end DCAG.ProjectiveFromSections

end
