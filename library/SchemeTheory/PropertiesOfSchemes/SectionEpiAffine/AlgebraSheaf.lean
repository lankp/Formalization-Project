/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionEpiAffine/AlgebraSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic

/-!
# Locally surjective morphisms of quasi-coherent algebras

## Main results

* `DCAG.SectionEpiAffine.surjective_sections_of_isLocallySurjective`: a locally surjective morphism
  of quasi-coherent sheaves of algebras is surjective on the sections over an affine open.
* `DCAG.SectionEpiAffine.epi_underlyingModuleMap_of_isLocallySurjective`: it is an epimorphism of
  modules.
* `DCAG.SectionEpiAffine.isQuasicoherent_unitAlgebra`: the structure sheaf is a quasi-coherent
  algebra.

## Implementation notes

An epimorphism of sheaves of rings need not be locally surjective, for instance `ℤ → ℚ`.

## References

* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.RelativeSpec

universe u

namespace DCAG.SectionEpiAffine

variable {X : Scheme.{u}}

/-- A locally surjective morphism of sheaves of algebras is an epimorphism of the underlying
modules. -/
theorem epi_underlyingModuleMap_of_isLocallySurjective {A B : AlgebraSheaf X} (φ : A ⟶ B)
    (hφ : Sheaf.IsLocallySurjective φ.right) :
    Epi (AlgebraSheaf.underlyingModuleMap φ) :=
  DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun s ↦ hφ.imageSieve_mem s⟩

/-- A locally surjective morphism of quasi-coherent sheaves of algebras is surjective on the
sections over an affine open. -/
theorem surjective_sections_of_isLocallySurjective {A B : AlgebraSheaf X} (φ : A ⟶ B)
    (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent) (hφ : Sheaf.IsLocallySurjective φ.right)
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (φ.right.hom.app (op U)).hom :=
  have := hA
  have := hB
  have := epi_underlyingModuleMap_of_isLocallySurjective φ hφ
  surjective_app_of_isAffineOpen X (AlgebraSheaf.underlyingModuleMap φ) U hU

/-- The structure sheaf is quasi-coherent as an algebra over itself. -/
theorem isQuasicoherent_unitAlgebra (X : Scheme.{u}) :
    AlgebraSheaf.IsQuasicoherent (X := X) (Under.mk (𝟙 X.sheaf)) :=
  inferInstanceAs ((SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent)

end DCAG.SectionEpiAffine
