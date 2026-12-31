/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/SectionsKInjectiveNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.DerivedGlobalSectionsOfModules
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplex

/-!
# The isomorphism between sections and derived sections of a K-injective complex is natural

Let `(C, O)` be a ringed site and `U` an object of `C`. For K-injective complexes `I` of
`O`-modules, the isomorphism `Γ(U, I) ≅ RΓ(U, I)` is natural in `I`.

## Main results

* `DCAG.Cohomology.ModuleSections.sectionsKInjectiveIso_naturality`: this statement.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace DCAG.Cohomology.ModuleSections

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- For a morphism `φ : I ⟶ J` of K-injective complexes of sheaves of modules, the isomorphisms
`Γ(U, I) ≅ RΓ(U, I)` and `Γ(U, J) ≅ RΓ(U, J)` are compatible with `φ`. -/
theorem sectionsKInjectiveIso_naturality (U : X.C)
    (I J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [I.IsKInjective] [J.IsKInjective]
    (φ : I ⟶ J) :
    DerivedCategory.Q.map (RingedSite.sectionComplexMap X U φ) ≫
        (sectionsKInjectiveIso X U J).hom =
      (sectionsKInjectiveIso X U I).hom ≫
        (Localization.derivedSectionsOverObject X U).map (DerivedCategory.Q.map φ) :=
  rightDerivedObjIso_naturality _ _ _ _ _ _ φ

end DCAG.Cohomology.ModuleSections

end
