/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsFromAKFlatSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsViaAKInjectiveModel
public import Preliminaries.CohomologyOnSites.InternalHom.KFlatIntoKInjectiveIsKInjective
import Preliminaries.Tags.StacksAttribute

/-!
# Derived sections of the derived internal Hom out of a K-flat complex

Let `(C, O)` be a ringed site, `A` a K-flat and `I` a K-injective complex of `O`-modules. Then
`H⁰(U, RSheafHom(A, I)) ≅ Hom_{D(O_U)}(A|_U, I|_U)` for `U ∈ C`, and
`H⁰(C, RSheafHom(A, I)) ≅ Hom_{D(O)}(A, I)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomSectionsEquivOfKFlat`,
  `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquivOfKFlat`: the two isomorphisms.

## References

* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A96](https://stacks.math.columbia.edu/tag/0A96)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `H⁰(U, RSheafHom(A, I)) ≅ Hom(A|_U, I|_U)` for `A` K-flat and `I` K-injective.
-/
def derivedSheafHomSectionsEquivOfKFlat (U : X.C)
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [I.IsKInjective] :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).obj
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
            (DerivedCategory.Q.obj I))) : Type u) ≃+
      (DerivedCategory.Q.obj (restrictComplex X A U) ⟶
        DerivedCategory.Q.obj (restrictComplex X I U)) :=
  have := isKInjective_sheafHomComplex_of_isKFlat X A I hA
  derivedSheafHomSectionsEquivOfKInjectiveHom X U A I

/-- The isomorphism `H⁰(C, RSheafHom(A, I)) ≅ Hom(A, I)` for `A` K-flat and `I` K-injective. -/
def derivedSheafHomGlobalSectionsEquivOfKFlat
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [I.IsKInjective] :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections X).obj
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
            (DerivedCategory.Q.obj I))) : Type u) ≃+
      (DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj I) :=
  have := isKInjective_sheafHomComplex_of_isKFlat X A I hA
  derivedSheafHomGlobalSectionsEquivOfKInjectiveHom X A I

end AlgebraicGeometry.RingedSite

end
