/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHom
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of the global derived Hom

Let `(C, O)` be a ringed site and `K`, `L` objects of `D(O)`. This file constructs the isomorphism

`Hⁿ(RHom(K, L)) ≅ Hom(K, L[n])`.

## Main definitions

* `AlgebraicGeometry.RingedSite.globalDerivedHomDegreeEquiv`: this isomorphism for the complex of
  abelian groups `RHom(K, L)`.
* `AlgebraicGeometry.RingedSite.globalDerivedHomModulesDegreeEquiv`: the same for the complex of
  `Γ(C, O)`-modules `RHom(K, L)`.

## References

* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.Cohomology.ModuleSections DCAG.SheafOfModules.Tensor Opposite

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u}) (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))

/-- The isomorphism `Hⁿ(RHom(K, L)) ≅ Hom(K, L[n])`. -/
@[stacks 0B6E "the degree-n cohomology of RHom_O(K, L) is Hom_{D(O)}(K, L[n])",
  stacks 08JA "global sections in every degree, via the translation in the covariant variable"]
def globalDerivedHomDegreeEquiv (n : ℤ) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
        (((globalDerivedHom X).obj (op K)).obj L) : Type u) ≃+ (K ⟶ L⟦n⟧) :=
  ((((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).isoShift n).app
          ((derivedModuleGlobalSections X).obj
            (((derivedSheafHomBifunctor X).obj (op K)).obj
              L))).symm.addCommGroupIsoToAddEquiv).trans
    ((((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
          ((((derivedModuleGlobalSections X).commShiftIso n).app
                (((derivedSheafHomBifunctor X).obj (op K)).obj L)).symm ≪≫
            (derivedModuleGlobalSections X).mapIso
              (derivedSheafHomTargetShiftIso X K L n).symm)).addCommGroupIsoToAddEquiv).trans
      (derivedSheafHomGlobalSectionsEquiv X K (L⟦n⟧)))

/-- The isomorphism `Hⁿ(RHom(K, L)) ≅ Hom(K, L[n])` for the complex of `Γ(C, O)`-modules
`RHom(K, L)`. -/
@[stacks 0B6E "the degree-n cohomology of RHom_O(K, L) in D(Γ(C, O)) is Hom_{D(O)}(K, L[n])"]
def globalDerivedHomModulesDegreeEquiv (n : ℤ) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
        ((underlyingDerivedGroup X).obj
          (((globalDerivedHomModules X).obj (op K)).obj L)) : Type u) ≃+ (K ⟶ L⟦n⟧) :=
  (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).mapIso
      (globalDerivedHomForgetApp X K L)).addCommGroupIsoToAddEquiv).trans
    (globalDerivedHomDegreeEquiv X K L n)

end AlgebraicGeometry.RingedSite

end
