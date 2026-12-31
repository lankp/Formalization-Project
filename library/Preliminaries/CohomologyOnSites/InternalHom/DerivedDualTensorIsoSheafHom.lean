/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedDualTensorIsoSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCompositionPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOnSites.Perfect.DualTensorSheafHom

/-!
# Derived internal Hom out of a perfect object and the derived dual

Let `(C, O)` be a ringed site and `K`, `M ∈ D(O)` with `K` perfect. Then
`K^∨ ⊗ᴸ M ≅ RSheafHom(K, M)`. So `Hom(K, M) = 0` if `H⁰(C, K^∨ ⊗ᴸ M) = 0`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedDualTensorIsoSheafHom`: the isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.subsingleton_hom_of_isZero_homology_derivedTensorDual`: the
  vanishing.

## References

* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections (derivedModuleGlobalSections)
open DCAG.SheafOfModules.Tensor

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

/-- The isomorphism `K^∨ ⊗ᴸ M ≅ RSheafHom(K, M)` for a perfect `K`. -/
def derivedDualTensorIsoSheafHom (K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (hK : X.IsPerfect K) :
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.O).obj
        (derivedDual X K)).obj M ≅ ((derivedSheafHomBifunctor X).obj (op K)).obj M :=
  DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingIso X
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.O)
      (derivedDual X K) M ≪≫
    (derivedTensorObjIso X M (derivedDual X K)).symm ≪≫
      derivedDualTensorSheafHomIso X K M hK

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- If `K` is perfect and `H⁰(C, K^∨ ⊗ᴸ M) = 0`, then `Hom(K, M) = 0`. -/
theorem subsingleton_hom_of_isZero_homology_derivedTensorDual
    (K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (hK : X.IsPerfect K)
    (h : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.O).obj
          (derivedDual X K)).obj M)))) :
    Subsingleton (K ⟶ M) := by
  have h' : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj M))) :=
    h.of_iso (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
      ((derivedModuleGlobalSections X).mapIso
        (derivedDualTensorIsoSheafHom X K M hK))).symm)
  have : Subsingleton
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections X).obj
          (((derivedSheafHomBifunctor X).obj (op K)).obj M)) : Type u) :=
    AddCommGrpCat.subsingleton_of_isZero h'
  exact (derivedSheafHomGlobalSectionsEquiv X K M).toEquiv.symm.subsingleton

end AlgebraicGeometry.RingedSite

end
