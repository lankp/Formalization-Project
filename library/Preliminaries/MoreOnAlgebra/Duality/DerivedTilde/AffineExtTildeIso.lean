/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineExtTildeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.Categories.IsoNaturality
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.Sites.Cohomology.StrictlyPerfect.BoundedAboveHomComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.TensorBifunctorCompare
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel

/-!
# The cohomology of derived Hom is `Ext`

Let `R` be a commutative ring and `K` and `L` objects of `D(R)`. Then
`Hⁿ(RHom_R(K, L)) = Ext^n_R(K, L)`. Derived Hom is here that of `derivedHomAdjunction`; it agrees
with that of `derivedHomAdjunctionOverRing`.

## Main definitions

* `DCAG.DerivedHom.derivedHomAdjunctionHomObjCompare`: the isomorphism of the two objects
  `RHom_R(K, L)`.
* `AlgebraicGeometry.AffineExt.extLinearEquivHomologyDerivedHom`: the linear isomorphism of the
  cohomology with `Ext`.

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

/-- The derived Hom of `derivedHomAdjunction` and that of `derivedHomAdjunctionOverRing` are
isomorphic at every pair of objects. -/
def derivedHomAdjunctionHomObjCompare (A : Type u) [CommRing A]
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    (derivedHomAdjunction (R := A)).hom.obj (Opposite.op K, L) ≅
      (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.obj (Opposite.op K, L) :=
  Yoneda.ext _ _
    (fun {Z} f ↦ ((derivedHomAdjunctionOverRing.{u, u, u + 1} A).homEquiv Z K L).symm
      (((Dualizing.derivedHomAdjunctionTensorNatIsoCompare.{u} A).app (Z, K)).inv ≫
        (derivedHomAdjunction (R := A)).homEquiv Z K L f))
    (fun {Z} g ↦ ((derivedHomAdjunction (R := A)).homEquiv Z K L).symm
      (((Dualizing.derivedHomAdjunctionTensorNatIsoCompare.{u} A).app (Z, K)).hom ≫
        (derivedHomAdjunctionOverRing.{u, u, u + 1} A).homEquiv Z K L g))
    (fun {_} f ↦ by
      rw [AddEquiv.apply_symm_apply, Iso.hom_inv_id_assoc, AddEquiv.symm_apply_apply])
    (fun {_} g ↦ by
      rw [AddEquiv.apply_symm_apply, Iso.inv_hom_id_assoc, AddEquiv.symm_apply_apply])
    (fun {Z Z'} f g ↦ by
      refine ((derivedHomAdjunctionOverRing.{u, u, u + 1} A).homEquiv Z' K L).injective ?_
      rw [AddEquiv.apply_symm_apply,
        (derivedHomAdjunctionOverRing.{u, u, u + 1} A).homEquiv_naturality_left f,
        AddEquiv.apply_symm_apply, (derivedHomAdjunction (R := A)).homEquiv_naturality_left f,
        Iso.app_inv, Iso.app_inv, ← Category.assoc, ← Category.assoc,
        (Dualizing.derivedHomAdjunctionTensorNatIsoCompare.{u} A).inv.naturality])

end DCAG.DerivedHom

namespace AlgebraicGeometry.AffineExt

attribute [local instance] HasDerivedCategory.standard

/-- The `n`-th cohomology of `RHom_R(K, L)` is `Ext^n_R(K, L)`. -/
def extLinearEquivHomologyDerivedHom (R : CommRingCat.{u})
    (K L : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj (Opposite.op K, L)) :
          Type u) ≃ₗ[R] CategoryTheory.DerivedCategory.Ext K L n :=
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso
        (DCAG.DerivedHom.derivedHomAdjunctionHomObjCompare R K L)).toLinearEquiv.trans
    ((((DCAG.DerivedHom.ExtComparison.extCohomologyComparisonIso.{u, u} R L n).app
      (Opposite.op K)).toLinearEquiv.trans ULift.moduleEquiv).symm)

end AlgebraicGeometry.AffineExt
