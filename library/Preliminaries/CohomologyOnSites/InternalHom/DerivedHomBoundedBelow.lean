/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution

/-!
# The derived internal Hom of bounded objects

Let `(C, O)` be a ringed site. If `H^i(K) = 0` for `i > d` and `H^i(L) = 0` for `i < b`, then
`H^i(RSheafHom(K, L)) = 0` for `i < b - d`.

## Main results

* `AlgebraicGeometry.RingedSite.isGE_derivedSheafHom`: this statement.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- If `H^i(K) = 0` for `i > d` and `H^i(L) = 0` for `i < b`, then `H^i(RSheafHom(K, L)) = 0` for
`i < b - d`. -/
theorem isGE_derivedSheafHom (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (d b : ℤ) (hK : K.IsLE d) (hL : L.IsGE b) :
    (((derivedSheafHomBifunctor X).obj (op K)).obj L).IsGE (b - d) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := K.exists_iso_Q_obj_of_isLE d
  obtain ⟨C, hC, ⟨eC⟩⟩ := L.exists_iso_Q_obj_of_isGE b
  obtain ⟨J, -, hJ⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE b C
  have := CochainComplex.isKInjective_of_injective J.cocomplex b
  have := isStrictlyGE_sheafHomComplex X P J.cocomplex d b
  exact DerivedCategory.TStructure.t.isGE_of_iso
    (((derivedSheafHomBifunctor X).mapIso eP.symm.op).app L ≪≫
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj P))).mapIso
        (eC ≪≫ asIso (DerivedCategory.Q.map J.ι)) ≪≫
      derivedSheafHomComparison X P J.cocomplex).symm (b - d)

end AlgebraicGeometry.RingedSite

end
