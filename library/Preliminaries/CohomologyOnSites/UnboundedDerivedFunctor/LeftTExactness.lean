/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/LeftTExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution

/-!
# The unbounded right derived functor of an additive functor

Let `F : A ⥤ B` be an additive functor from a Grothendieck abelian category to an abelian category.
Its unbounded right derived functor `RF : D(A) ⥤ D(B)` is computed by K-injective complexes, depends
on `F` only up to isomorphism, and takes `D^{≥ n}(A)` to `D^{≥ n}(B)`.

## Main definitions

* `DCAG.DerivedFunctor.totalRightDerived`: the functor `RF`.
* `DCAG.DerivedFunctor.totalRightDerivedIsoOfIso`: the isomorphism `RF ≅ RG` that an isomorphism
  `F ≅ G` induces.

## Main results

* `DCAG.DerivedFunctor.isIso_totalRightDerivedUnit_app_of_isKInjective`: `RF` is computed by
  K-injective complexes.
* `DCAG.DerivedFunctor.isGE_totalRightDerived_obj`: `RF` is left t-exact.
* `DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj`: the same in terms of cohomology.

## References

* [Stacks Project, Tag 013K](https://stacks.math.columbia.edu/tag/013K)
* [Stacks Project, Tag 05TD](https://stacks.math.columbia.edu/tag/05TD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctor

universe v u vB uB wG wD wE

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [EnoughInjectives A] [HasDerivedCategory.{wD} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wE} B]

/-- The functor `K(A) ⥤ D(B)` that `F` induces. Its right derived functor is `RF`. -/
abbrev homotopyMap (F : A ⥤ B) [F.Additive] :
    HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory B :=
  F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The unbounded right derived functor `RF : D(A) ⥤ D(B)` of an additive functor `F : A ⥤ B` from a
Grothendieck abelian category. -/
@[sga "4½ Etat_0 4.2.3" "(a), right-derived case"]
abbrev totalRightDerived (F : A ⥤ B) [F.Additive] :
    DerivedCategory A ⥤ DerivedCategory B :=
  (homotopyMap F).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

omit [EnoughInjectives A] in
/-- The isomorphism `RF ≅ RG` that an isomorphism `F ≅ G` of additive functors induces. -/
def totalRightDerivedIsoOfIso (F : A ⥤ B) [F.Additive] {G : A ⥤ B} [G.Additive] (e : F ≅ G) :
    totalRightDerived F ≅ totalRightDerived G :=
  Functor.rightDerivedNatIso _ _
    ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    ((homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (DCAG.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ))
      DerivedCategory.Qh)

omit [IsGrothendieckAbelian.{wG} A] [EnoughInjectives A] [HasDerivedCategory.{wD} A]
  [HasDerivedCategory.{wE} B] in
/-- If the complex `X` vanishes in degrees `< n`, then so does the complex `F(X)`. -/
lemma isStrictlyGE_mapHomologicalComplex (F : A ⥤ B) [F.Additive]
    (X : CochainComplex A ℤ) (n : ℤ) [X.IsStrictlyGE n] :
    CochainComplex.IsStrictlyGE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact F.map_isZero (X.isZero_of_isStrictlyGE n i hi)

omit [EnoughInjectives A] in
/-- If `I` is a K-injective complex, then the unit `F(I) ⟶ RF(I)` is an isomorphism. -/
lemma isIso_totalRightDerivedUnit_app_of_isKInjective (F : A ⥤ B) [F.Additive]
    (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso (((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))).app
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
  DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective (homotopyMap F)
    (totalRightDerived F)
    ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) I

/-- The unbounded right derived functor of an additive functor is left t-exact: if `L` has no
cohomology in degrees `< n`, then neither has `RF(L)`. -/
theorem isGE_totalRightDerived_obj (F : A ⥤ B) [F.Additive]
    (L : DerivedCategory A) (n : ℤ) [L.IsGE n] :
    ((totalRightDerived F).obj L).IsGE n := by
  let X := DerivedCategory.Q.objPreimage L
  let eX : DerivedCategory.Q.obj X ≅ L := DerivedCategory.Q.objObjPreimageIso L
  have : X.IsGE n := (DerivedCategory.isGE_Q_obj_iff X n).1
    (DerivedCategory.TStructure.t.isGE_of_iso eX.symm n)
  obtain ⟨R, -, _⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE n X
  have := R.injective
  have := CochainComplex.isKInjective_of_injective R.cocomplex n
  have := R.quasiIso
  have := isIso_totalRightDerivedUnit_app_of_isKInjective F R.cocomplex
  let e : (totalRightDerived F).obj L ≅ DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cocomplex) :=
    (totalRightDerived F).mapIso (eX.symm ≪≫ asIso (DerivedCategory.Q.map R.ι) ≪≫
        ((DerivedCategory.quotientCompQhIso A).app R.cocomplex).symm) ≪≫
      (asIso (((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj R.cocomplex))).symm ≪≫
      DerivedCategory.Qh.mapIso
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app R.cocomplex) ≪≫
      (DerivedCategory.quotientCompQhIso B).app _
  have := isStrictlyGE_mapHomologicalComplex F R.cocomplex n
  have := (DerivedCategory.isGE_Q_obj_iff
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cocomplex) n).2 inferInstance
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm n

/-- If `L` has no cohomology in degrees `< n`, then `H^q(RF(L)) = 0` for `q < n`. -/
theorem isZero_homology_totalRightDerived_obj (F : A ⥤ B) [F.Additive]
    (L : DerivedCategory A) (n : ℤ) [L.IsGE n] (q : ℤ) (hq : q < n) :
    IsZero ((DerivedCategory.homologyFunctor B q).obj ((totalRightDerived F).obj L)) :=
  have := isGE_totalRightDerived_obj F L n
  DerivedCategory.isZero_of_isGE _ n q hq

end DCAG.DerivedFunctor

end
