/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/SingleObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend

/-!
# The unbounded right derived functor on an object in one degree

Let `F : A ⥤ B` be an additive functor between abelian categories, where `A` has enough injectives
and K-injective resolutions, and let `RF : D(A) ⥤ D(B)` be a right derived functor of `F`. If the
object `M` of `A` stands in degree `a`, then `H^m(RF(M[-a]))` is `R^{m - a} F(M)`, the classical
right derived functor.

## Main definitions

* `DCAG.DerivedFunctor.homologyTotalRightDerivedSingleIso`: the isomorphism `H^n(RF(M)) ≅ R^n F(M)`.
* `DCAG.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso`: the isomorphism
  `H^m(RF(M[-a])) ≅ R^{m - a} F(M)`.
* `DCAG.DerivedFunctor.homologyTotalRightDerivedSingleSelfIso`: the isomorphism
  `H^a(RF(M[-a])) ≅ F(M)`, for a left exact functor `F`.

## References

* [Stacks Project, Tag 015A](https://stacks.math.columbia.edu/tag/015A)
* [Stacks Project, Tag 05TD](https://stacks.math.columbia.edu/tag/05TD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctor

universe v u vB uB wG wD wE


variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
  [HasDerivedCategory.{wD} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wE} B]

/-- The isomorphism `H^n(RF(M)) ≅ R^n F(M)`, for an object `M` of `A` in degree `0`. -/
def homologyTotalRightDerivedSingleIso (F : A ⥤ B) [F.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (M : A) (n : ℕ) :
    (DerivedCategory.homologyFunctor B (n : ℤ)).obj
        (RF.obj ((DerivedCategory.singleFunctor A 0).obj M)) ≅
      (F.rightDerived n).obj M := by
  let I := injectiveResolution M
  let K := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I.cochainComplex
  have hI : I.cochainComplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective I.cochainComplex 0
  have : IsIso (α.app K) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
        DerivedCategory.Qh RF α I.cochainComplex hI
  let e : (DerivedCategory.singleFunctor A 0).obj M ≅ DerivedCategory.Qh.obj K :=
    (DerivedCategory.singleFunctorIsoCompQ A 0).app M ≪≫
      asIso (DerivedCategory.Q.map I.ι') ≪≫
      ((DerivedCategory.quotientCompQhIso A).app I.cochainComplex).symm
  let e' : RF.obj ((DerivedCategory.singleFunctor A 0).obj M) ≅
      DerivedCategory.Q.obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex) :=
    RF.mapIso e ≪≫ (asIso (α.app K)).symm ≪≫
      DerivedCategory.Qh.mapIso
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I.cochainComplex) ≪≫
      (DerivedCategory.quotientCompQhIso B).app _
  exact (DerivedCategory.homologyFunctor B (n : ℤ)).mapIso e' ≪≫
    (DerivedCategory.homologyFunctorFactors B (n : ℤ)).app _ ≪≫
    (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)).mapIso
      (DCAG.DerivedIndexing.mapExtendIsoSymm F ComplexShape.embeddingUpNat I.cocomplex) ≪≫
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (by rfl) ≪≫
    (I.isoRightDerivedObj F n).symm

/-- The isomorphism `H^m(RF(M[-a])) ≅ R^n F(M)`, for an object `M` of `A` in degree `a` and
`n = m - a`. -/
def homologyTotalRightDerivedSingleShiftIso (F : A ⥤ B) [F.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (M : A) (a m : ℤ) (n : ℕ) (hn : m - a = n) :
    (DerivedCategory.homologyFunctor B m).obj
        (RF.obj ((DerivedCategory.singleFunctor A a).obj M)) ≅
      (F.rightDerived n).obj M := by
  letI := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  let e : (DerivedCategory.singleFunctor A a).obj M ≅
      ((DerivedCategory.singleFunctor A 0).obj M)⟦-a⟧ :=
    ((DerivedCategory.singleFunctors A).shiftIso (-a) a 0 (by lia)).symm.app M
  exact (DerivedCategory.homologyFunctor B m).mapIso
      (RF.mapIso e ≪≫ (RF.commShiftIso (-a)).app _) ≪≫
    ((DerivedCategory.homologyFunctor B 0).shiftIso (-a) m (n : ℤ) (by lia)).app _ ≪≫
    homologyTotalRightDerivedSingleIso F RF α hres M n

/-- If `R^p F(M) = 0` for all `p > 0`, then `H^m(RF(M[-a])) = 0` for `m > a`. -/
lemma isZero_homologyTotalRightDerived_single_of_rightDerived_isZero (F : A ⥤ B) [F.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (M : A) (hM : ∀ p : ℕ, 0 < p → IsZero ((F.rightDerived p).obj M))
    (a m : ℤ) (ham : a < m) :
    IsZero ((DerivedCategory.homologyFunctor B m).obj
      (RF.obj ((DerivedCategory.singleFunctor A a).obj M))) :=
  IsZero.of_iso (hM (m - a).toNat (by lia))
    (homologyTotalRightDerivedSingleShiftIso F RF α hres M a m (m - a).toNat (by lia))

/-- The isomorphism `H^a(RF(M[-a])) ≅ F(M)`, for a left exact functor `F`. -/
def homologyTotalRightDerivedSingleSelfIso (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (M : A) (a : ℤ) :
    (DerivedCategory.homologyFunctor B a).obj
        (RF.obj ((DerivedCategory.singleFunctor A a).obj M)) ≅ F.obj M :=
  homologyTotalRightDerivedSingleShiftIso F RF α hres M a a 0 (by lia) ≪≫
    F.rightDerivedZeroIsoSelf.app M

end DCAG.DerivedFunctor

end
