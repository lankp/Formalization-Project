/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/AffineVanishing/DerivedBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.DerivedCategories.DerivedGlobalSections

/-!
# Lower bounds for the cohomology of a right derived functor

Let `F` be an additive functor on the modules on a scheme `X`, and `RF` a right derived functor of
`F` on `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.isIso_app_isKInjective_of_isRightDerivedFunctor`: `F(I) ⟶ RF(I)` is an
  isomorphism for a K-injective complex `I`.
* `AlgebraicGeometry.isGE_rightDerivedFunctor_obj`: `RF` preserves lower bounds.
* `AlgebraicGeometry.isIso_homologyFunctor_map_rightDerivedFunctor_truncLEι`: the map
  `Hⁱ(RF(τ_{≤ a} E)) ⟶ Hⁱ(RF(E))` is an isomorphism for `i ≤ a`.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry

section Scheme

variable (X : Scheme.{u}) {B : Type*} [Category B] [Abelian B]
  [HasDerivedCategory X.Modules] [HasDerivedCategory B]
  (F : X.Modules ⥤ B) [F.Additive]
  (RF : DerivedCategory X.Modules ⥤ DerivedCategory B)
  (alpha : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor alpha
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]

/-- If `I` is a K-injective complex of `𝒪_X`-modules, then `F(I) ⟶ RF(I)` is an isomorphism. -/
theorem isIso_app_isKInjective_of_isRightDerivedFunctor
    (I : CochainComplex X.Modules ℤ) (hI : I.IsKInjective) :
    IsIso (alpha.app ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (Scheme.Modules.exists_quasiIso_isKInjective X)).2 DerivedCategory.Qh RF alpha I hI

include F alpha in
/-- If `E` has quasi-coherent cohomology and lies in degrees `≥ a`, then so does `RF(E)`. -/
@[stacks 08D4 "part (3), lower bound"]
theorem isGE_rightDerivedFunctor_obj
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (a : ℤ) (hE : E.IsGE a) : (RF.obj E).IsGE a := by
  have _hcoh := hcoh
  exact DCAG.SmallDerivedCategory.isGE_obj_of_isGE F RF alpha
    (isIso_app_isKInjective_of_isRightDerivedFunctor X F RF alpha) E a hE

include F alpha in
/-- If `E` has quasi-coherent cohomology, then `Hⁱ(RF(τ_{≤ a} E)) ⟶ Hⁱ(RF(E))` is an isomorphism for
`i ≤ a`. -/
@[stacks 08D4 "part (1)"]
theorem isIso_homologyFunctor_map_rightDerivedFunctor_truncLEι
    (E : DerivedCategory X.Modules)
    (hE : ∀ j : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map ((DerivedCategory.TStructure.t.truncLEι a).app E))) := by
  have _hE := hE
  let _ := Functor.IsRightDerivedFunctor.commShift RF alpha
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) ℤ
  have := DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF alpha
  exact DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃ _ (RF.map_distinguished _
    (DerivedCategory.TStructure.t.triangleLEGE_distinguished a (a + 1) rfl E)) i (a + 1)
    (DCAG.SmallDerivedCategory.isGE_obj_of_isGE F RF alpha
      (isIso_app_isKInjective_of_isRightDerivedFunctor X F RF alpha)
      ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E) (a + 1) inferInstance) (by lia)

end Scheme

end AlgebraicGeometry

end
