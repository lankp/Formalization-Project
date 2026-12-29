/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedPushforwardGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardEtaleBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangePasting
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardAffineConservative
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Shift.Adjunction
import Preliminaries.Tags.StacksAttribute

/-!
# Conservativity of `Rf_*` on `D_QCoh` and pulled back generators

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces and `E` a
generator of `D_QCoh(𝒪_Y)`. The following are equivalent (Stacks 0E4R): (1) for `K` in
`D_QCoh(𝒪_X)`, `Rf_*K = 0` if and only if `K = 0`; (2) `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`
reflects isomorphisms; (3) `Lf^*E` is a generator of `D_QCoh(𝒪_X)`. These conditions hold if `f`
is affine or an open immersion, and are stable under composition.

## Main results

* `AlgebraicGeometry.Space.isZero_quasicoherentDerivedPushforward_obj_iff_of_isAffineHom`

## References

* [Stacks Project, Tag 0E4R](https://stacks.math.columbia.edu/tag/0E4R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y Z : AlgebraicSpaces B S hS}

/-- An object of `D_QCoh(𝒪_X)` is zero if and only if its underlying object of `D(𝒪_X)` is. -/
theorem isZero_quasicoherentDerivedCategory_iff
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsZero K ↔ IsZero K.obj :=
  ⟨fun h => (ObjectProperty.ι _).map_isZero h,
    fun h => IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) K h⟩

/-- **Stacks 0E4R, the case of an affine morphism.** For `f` affine, `Rf_*K = 0` if and only if
`K = 0`, for `K` in `D_QCoh(𝒪_X)`. -/
@[stacks 0E4R "the conditions hold if f is affine"]
theorem isZero_quasicoherentDerivedPushforward_obj_iff_of_isAffineHom (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hf : IsAffineHom B S hS f.hom) (K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsZero ((quasicoherentDerivedPushforward B S hS f hfqc hfqs).obj K) ↔ IsZero K := by
  refine ⟨fun h => ?_, Functor.map_isZero _⟩
  rw [isZero_quasicoherentDerivedCategory_iff] at h ⊢
  exact isZero_of_isZero_derivedModulePushforward_of_isAffineHom B S hS f hf K.obj K.property h

end AlgebraicGeometry.Space

end
