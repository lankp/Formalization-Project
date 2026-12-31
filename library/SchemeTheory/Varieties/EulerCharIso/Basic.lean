/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Curve.Degree
import Preliminaries.DerivedCategories.RightDerivedBiprod

/-!
# Invariance of cohomology, the Euler characteristic and the degree under isomorphism

Isomorphic modules on a scheme over a field have isomorphic cohomology. Hence the Euler
characteristic of a coherent sheaf on a proper scheme, and the degree of a finite locally free sheaf
on a proper scheme of dimension at most one, depend only on the isomorphism class of the sheaf.

## Main definitions

* `AlgebraicGeometry.cohomologyOverFieldFunctor`: cohomology in degree `n` over `k`, as a functor
  from modules on `X` to `k`-vector spaces.
* `AlgebraicGeometry.cohomologyOverFieldIso`: the isomorphism `Hⁿ(X, ℱ) ≅ Hⁿ(X, 𝒢)` induced by an
  isomorphism `ℱ ≅ 𝒢`.

## Main results

* `AlgebraicGeometry.isZero_cohomologyOverField_of_isZero`: the cohomology of a zero module is
  zero.
* `AlgebraicGeometry.eulerCharacteristic_eq_of_iso`: isomorphic coherent sheaves have the same Euler
  characteristic.
* `AlgebraicGeometry.curveDegree_eq_of_iso`: isomorphic finite locally free sheaves have the same
  degree.
* `AlgebraicGeometry.invertibleCurveDegree_eq_of_iso`: isomorphic invertible sheaves have the same
  degree.

## References

* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The cohomology in degree `n` of modules on a scheme over `k`, as a functor to `k`-vector spaces.
Its value at `ℱ` is `AlgebraicGeometry.cohomologyOverField k f ℱ n`. -/
def cohomologyOverFieldFunctor (n : ℕ) : X.Modules ⥤ ModuleCat.{u} k :=
  (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n ⋙
    ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom

/-- The isomorphism `Hⁿ(X, ℱ) ≅ Hⁿ(X, 𝒢)` of `k`-vector spaces induced by an isomorphism `ℱ ≅ 𝒢` of
modules on a scheme over `k`. -/
def cohomologyOverFieldIso {F G : X.Modules} (e : F ≅ G) (n : ℕ) :
    cohomologyOverField k f F n ≅ cohomologyOverField k f G n :=
  (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).mapIso
    (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).mapIso e)

/-- The cohomology of a zero module vanishes in every degree. -/
theorem isZero_cohomologyOverField_of_isZero {G : X.Modules} (hG : IsZero G) (n : ℕ) :
    IsZero (cohomologyOverField k f G n) :=
  (ModuleCat.restrictScalars _).map_isZero (Functor.isZero_rightDerived_obj
    (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))) n hG)

/-- Isomorphic modules have cohomology of the same dimension in every degree. -/
theorem finrank_cohomologyOverField_eq_of_iso {F G : X.Modules} (e : F ≅ G) (n : ℕ) :
    Module.finrank k (cohomologyOverField k f F n) =
      Module.finrank k (cohomologyOverField k f G n) :=
  (cohomologyOverFieldIso k f e n).toLinearEquiv.finrank_eq

/-- Isomorphic coherent sheaves on a proper scheme over a field have the same Euler
characteristic. -/
theorem eulerCharacteristic_eq_of_iso [IsProper f] {F G : X.Modules} [F.IsCoherent]
    [G.IsCoherent] (e : F ≅ G) : eulerCharacteristic k f F = eulerCharacteristic k f G := by
  simp only [eulerCharacteristic_eq_finsum, finrank_cohomologyOverField_eq_of_iso k f e]

/-- Isomorphic finite locally free sheaves of the same constant rank have the same degree. -/
theorem curveDegree_eq_of_iso [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    {E E' : X.Modules} (rank : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E rank]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E' rank] (e : E ≅ E') :
    curveDegree k f hdim E rank = curveDegree k f hdim E' rank := by
  simp only [curveDegree, finrank_cohomologyOverField_eq_of_iso k f e]

/-- Isomorphic invertible sheaves have the same degree. -/
theorem invertibleCurveDegree_eq_of_iso [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    {L L' : X.Modules} [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L'] (e : L ≅ L') :
    invertibleCurveDegree k f hdim L = invertibleCurveDegree k f hdim L' := by
  simp only [invertibleCurveDegree, finrank_cohomologyOverField_eq_of_iso k f e]

end AlgebraicGeometry
