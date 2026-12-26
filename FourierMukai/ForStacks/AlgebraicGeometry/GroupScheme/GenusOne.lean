/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.SmoothCurveDifferentials
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Differentials
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyEquivalentDefinitions
public import StacksFrontier.AlgebraicGeometry.PicardUFD.Affine
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection

/-!
# One-dimensional abelian varieties have genus one

Let `A` be an abelian variety of dimension one over a field `k`. The sheaf of differentials of a
group scheme is the inverse image of its restriction to the unit section, and an invertible module
on `Spec k` is trivial; so `Ω_{A/k} ≅ 𝒪_A`. As `dim_k H⁰(A, Ω_{A/k})` is the genus of `A`, the
genus is `dim_k H⁰(A, 𝒪_A) = 1`.

## Main results

* `AlgebraicGeometry.nonempty_relativeDifferentials_iso_unit_of_isAbelianVariety`: the sheaf of
  differentials of a one-dimensional abelian variety is trivial.
* `AlgebraicGeometry.genus_eq_one_of_isAbelianVariety`: its genus is one.

## References

* [Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I)
* [Stacks Project, Tag 0BY8](https://stacks.math.columbia.edu/tag/0BY8)

## Tags

abelian variety, elliptic curve, genus, invariant differential
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety k A]

/-- An abelian variety of dimension one is a curve. -/
theorem isCurve_of_isAbelianVariety (hA : topologicalKrullDim A.left = 1) : IsCurve k A.hom :=
  (isCurve_iff k A.hom).2 ⟨inferInstance, hA⟩

/-- **The sheaf of differentials of a one-dimensional abelian variety is trivial**: by AxiomMath's
`GroupSchemeDifferentials.relativeDifferentialsIsoPullbackIdentity` (Stacks, Tag 047I) it is the
inverse image of an invertible module on `Spec k`. -/
theorem nonempty_relativeDifferentials_iso_unit_of_isAbelianVariety
    (hA : topologicalKrullDim A.left = 1) :
    Nonempty (Scheme.Hom.relativeDifferentials A.hom ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
  have : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  have := isCurve_of_isAbelianVariety A hA
  have := smooth_of_isAbelianVariety k A
  have := smoothOfRelativeDimension_one_of_isCurve k A.hom
  have := Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials A.hom
  have hΩ : SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentials A.hom) :=
    Stacks.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one A.left.toRingedSpace _
  let e := GroupSchemeDifferentials.identity A.hom
  have : Stacks.SheafOfModules.IsInvertible (Spec (.of k)).presheaf
      (structureSheafRing (Spec (.of k)).toRingedSpace).property
      ((Scheme.Modules.pullback e).obj (Scheme.Hom.relativeDifferentials A.hom)) :=
    isInvertible_pullbackObj e _
  obtain ⟨i⟩ := Stacks.PicardUFD.isTrivial_of_isInvertible_spec k
    ((Scheme.Modules.pullback e).obj (Scheme.Hom.relativeDifferentials A.hom))
  exact ⟨GroupSchemeDifferentials.relativeDifferentialsIsoPullbackIdentity A.hom ≪≫
    (Scheme.Modules.pullback A.hom).mapIso i ≪≫
    Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso A.hom⟩

/-- **A one-dimensional abelian variety has genus one**: `dim_k H⁰(A, Ω_{A/k})` is the genus
(AxiomMath's `finrank_cohomologyOverField_zero_relativeDifferentials_eq_genus`, Stacks, Tag 0BY8),
and `Ω_{A/k} ≅ 𝒪_A`. -/
theorem genus_eq_one_of_isAbelianVariety (hA : topologicalKrullDim A.left = 1) :
    genus A.hom = 1 := by
  have := isCurve_of_isAbelianVariety A hA
  have := smooth_of_isAbelianVariety k A
  have := isIso_globalSections_of_geometricallyIntegral k A.hom
  obtain ⟨i⟩ := nonempty_relativeDifferentials_iso_unit_of_isAbelianVariety A hA
  rw [← finrank_cohomologyOverField_zero_relativeDifferentials_eq_genus A.hom,
    finrank_cohomologyOverField_eq_of_iso k A.hom i 0, finrank_cohomologyOverField_unit_zero_eq_one]

end AlgebraicGeometry
