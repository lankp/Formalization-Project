/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSection
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSup

/-!
# Examples: the supremum of a complex in one degree

A nonzero object of an abelian category in degree $n$ has supremum $n$; for a field $k$ this gives
$\operatorname{sup}(k[0]) = 0$.  The structure sheaf of the spectrum of a field has pointwise
supremum $0$ at every point.

## Main results

* `DCAG.Examples.sup_singleFunctor_obj`: the supremum of an object in degree $n$.
* `DCAG.Examples.sup_singleFunctor_field`: $\operatorname{sup}(k[0]) = 0$.
* `DCAG.Examples.supAt_singleFunctor_obj`: the pointwise supremum of a module in degree
  $n$ on a space with one point.
* `DCAG.Examples.supAt_structureSheaf_fieldSpace`: the pointwise supremum of the
  structure sheaf of the spectrum of a field.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definitions 3.1 and 3.6.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe w v u

namespace DCAG.Examples

open _root_.DerivedCategory

/-- The supremum of a nonzero object of an abelian category, placed in degree $n$, is $n$. -/
theorem sup_singleFunctor_obj {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {A : C} (hA : ¬ IsZero A) (n : ℤ) : ((singleFunctor C n).obj A).sup = n :=
  sup_eq_of_isLE n fun h ↦
    hA (h.of_iso ((singleFunctorCompHomologyFunctorIso C n).app A).symm)

/-- For a field $k$, the supremum of $k[0]$ is $0$. -/
theorem sup_singleFunctor_field (k : Type u) [Field k] [HasDerivedCategory.{w} (ModuleCat.{u} k)] :
    ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).sup = 0 :=
  sup_singleFunctor_obj (fun h ↦ not_subsingleton k (ModuleCat.isZero_iff_subsingleton.1 h)) 0

open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- The space of points of the spectrum of a field has one point. -/
theorem subsingleton_pts_fieldSpace : Subsingleton (Pts (AlgebraicSpace.fieldSpace hS hk σ)) :=
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  (schemePointsHomeomorph B S hS (AlgebraicSpace.fieldObject hS hk σ)).toEquiv.subsingleton

/-- On an algebraic space with one point, a nonzero module in degree $n$ has pointwise supremum
$n$. -/
theorem supAt_singleFunctor_obj {X : AlgebraicSpaces B S hS} [Subsingleton (Pts X)]
    {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : ¬ IsZero M) (n : ℤ) (x : Pts X) :
    supAt ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj M) x =
      n := by
  let K : D B S hS X :=
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj M
  have : K.IsLE n := inferInstanceAs (((DerivedCategory.singleFunctor _ n).obj M).IsLE n)
  refine IsGreatest.csSup_eq (s := cohomologyDegrees K x)
    ⟨?_, fun i hi ↦ le_of_mem_cohomologyDegrees hi⟩
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 fun h ↦
    hM (((supportOfSheaf_eq_empty_iff_isZero B S hS X _).1 h).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app M).symm)
  exact Subsingleton.elim y x ▸ hy

/-- The structure sheaf of the spectrum of a field, in degree zero, has pointwise supremum $0$ at
every point.  That it is not zero is AxiomMath's
`AlgebraicGeometry.Space.not_isZero_unit_of_nonempty_points`. -/
theorem supAt_structureSheaf_fieldSpace (x : Pts (AlgebraicSpace.fieldSpace hS hk σ)) :
    supAt
      ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS (AlgebraicSpace.fieldSpace hS hk σ).1
      (AlgebraicSpace.fieldSpace hS hk σ).2) 0).obj
        (SheafOfModules.unit (structureRingSheaf B S hS (AlgebraicSpace.fieldSpace hS hk σ)))) x =
          0 :=
  have := subsingleton_pts_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  supAt_singleFunctor_obj (not_isZero_unit_of_nonempty_points B S hS _ ⟨x⟩) 0 x

end DCAG.Examples
