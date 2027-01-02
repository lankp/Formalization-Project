/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure

/-!
# The derived functors of modules on schemes

For a morphism $f : X \to Y$ of schemes, the derived pullback $\mathbf Lf^*$ and the derived direct
image $\mathbf Rf_*$ on the derived categories of all modules, and the derived tensor product
$- \otimes^{\mathbf L} -$ on that of $X$, with their compatibilities with the shifts.  They are the
functors of the ringed spaces of $X$ and $Y$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedPullback`: $\mathbf Lf^*$.
* `AlgebraicGeometry.Scheme.Modules.derivedPushforward`: $\mathbf Rf_*$.
* `AlgebraicGeometry.Scheme.Modules.derivedTensor`: $K \mapsto (L \mapsto K \otimes^{\mathbf L} L)$.

## References

* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 06YH](https://stacks.math.columbia.edu/tag/06YH)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 100000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}}

/-- The derived pullback $\mathbf Lf^* : D(\mathcal O_Y) \to D(\mathcal O_X)$ along a morphism
$f : X \to Y$ of schemes ([Stacks, Tag 079W]).  An abbreviation, so that the results on ringed
spaces apply. -/
abbrev derivedPullback (f : X ⟶ Y) : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom

/-- The derived direct image $\mathbf Rf_* : D(\mathcal O_X) \to D(\mathcal O_Y)$ along a morphism
$f : X \to Y$ of schemes ([Stacks, Tag 079W]).  An abbreviation, so that the results on ringed
spaces apply. -/
abbrev derivedPushforward (f : X ⟶ Y) : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom

/-- The derived tensor product on $D(\mathcal O_X)$ for a scheme $X$ ([Stacks, Tag 06YH]): its value
at $K$ and then $L$ is $K \otimes^{\mathbf L} L$, and `(derivedTensor X).flip.obj L` is the functor
$- \otimes^{\mathbf L} L$.  An abbreviation, so that the results on ringed sites apply. -/
abbrev derivedTensor (X : Scheme.{u}) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.toRingedSpace.sheaf

/-- $\mathbf Lf^*$ commutes with the shifts, as a left derived functor ([Stacks, Tag 06YJ]). -/
instance instCommShiftDerivedPullback (f : X ⟶ Y) : (derivedPullback f).CommShift ℤ :=
  DCAG.Cohomology.KFlatDerivedPullback.instCommShiftDerivedPullback (f := f.toLRSHom.toShHom)

/-- $\mathbf Lf^*$ is exact ([Stacks, Tag 06YJ]). -/
instance isTriangulated_derivedPullback (f : X ⟶ Y) : (derivedPullback f).IsTriangulated :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated (f := f.toLRSHom.toShHom)

/-- $\mathbf Rf_*$ commutes with the shifts, as a right derived functor. -/
instance instCommShiftDerivedPushforward (f : X ⟶ Y) : (derivedPushforward f).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit f.toLRSHom.toShHom)
    (HomotopyCategory.quasiIso
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (ComplexShape.up ℤ)) ℤ

/-- The derived tensor product commutes with the shifts in both variables ([Stacks, Tag 06YU]). -/
instance instCommShift₂DerivedTensor (X : Scheme.{u}) : (derivedTensor X).CommShift₂Int :=
  (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.toRingedSpace.sheaf).commShift₂

/-- $- \otimes^{\mathbf L} L$ commutes with the shifts ([Stacks, Tag 06YU]). -/
instance instCommShiftDerivedTensorFlipObj (L : DerivedCategory X.Modules) :
    ((derivedTensor X).flip.obj L).CommShift ℤ :=
  (instCommShift₂DerivedTensor X).commShiftFlipObj L

/-- $- \otimes^{\mathbf L} L$ is exact ([Stacks, Tag 06YU]). -/
instance isTriangulated_derivedTensor_flip_obj (L : DerivedCategory X.Modules) :
    ((derivedTensor X).flip.obj L).IsTriangulated :=
  (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    X.toRingedSpace.sheaf).exact_left L

end AlgebraicGeometry.Scheme.Modules
