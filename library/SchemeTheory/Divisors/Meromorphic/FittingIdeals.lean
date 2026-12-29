/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/FittingIdeals.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Preliminaries.Tags.StacksAttribute
import SchemeTheory.Divisors.DivisorFlatPullback.Basic
import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
import SchemeTheory.MoreOnMorphisms.FlatLocus

/-!
# Fitting ideal sheaves

The Fitting ideals of the modules of sections of a quasi-coherent module of finite type on a
scheme are compatible with localization, hence assemble into a quasi-coherent ideal sheaf. That
ideal sheaf commutes with arbitrary base change, and for a finitely presented module it is of
finite type.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType`: finite type for a quasi-coherent
  ideal sheaf.

## Implementation notes

The module-theoretic Fitting ideal is the existing `fittingIdeal` for finite modules. On opens
where the sections are not finite the defining family is set to zero; this does not affect
finite-type quasi-coherent modules on affine opens. The affine-open characterization records
that, under the hypotheses of the source, `Scheme.IdealSheafData.ofIdeals` recovers the
prescribed family rather than merely the largest ideal sheaf below it. Integer indexing also
covers the conventional negative Fitting ideals, and the ℕ-indexed version is defined as the
specialization rather than re-derived, so the base-change and finite-type statements apply to
one and the same ideal sheaf. The left-hand side of the base-change result uses
`Scheme.IdealSheafData.comap`, Mathlib's scheme-theoretic inverse-image ideal.

## References

* [Stacks Project, Tag 0C3D](https://stacks.math.columbia.edu/tag/0C3D)
* [Stacks Project, Tag 0C3E](https://stacks.math.columbia.edu/tag/0C3E)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A quasi-coherent ideal sheaf is of finite type when its ideal on every affine
open is finitely generated. -/
def Scheme.IdealSheafData.IsFiniteType {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

end AlgebraicGeometry
