/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence

/-!
# Two representatives of one point

Two representatives `Spec k ⟶ X` and `Spec k' ⟶ X` of one point have a common extension: a field `ℓ`
with morphisms `Spec ℓ ⟶ Spec k` and `Spec ℓ ⟶ Spec k'` over `X`
(`DCAG.AlgebraicSpace.exists_common_representative`). These morphisms are affine and faithfully
flat. They serve to compare the fibres over two representatives of a point ([GL26, Theorem 10.13,
Lemma 12.2]).

## Main results

* `isQuasiAffineHom_fieldMap`: a morphism `Spec ℓ ⟶ Spec k` of field spectra over `X` is
  quasi-affine. It is flat and surjective by `isFlatHom_fieldMap` and `isSurjective_fieldMap`.

## References

* [GL26] Theorem 10.13, Lemma 12.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BT, 09TF.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {X : AlgebraicSpaces B S hS}

/-- A morphism `Spec ℓ ⟶ Spec k` of field spectra is quasi-affine: it is a representative of a
point of the quasi-separated space `Spec k`, hence affine (Stacks 09TF,
`Representative.isQuasiAffineHom_hom`). -/
theorem isQuasiAffineHom_fieldMap
    {x r : Representative X} (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    IsQuasiAffineHom (fieldMap a) := by
  have h := Representative.isQuasiAffineHom_hom (isNoetherianSpace_space x).2.1
    (ofHom (hk := r.contained) (σ := r.toBase) (fieldMap a))
  rwa [hom_ofHom] at h

end DCAG.AlgebraicSpace
