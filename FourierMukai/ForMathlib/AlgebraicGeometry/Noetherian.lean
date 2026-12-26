/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Noetherian schemes: isomorphisms, affine charts, schemes of finite type over a field

## Main results

* `AlgebraicGeometry.isNoetherianRing_of_isOpenImmersion_spec`: the coordinate ring of an affine
  open subscheme of a locally Noetherian scheme is Noetherian.
* `AlgebraicGeometry.IsNoetherian.of_iso`: a scheme isomorphic to a Noetherian scheme is Noetherian.
* `AlgebraicGeometry.Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact`: a scheme of
  finite type over a field is Noetherian.

## Tags

locally Noetherian scheme, affine open, finite type
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A scheme isomorphic to a Noetherian scheme is Noetherian. -/
theorem IsNoetherian.of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [IsNoetherian Y] : IsNoetherian X :=
  have := isLocallyNoetherian_of_isOpenImmersion e.hom
  have : CompactSpace X := e.schemeIsoToHomeo.symm.compactSpace
  {}

/-- The coordinate ring of an affine open subscheme $\operatorname{Spec}(R) \to X$ of a
locally Noetherian scheme is Noetherian. -/
theorem isNoetherianRing_of_isOpenImmersion_spec {X : Scheme.{u}} [IsLocallyNoetherian X]
    (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j] : IsNoetherianRing R :=
  have := isLocallyNoetherian_of_isOpenImmersion j
  isLocallyNoetherian_Spec.mp inferInstance

/-- A scheme locally of finite type and quasi-compact over a field is Noetherian.  AxiomMath
has this statement as `AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType_over_field`
(`StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiProjective`), which is not
available to the modules on Mathlib alone. -/
theorem Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] :
    IsNoetherian X where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f

end AlgebraicGeometry
