/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnSource/PolynomialGeometry.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Criterion
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.Artinian.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.CommutativeAlgebra.Kaehler.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Affine space, coordinate shears and the sub-power graph

The endomorphism of affine space with coordinates `xᵢ - xᵢ ^ p` is étale wherever the residue
field of the image point has characteristic dividing `p`, and over a field the only nonempty
open subset of affine `d`-space, `d ≥ 2`, invariant under it and under the elementary
coordinate shears is the whole space. This file collects that geometry of affine space, in the
form in which the locality criteria for properties of morphisms of schemes and of algebraic
spaces use it.

## Implementation notes

Étaleness of the endomorphism with coordinates `xᵢ - xᵢ ^ p` is proved by presenting its graph
as the zero scheme of the system `subPowGraphSituation` and applying the Jacobian criterion;
`subPowGraphRingEquiv` identifies that zero scheme with affine space again. The index type of
affine space is `ULift (Fin d)` wherever the ambient schemes must lie in a single universe.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism smooth at a point is smooth after restricting its source to a suitable open
neighbourhood of that point. -/
lemma smoothAt_has_smooth_open_neighborhood
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (hf : InfinitesimalLifting.SmoothAt f x) :
    ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  obtain ⟨U, V, hU, hV, hxU, hUV, happ⟩ :=
    (InfinitesimalLifting.smoothAt_iff_exists_affine f x).mp hf
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  have : Smooth (f.resLE V U hUV) :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).2 <|
      (RingHom.Smooth.propertyIsLocal.respectsIso.arrow_mk_iso_iff
        (arrowResLEAppIso f V U hUV)).mpr happ
  refine ⟨U, hxU, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f hUV]
  infer_instance

end AlgebraicGeometry

end
