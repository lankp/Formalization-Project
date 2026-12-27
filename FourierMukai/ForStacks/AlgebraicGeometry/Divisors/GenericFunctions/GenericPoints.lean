/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.Stalks
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.GenericPointGluing.GenericPoints
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization

/-!
# The generic points of a normal scheme

A normal scheme is locally integral, but it need not be connected.  Every point lies on exactly one
irreducible component, and the local ring at the generic point of this component is the fraction
field of the local ring at the point.

## Main definitions

* `AlgebraicGeometry.Scheme.componentGenericPoint`: the generic point of the irreducible component
  through a point.

## Main results

* `AlgebraicGeometry.Scheme.exists_isIntegral_opens_mem`: every point of a normal locally Noetherian
  scheme has an integral open neighbourhood.
* `AlgebraicGeometry.Scheme.eq_componentGenericPoint`: only one generic point specializes to a given
  point of such a scheme.
* `AlgebraicGeometry.Scheme.isFractionRing_stalk_of_mem_genericPoints`: the local ring at a generic
  point `η` is the fraction field of the local rings at the specializations of `η`.

## References

* [Stacks Project, Tag 033N](https://stacks.math.columbia.edu/tag/033N)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.GenericPointGluing (eq_of_specializes_genericPoint)

universe u

namespace AlgebraicGeometry.Scheme

variable {W Y : Scheme.{u}}

/-- The generic point of an irreducible component of `W` through `x`.  On a normal scheme there is
only one such component. -/
noncomputable def componentGenericPoint (x : W) : genericPoints W :=
  genericPoints.ofComponent
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩

theorem componentGenericPoint_specializes (x : W) : (W.componentGenericPoint x : W) ⤳ x :=
  (genericPoints.isGenericPoint_ofComponent _).specializes mem_irreducibleComponent

/-- **A normal locally Noetherian scheme is locally integral** ([Stacks, Tag 033N]). -/
theorem exists_isIntegral_opens_mem [IsLocallyNoetherian W] [IsNormal W] (x : W) :
    ∃ V : W.Opens, x ∈ V ∧ IsIntegral V := by
  obtain ⟨ι, Z, -, hZ, ⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct_integral_normal W).1 inferInstance
  obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk Z).surjective (e.hom x)
  let j : Z i ⟶ W := Limits.Sigma.ι Z i ≫ e.inv
  have hx : j z = x := by
    rw [Scheme.Hom.comp_apply, ← sigmaMk_mk, hz, ← Scheme.Hom.comp_apply, e.hom_inv_id,
      Scheme.Hom.id_base]
    rfl
  have := hZ i
  have : Nonempty j.opensRange := ⟨⟨x, z, hx⟩⟩
  exact ⟨j.opensRange, ⟨z, hx⟩, isIntegral_of_isOpenImmersion j.isoOpensRange.inv⟩

/-- An open immersion maps generic points to generic points. -/
theorem Hom.mapsTo_genericPoints_of_isOpenImmersion (j : Y ⟶ W) [IsOpenImmersion j] :
    Set.MapsTo j (genericPoints Y) (genericPoints W) := by
  intro η hη
  rw [mem_genericPoints_iff_isMax]
  intro z hz
  rw [Scheme.le_iff_specializes] at hz ⊢
  obtain ⟨z, rfl⟩ := hz.mem_open j.isOpenEmbedding.isOpen_range ⟨η, rfl⟩
  rw [eq_of_specializes_genericPoint hη (j.isOpenEmbedding.isInducing.specializes_iff.1 hz)]

/-- The generic point of an irreducible scheme is a generic point. -/
theorem genericPoint_mem_genericPoints (W : Scheme.{u}) [IrreducibleSpace W] :
    genericPoint W ∈ genericPoints W := by
  simp [genericPoints_eq_singleton]

/-- The generic point of an integral open subscheme is a generic point of the scheme. -/
theorem genericPoint_opens_mem_genericPoints (V : W.Opens) [IsIntegral V] :
    V.ι (genericPoint V) ∈ genericPoints W :=
  V.ι.mapsTo_genericPoints_of_isOpenImmersion (genericPoint_mem_genericPoints V)

/-- A generic point which specializes to a point of an integral open subscheme is the generic point
of that subscheme. -/
theorem eq_genericPoint_of_specializes (V : W.Opens) [IsIntegral V] {x η : W} (hx : x ∈ V)
    (hη : η ∈ genericPoints W) (h : η ⤳ x) : η = V.ι (genericPoint V) := by
  have hηV : η ∈ V := h.mem_open V.isOpen hx
  exact (eq_of_specializes_genericPoint hη (((genericPoint_spec V).specializes
    (Set.mem_univ ⟨η, hηV⟩)).map V.ι.continuous)).symm

/-- On a normal locally Noetherian scheme only one generic point specializes to `x`. -/
theorem eq_componentGenericPoint [IsLocallyNoetherian W] [IsNormal W] {x : W} {η : genericPoints W}
    (h : (η : W) ⤳ x) : η = W.componentGenericPoint x := by
  obtain ⟨V, hx, _⟩ := exists_isIntegral_opens_mem x
  exact Subtype.ext ((eq_genericPoint_of_specializes V hx η.2 h).trans
    (eq_genericPoint_of_specializes V hx (W.componentGenericPoint x).2
      (W.componentGenericPoint_specializes x)).symm)

/-- The local ring of a normal scheme at a generic point is a field. -/
theorem isField_stalk_of_mem_genericPoints [IsNormal W] {η : W} (hη : η ∈ genericPoints W) :
    IsField (W.presheaf.stalk η) :=
  isField_stalk_of_closure_mem_irreducibleComponents W η hη

/-- **The local ring at a generic point is the fraction field** of the local ring at every
specialization, on a normal scheme.  It is a localization by AxiomMath's
`Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes`. -/
theorem isFractionRing_stalk_of_mem_genericPoints [IsNormal W] {η x : W}
    (hη : η ∈ genericPoints W) (h : η ⤳ x) :
    letI : Algebra (W.presheaf.stalk x) (W.presheaf.stalk η) :=
      (W.presheaf.stalkSpecializes h).hom.toAlgebra
    IsFractionRing (W.presheaf.stalk x) (W.presheaf.stalk η) := by
  let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk η) :=
    (W.presheaf.stalkSpecializes h).hom.toAlgebra
  let P := (IsLocalRing.maximalIdeal (W.presheaf.stalk η)).under (W.presheaf.stalk x)
  have : IsLocalization.AtPrime (W.presheaf.stalk η) P :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  let : Field (W.presheaf.stalk η) := (isField_stalk_of_mem_genericPoints hη).toField
  have := (faithfulSMul_iff_algebraMap_injective _ _).2
    (IsLocalization.injective (M := P.primeCompl) (W.presheaf.stalk η)
      (Ideal.primeCompl_le_nonZeroDivisors P))
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  exact ⟨a, s, (eq_div_iff (IsLocalization.map_units (W.presheaf.stalk η) s).ne_zero).2
    (IsLocalization.mk'_spec _ a s)⟩

end AlgebraicGeometry.Scheme
