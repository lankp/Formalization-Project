/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.NormalBase
public import SchemeTheory.Divisors.GenericFunctions.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic

/-!
# The fibres of a proper birational morphism to a normal scheme

The fibres of a proper birational morphism from a reduced scheme to a normal integral Noetherian
scheme are connected.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_fiberToSpecResidueField_of_isIso_morphismRestrict`: the fibres
  over an open subset over which the morphism is an isomorphism.
* `AlgebraicGeometry.IsBirational.isIntegral`: the source is integral.
* `AlgebraicGeometry.IsBirational.connectedSpace_fiber`: the fibres are connected.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.14.
* [Stacks Project, Tag 0AY8](https://stacks.math.columbia.edu/tag/0AY8)
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X W : Scheme.{u}}

/-- The fibre of a morphism over a point of an open subset over which the morphism is an isomorphism
is the spectrum of the residue field. -/
theorem Scheme.Hom.isIso_fiberToSpecResidueField_of_isIso_morphismRestrict (f : W ⟶ X) {U : X.Opens}
    [IsIso (f ∣_ U)] {x : X} (hx : x ∈ U) : IsIso (f.fiberToSpecResidueField x) := by
  let j : Spec (X.residueField x) ⟶ U := IsOpenImmersion.lift U.ι (X.fromSpecResidueField x) (by
    rw [X.range_fromSpecResidueField, Scheme.Opens.range_ι]
    exact Set.singleton_subset_iff.2 hx)
  have hj : j ≫ U.ι = X.fromSpecResidueField x := IsOpenImmersion.lift_fac _ _ _
  have h : IsPullback (pullback.fst (f ∣_ U) j ≫ (f ⁻¹ᵁ U).ι) (pullback.snd (f ∣_ U) j) f
      (X.fromSpecResidueField x) := by
    rw [← hj]
    exact (IsPullback.of_hasPullback (f ∣_ U) j).paste_horiz (isPullback_morphismRestrict f U).flip
  have : IsIso (pullback.snd (f ∣_ U) j) := inferInstance
  have e : pullback.snd f (X.fromSpecResidueField x) =
      h.isoPullback.inv ≫ pullback.snd (f ∣_ U) j := h.isoPullback_inv_snd.symm
  change IsIso (pullback.snd f (X.fromSpecResidueField x))
  rw [e]
  exact IsIso.comp_isIso' (Iso.isIso_inv _) this

/-- A reduced scheme with a birational morphism to an integral scheme is integral.  For algebraic
spaces this is `DCAG.IsBirationalHom.isIntegralSpace` ([Lan26m, Lemma 8.4 (2)]). -/
theorem IsBirational.isIntegral [IsIntegral X] [IsReduced W] {f : W ⟶ X} (hf : IsBirational f) :
    IsIntegral W := by
  have hX : genericPoints X = {genericPoint X} := genericPoints_eq_singleton
  obtain ⟨η, hη, -⟩ := hf.1.surjOn (hX ▸ rfl : genericPoint X ∈ genericPoints X)
  have hW (y : W) : η ⤳ y := by
    have h := (W.componentGenericPoint y).2
    have e : f η = f (W.componentGenericPoint y) :=
      (hX ▸ hf.1.mapsTo hη : f η ∈ ({_} : Set X)).trans
        (hX ▸ hf.1.mapsTo h : f (W.componentGenericPoint y) ∈ ({_} : Set X)).symm
    exact hf.1.injOn hη h e ▸ W.componentGenericPoint_specializes y
  have : IrreducibleSpace W := by
    have h : IsGenericPoint η (Set.univ : Set W) :=
      Set.eq_univ_of_forall fun y ↦ (hW y).mem_closure
    have : PreirreducibleSpace W := ⟨h.isIrreducible.2⟩
    exact ⟨⟨η⟩⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced W

/-- The fibres of a proper birational morphism from a reduced scheme to a normal integral Noetherian
scheme are connected.  This is [Stacks, Tag 0AY8], in AxiomMath
`DCAG.SteinFactorization.geometricallyConnected_of_isNormal`. -/
theorem IsBirational.connectedSpace_fiber [IsIntegral X] [IsNormal X] [IsNoetherian X]
    [IsReduced W] {f : W ⟶ X} [IsProper f] (hf : IsBirational f) (x : X) :
    ConnectedSpace (f.fiber x) := by
  have := hf.isIntegral
  have hξ : genericPoint X ∈ f.isoOpen :=
    mem_isoOpen_of_coheight_le_one f hf <| by
      rw [Order.coheight_eq_zero.2 fun b _ ↦ genericPoint_specializes b]
      exact zero_le_one
  have := f.isIso_fiberToSpecResidueField_of_isIso_morphismRestrict hξ
  have hΓ : IsIso ((Scheme.ΓSpecIso (X.residueField (genericPoint X))).inv ≫
      (f.fiberToSpecResidueField (genericPoint X)).appTop) := by
    have : IsIso (f.fiberToSpecResidueField (genericPoint X)).appTop :=
      inferInstanceAs (IsIso (Scheme.Γ.map (f.fiberToSpecResidueField (genericPoint X)).op))
    exact IsIso.comp_isIso
  have : GeometricallyConnected f :=
    DCAG.SteinFactorization.geometricallyConnected_of_isNormal f (fun y hy ↦ by
      simpa [genericPoints_eq_singleton] using hf.1.mapsTo hy) hΓ
  infer_instance

end AlgebraicGeometry
