/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.CompleteIntersection.IntegralOfCharts
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Normality and dimension on an affine open subscheme

Let the spectrum of `B` be an open subscheme of a scheme `Y`. If `Y` is integral, then `B` is a
domain, which has the dimension of `Y` if `Y` is locally of finite type over a field. The local
rings of `Y` at the points of the spectrum are integrally closed if and only if `B` is normal.

## Main results

* `AlgebraicGeometry.isIntegrallyClosed_stalk_of_isNormalRing`,
  `AlgebraicGeometry.isNormalRing_of_isIntegrallyClosed_stalk`: normality.
* `AlgebraicGeometry.ringKrullDim_eq_of_isOpenImmersion`: the dimension.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} {B : Type u} [CommRing B] (m : Spec (.of B) ⟶ Y) [IsOpenImmersion m]

include m in
/-- The ring of a nonempty affine open subscheme of an integral scheme is a domain. -/
theorem isDomain_of_isOpenImmersion [IsIntegral Y] [Nonempty (Spec (.of B))] : IsDomain B :=
  have : IsIntegral (Spec (.of B)) := isIntegral_of_isOpenImmersion m
  (affine_isIntegral_iff _).1 this

include m in
/-- An integral scheme which is locally of finite type over a field has the dimension of the ring of
each nonempty affine open subscheme. -/
theorem ringKrullDim_eq_of_isOpenImmersion [IsIntegral Y] [Nonempty (Spec (.of B))] {k : Type u}
    [Field k] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    ringKrullDim B = topologicalKrullDim Y := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    topologicalKrullDim_eq_of_isOpen k Y g _ m.isOpenEmbedding.isOpen_range (Set.range_nonempty m)]
  exact IsHomeomorph.topologicalKrullDim_eq _
    (m.isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph

/-- The local rings of a scheme at the points of the spectrum of a normal ring are integrally
closed. -/
theorem isIntegrallyClosed_stalk_of_isNormalRing (h : IsNormalRing B) (x : Spec (.of B)) :
    IsIntegrallyClosed (Y.presheaf.stalk (m x)) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_stalk m x
  have : (PrimeSpectrum.asIdeal x).IsPrime := PrimeSpectrum.isPrime x
  have := (h (PrimeSpectrum.asIdeal x)).2
  exact .of_equiv e

include m in
/-- If the local rings of an integral scheme are integrally closed, then the ring of each affine
open subscheme is normal. -/
theorem isNormalRing_of_isIntegrallyClosed_stalk [IsIntegral Y]
    (h : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) : IsNormalRing B := by
  intro p hp
  obtain ⟨e⟩ := nonempty_ringEquiv_stalk m ⟨p, hp⟩
  have := h (m (⟨p, hp⟩ : PrimeSpectrum B))
  exact ⟨e.toMulEquiv.isDomain _, .of_equiv e.symm⟩

end AlgebraicGeometry
