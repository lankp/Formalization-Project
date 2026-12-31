/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.CommutativeAlgebra.RegularRing.Defs
import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.KummerAlgebra.Defs
public import Preliminaries.Tags.Attribute
import Preliminaries.CommutativeAlgebra.IntegralClosure.NormalTensorProduct
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Basic
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Regular

/-!
# Kummer algebras as integral closures

Let `B` be a regular domain with fraction field `K` in which `w` is a unit, and let $(a_i)$ be a
finite family such that at every prime ideal the members which vanish there form part of a regular
system of parameters.  Then $B[t_i]/(t_i^w - a_i)$ is the integral closure of `B` in the finite
reduced `K`-algebra $K[t_i]/(t_i^w - a_i)$.

## Main results

* `KummerAlgebra.isReduced_tensorProduct`, `KummerAlgebra.isIntegralClosure`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.20 (2).
-/

public section

open TensorProduct

namespace KummerAlgebra

variable {B ι : Type*} [CommRing B] (a : ι → B) (w : ℕ) [Finite ι] [NeZero w] [IsRegularRing B]
  [IsDomain B] (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p)
  (hw : IsUnit (w : B)) (K : Type*) [Field K] [Algebra B K] [IsFractionRing B K]

include ha hw

/-- **Lemma 9.20 (2)** (`lem:vanishing-kummer`), the ring $L^\prime$.

Source statement: "The ring $L^\prime := B_3 \otimes_{B_1} K$ is a finite product of finite field
extensions of $K$."

It is a finite `K`-algebra since the Kummer algebra is finite over `B`; a finite `K`-algebra is a
finite product of finite field extensions if and only if it is reduced
(Mathlib's `IsArtinianRing.equivPi`). -/
@[paper Lan26m "lem:vanishing-kummer" "(2, product of fields)"]
theorem isReduced_tensorProduct : IsReduced (K ⊗[B] KummerAlgebra a w) := by
  obtain ⟨h1, h2⟩ := free_and_finite a w
  have := isRegularRing a w ha hw
  exact (isNormalRing_of_isRegularRing (KummerAlgebra a w)).isReduced_tensorProduct K

/-- **Lemma 9.20 (2)** (`lem:vanishing-kummer`), the normalization.

Source statement: "$U$ is the normalization of $Y_1$ in $L^\prime$."

The normalization of `Spec B` in an algebra is the spectrum of the integral closure of `B`. -/
@[paper Lan26m "lem:vanishing-kummer" "(2, normalization)"]
theorem isIntegralClosure :
    letI : Algebra (KummerAlgebra a w) (K ⊗[B] KummerAlgebra a w) :=
      Algebra.TensorProduct.rightAlgebra
    IsIntegralClosure (KummerAlgebra a w) B (K ⊗[B] KummerAlgebra a w) := by
  obtain ⟨h1, h2⟩ := free_and_finite a w
  have := isRegularRing a w ha hw
  exact (isNormalRing_of_isRegularRing (KummerAlgebra a w)).isIntegralClosure_tensorProduct K

end KummerAlgebra
