/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Schemes
import SchemeTheory.Divisors.EffectiveCartierComplement
import SchemeTheory.Divisors.ExceptionalCartier
import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
import SchemeTheory.Divisors.ReesAlgebra.Projective
import SchemeTheory.Divisors.ReesAlgebra.Proper
import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense

/-!
# The blow-up in a nowhere dense centre

Let `b : X' ⟶ X` be the blow-up of a scheme in a closed subscheme `C`.  The inverse image of `C` is
an effective Cartier divisor, so its complement is dense, and `b` is an isomorphism over `X ∖ C`.
Hence `b` is birational if `C` is nowhere dense and `X` is Noetherian.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.dense_blowUpToBase_preimage_compl_support`: the
  complement of the inverse image of the centre is dense.
* `AlgebraicGeometry.Scheme.IdealSheafData.dense_and_dense_and_isIso_blowUpToBase`: for a nowhere
  dense centre, the blow-up is an isomorphism over a dense open subset with dense inverse image.
* `AlgebraicGeometry.Scheme.IdealSheafData.isBirational_blowUpToBase_of_isNowhereDense`: it is
  birational.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 8.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 01RO, 02OS and 07ZU.

## Tags

blow-up, exceptional divisor, birational morphism
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **Reminder 8.6** (`remind:blow-up`), the third claim: for the blow-up `b : X' ⟶ X` of a scheme
in a closed subscheme `C`, the complement of `b⁻¹(C)` is dense in `X'`.

Source statement: "Moreover, $C \times_X X^\prime$ is an effective Cartier divisor on $X^\prime$.
Its complement is scheme theoretically dense, and hence dense."

The first sentence is AxiomMath's `DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal`
([Stacks, Tag 02OS]), and that the complement is scheme theoretically dense is its
`DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor`
([Stacks, Tag 07ZU]).  It is not needed that `X` is Noetherian. -/
@[paper Lan26m "remind:blow-up" "(density)"]
theorem dense_blowUpToBase_preimage_compl_support :
    Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) := by
  let D := exceptionalIdeal I
  let U : (blowUp I).Opens := D.support.compl
  have hD : DCAG.Divisors.IsEffectiveCartierDivisor D :=
    DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  have : IsAffineHom U.ι := DCAG.Divisors.isAffineHom_compl_of_isEffectiveCartierDivisor D hD
  have : IsSchemeTheoreticallyDominant U.ι :=
    (Opens.isSchemeTheoreticallyDense_iff_isSchemeTheoreticallyDominant U).1
      (DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor D hD)
  have h := U.ι.denseRange
  rw [DenseRange, Opens.range_ι] at h
  refine h.mono fun x (hx : x ∉ D.support) hx' ↦ hx ?_
  rw [support_comap]
  exact hx'

variable {I}

/-- **Reminder 8.6** (`remind:blow-up`), the last claim, in terms of the dense open subset: let
`b : X' ⟶ X` be the blow-up of a scheme in a nowhere dense closed subscheme `C`.  Then `X ∖ C` is
dense in `X`, its inverse image is dense in `X'`, and `b` is an isomorphism over it.  These are the
conditions of Definition 8.2 (`DCAG.AlgebraicSpace.IsBirationalHom`) for the open subset
`X ∖ C`.

Source statement: "In this case, $X \setminus C$ serves as the dense open subset $U$ of
\Cref{def:birational-morphism}."

It is not needed that `X` is Noetherian. -/
@[paper Lan26m "remind:blow-up" "(dense open subset)"]
theorem dense_and_dense_and_isIso_blowUpToBase (hI : IsNowhereDense (I.support : Set X)) :
    Dense (I.support.compl : Set X) ∧
      Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) ∧
      IsIso (blowUpToBase I ∣_ I.support.compl) :=
  ⟨interior_eq_empty_iff_dense_compl.1 (I.support.isClosed.isNowhereDense_iff.1 hI),
    I.dense_blowUpToBase_preimage_compl_support, isIso_blowUp_restrict_compl_support I⟩

/-- **Reminder 8.6** (`remind:blow-up`), the last claim: the blow-up of a Noetherian scheme in a
nowhere dense closed subscheme is birational: it induces a bijection between the generic points of
the irreducible components and isomorphisms of the local rings at these points
(`AlgebraicGeometry.IsBirational`, [Stacks, Tag 01RO]).

Source statement: "Hence, if $C$ is nowhere dense, then $b$ is projective and birational."

It is projective by AxiomMath's `AlgebraicGeometry.isProjective_blowUpToBase`
([Stacks, Tag 02NS]), which needs that the ideal is of finite type; this holds as `X` is
Noetherian.  By Remark 8.3 (`DCAG.AlgebraicSpace.isBirationalHom_schemeSpaceMap_iff`), a proper
morphism of Noetherian schemes is birational in this sense if and only if it is so in the sense of
Definition 8.2; the dense open subset is that of `dense_and_dense_and_isIso_blowUpToBase`. -/
@[paper Lan26m "remind:blow-up" "(birational)"]
theorem isBirational_blowUpToBase_of_isNowhereDense [IsNoetherian X]
    (hI : IsNowhereDense (I.support : Set X)) : IsBirational (blowUpToBase I) := by
  obtain ⟨h, h', _⟩ := dense_and_dense_and_isIso_blowUpToBase hI
  have : IsNoetherian (blowUp I) :=
    { LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I) with
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (blowUpToBase I) }
  exact isBirational_of_dense_of_isIso _ _ h h'

end AlgebraicGeometry.Scheme.IdealSheafData
