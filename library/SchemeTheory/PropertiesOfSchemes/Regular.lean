/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Normal

/-!
# Regular schemes

## Main definitions

* `AlgebraicGeometry.IsRegular`: a scheme is regular if every point has an affine open neighbourhood
  whose ring of sections is Noetherian and regular ([Stacks, Tag 02IS]).
* `AlgebraicGeometry.regularLocus`: the points whose local ring is regular ([Stacks, Tag 07R1]).

## Main results

* `AlgebraicGeometry.isNormal_of_isRegular`: a regular scheme is normal ([Stacks, Tag 0569]).

## References

* [Stacks Project, Tag 02IS](https://stacks.math.columbia.edu/tag/02IS)
* [Stacks Project, Tag 0569](https://stacks.math.columbia.edu/tag/0569)
* [Stacks Project, Tag 07R1](https://stacks.math.columbia.edu/tag/07R1)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- A scheme is regular if every point has an affine open neighbourhood whose ring of sections is
Noetherian and regular ([Stacks, Tag 02IS]). It is reducible, so that it can be used as the
statement about points. -/
@[stacks 02IS]
abbrev IsRegular (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ IsRegularRing Γ(X, U)

/-- A regular scheme is normal ([Stacks, Tag 0569]). -/
@[stacks 0569]
theorem isNormal_of_isRegular (X : Scheme.{u}) (hX : IsRegular X) :
    IsNormal X := by
  rw [isNormal_iff_stalk_normal]
  intro x
  obtain ⟨U, hxU, hreg⟩ := hX x
  let : IsRegularRing Γ(X, U) := hreg
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let p := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  let : p.IsPrime := (U.2.primeIdealOf ⟨x, hxU⟩).isPrime
  let : IsLocalization.AtPrime (X.presheaf.stalk x) p := U.2.isLocalization_stalk ⟨x, hxU⟩
  let e : Localization.AtPrime p ≃+* X.presheaf.stalk x :=
    IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (X.presheaf.stalk x)
  obtain ⟨hd, hc⟩ := isNormalRing_of_isRegularRing Γ(X, U) p
  let : IsDomain (Localization.AtPrime p) := hd
  have : IsDomain (X.presheaf.stalk x) := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, @IsIntegrallyClosed.of_equiv _ _ _ _ e hc⟩

/-- The regular locus of a scheme: the points whose local ring is regular ([Stacks, Tag 07R1]). It
is reducible, so that membership is the statement about the local ring. -/
@[stacks 07R1 "regular locus", ega "IV 6.12.1" "Reg(X)"]
abbrev regularLocus (X : Scheme.{u}) : Set X :=
  {x | IsRegularLocalRing (X.presheaf.stalk x)}

end AlgebraicGeometry
