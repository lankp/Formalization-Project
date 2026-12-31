/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/BaseFieldInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.FieldExtension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Properness under extension of the ground field

The base change of a scheme proper over a field `k` along an extension `k'/k` is proper over `k'`.

## Main results

* `AlgebraicGeometry.isProper_of_isPullback_specMapAlgebraMap`: a base change of a proper scheme
  over `k` along `k'/k` is proper.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] {X' X : Scheme.{u}}
  (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))

/-- The base change `X' ⟶ Spec k'` of a proper morphism `X ⟶ Spec k` along a field extension `k'/k`
is proper. -/
theorem isProper_of_isPullback_specMapAlgebraMap
    (h : IsPullback g' f' f (specMapAlgebraMap k k')) [IsProper f] : IsProper f' :=
  MorphismProperty.of_isPullback (P := @IsProper) h inferInstance

end AlgebraicGeometry

end
