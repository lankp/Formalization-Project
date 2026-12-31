/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FiniteDescentFromAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFinite
public import SchemeTheory.Descent.FpqcAffine

/-!
# fppf descent of integral and finite morphisms

## Main results

* `AlgebraicGeometry.isIntegralHom_descendsAlong_fppf`,
  `AlgebraicGeometry.isFinite_descendsAlong_fppf`

## References

* [Stacks Project, Tag 02L9](https://stacks.math.columbia.edu/tag/02L9)
* [Stacks Project, Tag 02LA](https://stacks.math.columbia.edu/tag/02LA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u

namespace AlgebraicGeometry

/-- Integral morphisms of schemes satisfy fpqc descent. -/
private theorem isIntegralHom_descendsAlong_qc :
    MorphismProperty.DescendsAlong (@IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have haff : MorphismProperty.DescendsAlong (@IsAffineHom.{u} : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    DCAG.Descent.isAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact
  rw [IsIntegralHom.eq_universallyClosed_inf_isAffineHom]
  exact .inf

/-- Integral morphisms of schemes satisfy fppf descent.  See also [EGA, IV 2.7.1],
[SGA 1, VIII 5.7]. -/
theorem isIntegralHom_descendsAlong_fppf :
    MorphismProperty.DescendsAlong (@IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have := isIntegralHom_descendsAlong_qc.{u}
  have := Space.isZariskiLocalAtTarget_isIntegralHom.{u}
  descendsAlong_fppf_of_descendsAlong_fpqc _

/-- Finite morphisms of schemes satisfy fppf descent. -/
theorem isFinite_descendsAlong_fppf :
    MorphismProperty.DescendsAlong (@IsFinite.{u} : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  have hint := isIntegralHom_descendsAlong_qc.{u}
  have hqc : MorphismProperty.DescendsAlong (@IsFinite.{u} : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
    rw [IsFinite.eq_inf]
    exact .inf
  have := Space.isZariskiLocalAtTarget_isFinite.{u}
  exact descendsAlong_fppf_of_descendsAlong_fpqc _

namespace Space

/-- Integral morphisms of schemes are affine. -/
@[ega "II 6.1.2"]
theorem isIntegralHom_le_isAffineHom :
    (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u}) ≤
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ _ _ ↦ inferInstance

/-- Finite morphisms of schemes are affine. -/
theorem isFinite_le_isAffineHom :
    (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u}) ≤
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ _ _ ↦ inferInstance

end Space

end AlgebraicGeometry
