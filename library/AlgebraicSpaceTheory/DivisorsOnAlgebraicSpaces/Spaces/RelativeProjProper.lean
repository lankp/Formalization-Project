/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjUniversallyClosed
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.FiniteTypeConditions

/-!
# The relative Proj is proper

Let `π : P ⟶ X` be the relative Proj of a graded algebra `𝒜` on an algebraic space `X`.  If `𝒜₀` is
a module of finite type and `𝒜` is of finite type over `𝒜₀`, then `π` is proper (Stacks 084I).

## Main results

* `AlgebraicGeometry.Space.isProper_relativeProj`: `π` is proper.

## References

* [Stacks Project, Tag 084I](https://stacks.math.columbia.edu/tag/084I)
* [Stacks Project, Tag 07ZZ](https://stacks.math.columbia.edu/tag/07ZZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Finiteness conditions on schemes -/

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- If `𝒜₀` is a module of finite type, then it is integral over the structure sheaf. -/
theorem isIntegralInDegreeZero_of_isDegreeZeroFiniteType (h : s.IsDegreeZeroFiniteType) :
    s.IsIntegralInDegreeZero :=
  fun U hU ↦ (h U hU).to_isIntegral

/-- If `𝒜₀` is a module of finite type and `𝒜` is of finite type over `𝒜₀`, then `𝒜` is of finite
type over the structure sheaf. -/
theorem isFiniteType_of_isDegreeZeroFiniteType (hzero : s.IsDegreeZeroFiniteType)
    (hft : s.IsFiniteTypeOverDegreeZero) : s.IsFiniteType := by
  have hiff := (properFiniteType_tfae s).out 1 2
  exact isFiniteType_of_isFiniteTypeOverBase s (hiff.mp ⟨hzero, hft⟩).2

end DCAG.RelativeProj.Situation

namespace AlgebraicGeometry.Space

section Main

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If `𝒜₀` is a module of finite type and `𝒜` is of finite type over `𝒜₀`, then `π : P ⟶ X` is
proper (Stacks 084I). -/
theorem isProper_relativeProj {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hX : IsAlgebraicSpace B S hS X) (π : P ⟶ X)
    {t : DCAG.RelativeProj.Situation.{u}} (d : RelativeProjChart B S hS π t)
    (hzero : t.IsDegreeZeroFiniteType) (hft : t.IsFiniteTypeOverDegreeZero) :
    IsProper B S hS π :=
  ⟨isSeparated_relativeProj B S hS hP π d,
    isFiniteType_relativeProj B S hS hP hX π d
      (t.isFiniteType_of_isDegreeZeroFiniteType hzero hft),
    universallyClosed_relativeProj B S hS hX π d
      (t.isIntegralInDegreeZero_of_isDegreeZeroFiniteType hzero) hft⟩

end Main

end AlgebraicGeometry.Space

end
