/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveUnitDegree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.ProjectiveCurve.Basic

/-!
# The structure sheaf is never ample on a proper curve, and Tag 0B5X at the projective line

[Stacks, Tag 0B5X] says that an invertible module on a proper curve over a field is ample exactly
when its degree is positive. The assembly of both directions is
`AlgebraicGeometry.isAmple_iff_degree_pos`, and it carries five hypotheses the library does not
have. This file proves the biconditional **unconditionally** at one object and one invertible
module — the projective line over a field and its structure sheaf — by establishing each side
separately and finding both false.

The negative side is the content. On a proper curve the ring of global functions is a field
(`AlgebraicGeometry.isField_of_universallyClosed`, which needs only integrality and universal
closedness), so a global function is zero or a unit, and the tensor powers of the structure sheaf
carry a *global* frame built from the unit section
(`DCAG.SheafOfModules.tensorPowerGenerator`). Reading a global section of such a power off that
frame (`DCAG.SheafOfModules.mem_nonvanishingLocus_iff_isUnit_ringGerm`) shows its nonvanishing
locus is empty or everything. Ampleness asks for a nonvanishing locus that is nonempty and
affine, and on a proper curve an affine open is a proper subset
(`AlgebraicGeometry.IsAffineOpen.ne_top_of_isCurve`, since a proper curve is not affine) — so no
section of any power can serve, and the structure sheaf is not ample.

The positive side is `AlgebraicGeometry.invertibleCurveDegree_unit_eq_zero`: the degree of the
structure sheaf is zero, hence not positive. Zero is also the only value of
`AlgebraicGeometry.invertibleCurveDegree` previously computed anywhere in this development, and
the only previous computation
(`AlgebraicGeometry.invertibleCurveDegree_eq_zero_of_discreteTopology`) is on a scheme with the
discrete topology, where no curve hypothesis holds; the statements below are the first instances
of the degree at an object that *is* a proper curve.

## Main results

The elided prefix throughout is `AlgebraicGeometry`.

* `topologicalKrullDim_le_one_projectiveSpaceOver_one` and
  `invertibleCurveDegree_unit_projectiveSpaceOver_one_eq_zero`: the dimension bound that
  `invertibleCurveDegree` takes as an argument, and the degree of the structure sheaf, at
  `ℙ¹_k`.

## Implementation notes

**No `@[stacks]` attribute is attached to anything here.** Tag 0B5X is the biconditional for an
arbitrary invertible module on an arbitrary proper curve; the last result below is that statement
at one object and one module, which is an instance of the tag and not the tag. Tag 01PS is the
definition of ampleness and is carried by `AlgebraicGeometry.Scheme.Modules.IsAmple`; Tag 0AYR is
the definition of the degree and is carried by `AlgebraicGeometry.invertibleCurveDegree`. By the
covering-set rule none of these belongs on a specialization.

**The hypothesis of the first result is weaker than a curve.** It asks for `IsIntegral X` and
`UniversallyClosed f` only, which is what `AlgebraicGeometry.isField_of_universallyClosed` needs;
neither finite type nor separatedness nor the dimension enters. The dimension is used only by
`not_isAmple_unit_of_isCurve`, and only through non-affineness of a proper curve.

**Two spellings of the structure sheaf as a module occur and both are needed.**
`AlgebraicGeometry.Scheme.Modules.IsAmple` and the nonvanishing locus are stated at
`SheafOfModules.unit (structureSheafRing
  X.toRingedSpace)`, while
`AlgebraicGeometry.invertibleCurveDegree` is stated at `SheafOfModules.unit X.ringCatSheaf`. The
two are equal by `rfl` but are different inputs to instance search, so the ampleness statements
below use the first and the degree statements the second, and the biconditional — which needs one
module in both slots — is written at the second with the invertibility witness supplied
explicitly.

**The nonvanishing locus is computed from a frame, not from an isomorphism
`𝒪_X^{⊗ n} ≅ 𝒪_X`.** No such isomorphism exists in either tree for general `n`
(`DCAG.SheafOfModules.tensorPowerOneIso` covers `n = 1` and
`DCAG.SheafOfModules.tensorPowerZeroIso` covers `n = 0`), and none is needed:
`DCAG.SheafOfModules.tensorPowerGenerator` propagates the unit section up the tower of powers
as a generator over `⊤`, which is all the frame calculus asks for.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringGerm)
open DCAG.SheafOfModules (nonvanishingLocus GeneratorSections unitSections nonvanishingLocus_unitSections tensorPowerGenerator mem_nonvanishingLocus_iff_isUnit_ringGerm generator_restrict_self)

open DCAG.SheafOfModules.Invertible (tensorPower)

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### At the projective line over a field -/

/-- `ℙ¹_k` is a proper curve over `k`, made an instance for the declarations below. -/
private instance : IsCurve k (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) :=
  isCurve_projectiveSpaceOver_one k

/-- The dimension bound that `AlgebraicGeometry.invertibleCurveDegree` takes as an argument, at
the projective line over a field. It is `AlgebraicGeometry.isCurve_projectiveSpaceOver_one`
read through `AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one`. -/
public theorem topologicalKrullDim_le_one_projectiveSpaceOver_one :
    topologicalKrullDim (projectiveSpaceOver 1 (Spec (.of k))) ≤ 1 :=
  le_of_eq (IsCurve.topologicalKrullDim_eq_one
    (f := projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)))

end AlgebraicGeometry

end
