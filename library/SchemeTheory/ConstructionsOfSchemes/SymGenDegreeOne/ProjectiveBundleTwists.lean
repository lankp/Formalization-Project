/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymGenDegreeOne/ProjectiveBundleTwists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.Consumers
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble

/-!
# The twists on a projective bundle are invertible, on no hypothesis at all

`DCAG.SymGraded.twistData_isInvertible_schemeSheafGradedAlgebra` discharges the degree-one
generation hypothesis of Tag 01O4's `twists_invertible` assertion at the symmetric algebra, and
leaves the twist datum of Tag 01NR as its one remaining argument. That argument is not an
obstacle: `DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra` builds a twist
datum for every quasi-coherent graded algebra, reading nothing beyond the algebra itself. This
file composes the two.

The conclusion is the field `twist_isInvertible` of `DCAG.Divisors.BundleSplittingDatum`, at
the bundle `𝐏(ℰ)` and the twist `𝒪_{𝐏(ℰ)}(1)` that datum is about, with no hypothesis beyond
quasi-coherence of `ℰ` and of the homogeneous pieces of `Sym(ℰ)`.

## Main definitions

* `DCAG.SymGraded.projectiveBundleTwistData`: the canonical twist datum of `Sym(ℰ)`.

## Main results

* `DCAG.SymGraded.isInvertible_projectiveBundleTwist`: **every integral twist on the
  projective bundle is invertible**, with no twist datum supplied by the caller.

## Implementation notes

**Which twist datum.** Tag 01NR's uniqueness assertion says any two twist data of an algebra are
related by a unique compatible isomorphism, so invertibility at one of them gives it at all; the
canonical choice is recorded here only so that the statements take no datum as an argument.
`DCAG.AlgebraicGeometry.TwistExistence.isUniqueTwistData` is that uniqueness.

**The generation hypothesis is not an argument anywhere in this file.** It is discharged at
`Sym(ℰ)` by `DCAG.SymGraded.isGeneratedInDegreeOne_schemeSheafGradedAlgebra`, which is the
notion `DCAG.AlgebraicGeometry.ProjRepresentsF1.IsGeneratedInDegreeOne` — the same one the
field `DCAG.AlgebraicGeometry.ProjRepresentsF1.F1Bundle.generated` carries, so a bundle of Tag
01O4 for `Sym(ℰ)` would supply nothing here that is not already proved.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)

## Not done here

**No tag is attached.** Tag 01O4's `twists_invertible` label is live at
`DCAG.AlgebraicGeometry.TwistMapsInvertible.relativeProjTwists_isInvertible` and Tag 01NR's at
`DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra`; the declarations here are
instantiations of those at the symmetric algebra, not new assertions of either tag. Tag 01OB
additionally needs functoriality of the bundle in `ℰ`, which is not here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.SymGraded

universe u

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- **The canonical twist datum of `Sym(ℰ)`**, Tag 01NR's datum for the graded algebra of the
projective bundle. It reads nothing beyond the algebra. -/
public def projectiveBundleTwistData : TwistData (schemeSheafGradedAlgebra E hqc) :=
  DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra
    (schemeSheafGradedAlgebra E hqc)

/-- **Every integral twist on the projective bundle `𝐏(ℰ) = Proj_X(Sym(ℰ))` is invertible.**
Both hypotheses of Tag 01O4's invertibility assertion are discharged: degree-one generation by
`DCAG.SymGraded.isGeneratedInDegreeOne_schemeSheafGradedAlgebra`, and the twist datum by
`DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra`. -/
public theorem isInvertible_projectiveBundleTwist [E.IsQuasicoherent] (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.presheaf
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.ringCatSheaf.2
      ((projectiveBundleTwistData E hqc).algebra.piece n) :=
  twistData_isInvertible_schemeSheafGradedAlgebra E hqc (projectiveBundleTwistData E hqc) n

end DCAG.SymGraded

end
