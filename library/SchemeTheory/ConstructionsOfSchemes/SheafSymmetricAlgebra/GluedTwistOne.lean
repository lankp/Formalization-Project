/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeOneIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.GluedTwist
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme

/-!
# The twist `𝒪(1)` on a projective bundle

Let `E` be a quasi-coherent module on a scheme `Y` whose symmetric powers are quasi-coherent. The
sheaves `𝒪(1)` over the affine opens of `Y` glue to the twist `𝒪(1)` on `ℙ(E)`.

## Main definitions

* `gluedTwistOne`: the twist `𝒪(1)` on the projective bundle `ℙ(E)`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.SymGraded

universe u

variable {Y : Scheme.{u}} (E : Y.Modules) (hqc : IsQuasicoherentPieces E)

/-- The twist `𝒪(1)` on the projective bundle `ℙ(E)` of a quasi-coherent module `E`. -/
def gluedTwistOne : (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.Modules :=
  gluedTwist (schemeSheafGradedAlgebra E hqc) 1

end DCAG.SymGraded

end
