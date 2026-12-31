/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ChartBasis.Basic

/-!
# The symmetric algebra of a quasi-coherent module

## Main definitions

* `DCAG.RelativeVeryAmpleTwist.symAlgebra`: the graded algebra `Sym(ℰ)` of a quasi-coherent module
  `ℰ`, so that `𝐏(ℰ)` is `relativeProj (symAlgebra ℰ)`.

## Main results

* `DCAG.RelativeVeryAmpleTwist.adjoin_symAlgebra_eq_top`: over an affine open the algebra is
  generated in degree one.

## References

* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Ample
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry

universe u

namespace DCAG.RelativeVeryAmpleTwist

/-- The graded algebra `Sym(ℰ)` of a quasi-coherent module `ℰ`. The projective bundle `𝐏(ℰ)` is
`relativeProj (symAlgebra ℰ)` ([Stacks, Tag 01OB]). -/
abbrev symAlgebra {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent] : SheafGradedAlgebra S :=
  DCAG.SymGraded.schemeSheafGradedAlgebra E
    (DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent E)

/-- Over an affine open the algebra `Sym(ℰ)` is generated in degree one. -/
theorem adjoin_symAlgebra_eq_top {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent] :
    ∀ U : S.Opens, IsAffineOpen U →
      Algebra.adjoin ((symAlgebra E).grading U 0)
        (((symAlgebra E).grading U 1 : Set ((symAlgebra E).sectionRing U))) = ⊤ :=
  DCAG.SymGraded.isGeneratedInDegreeOne_schemeSheafGradedAlgebra E

end DCAG.RelativeVeryAmpleTwist
