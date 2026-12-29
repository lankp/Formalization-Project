/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/ProjResComplexFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat

/-!
# The chosen projective resolution is K-flat

`DCAG.TorAmplitude.FaithfullyFlat.projResComplex M` is the chosen projective resolution of
a module `M`, read as a cochain complex in nonpositive degrees. It is termwise projective and
concentrated in degrees `≤ 0`, so it is termwise flat and K-flat.

## Main results

* `projResComplex_isStrictlyLE`: the complex is concentrated in degrees `≤ 0`.
* `projResComplex_projective`: each term is projective.

## Implementation notes

These four facts were restated privately in six modules of the tree, three of them proving only
the K-flatness and two the conjunction of K-flatness with termwise flatness; they live here so
that both forms are assembled from one proof. The only import is
`Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison`, which supplies both
`DCAG.TorAmplitude.FaithfullyFlat.projResComplex` and
`kFlat_of_isStrictlyLE_projective`, and which every one of those six modules already has in its
import closure.
-/

@[expose] public section

open CategoryTheory DCAG.TorAmplitude

universe u

namespace DCAG.TorAmplitude.FaithfullyFlat

variable {R : Type u} [CommRing R]

/-- The chosen projective resolution, read as a cochain complex, is concentrated in degrees
`≤ 0`. -/
public lemma projResComplex_isStrictlyLE (M : ModuleCat.{u} R) :
    (projResComplex M).IsStrictlyLE 0 := by
  change CochainComplex.IsStrictlyLE
    ((CategoryTheory.ProjectiveResolution.of M).complex.extend
      ComplexShape.embeddingDownNat) 0
  infer_instance

/-- Every term of the chosen projective resolution is projective. -/
public lemma projResComplex_projective (M : ModuleCat.{u} R) (i : ℤ) :
    Projective ((projResComplex M).X i) := by
  change Projective
    (((CategoryTheory.ProjectiveResolution.of M).complex.extend
      ComplexShape.embeddingDownNat).X i)
  infer_instance

end DCAG.TorAmplitude.FaithfullyFlat

end
