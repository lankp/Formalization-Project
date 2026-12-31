/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/ProjResComplexFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat

/-!
# The chosen projective resolution is K-flat

`DCAG.TorAmplitude.FaithfullyFlat.projResComplex M` is the chosen projective resolution of
a module `M`, read as a cochain complex in nonpositive degrees. It is termwise projective and
concentrated in degrees `≤ 0`, so it is termwise flat and K-flat.

## Main results

* `projResComplex_isStrictlyLE`: the complex is concentrated in degrees `≤ 0`.
* `projResComplex_projective`: each term is projective.
-/

@[expose] public section

open CategoryTheory DCAG.TorAmplitude

universe u

namespace DCAG.TorAmplitude.FaithfullyFlat

variable {R : Type u} [CommRing R]

/-- The chosen projective resolution, read as a cochain complex, is concentrated in degrees
`≤ 0`. -/
lemma projResComplex_isStrictlyLE (M : ModuleCat.{u} R) :
    (projResComplex M).IsStrictlyLE 0 := by
  change CochainComplex.IsStrictlyLE
    ((CategoryTheory.ProjectiveResolution.of M).complex.extend
      ComplexShape.embeddingDownNat) 0
  infer_instance

/-- Every term of the chosen projective resolution is projective. -/
lemma projResComplex_projective (M : ModuleCat.{u} R) (i : ℤ) :
    Projective ((projResComplex M).X i) := by
  change Projective
    (((CategoryTheory.ProjectiveResolution.of M).complex.extend
      ComplexShape.embeddingDownNat).X i)
  infer_instance

end DCAG.TorAmplitude.FaithfullyFlat
