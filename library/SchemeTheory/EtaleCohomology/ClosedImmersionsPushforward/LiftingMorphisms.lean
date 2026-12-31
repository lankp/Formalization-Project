/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ClosedImmersionsPushforward/LiftingMorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Open subsets of a closed subscheme
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- Every open subset of a closed subscheme is the preimage of an open subset of the scheme. -/
lemma exists_open_extension_of_closedImmersion {A B : Scheme.{u}}
    (j : A ⟶ B) [IsClosedImmersion j] (V : A.Opens) :
    ∃ W : B.Opens, j ⁻¹ᵁ W = V := by
  obtain ⟨W, hW, hpre⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp V.2
  refine ⟨⟨W, hW⟩, ?_⟩
  ext x
  exact Set.ext_iff.mp hpre x

end AlgebraicGeometry
