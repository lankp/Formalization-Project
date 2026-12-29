/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TrivialRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom

/-!
# The range of degrees in which relative pseudo-coherence is automatic

Relative `m`-pseudo-coherence of a sheaf of modules, and relative `m`-pseudo-coherence of a
module over a finite-type algebra, both become vacuous once `m` is large: a complex concentrated
in degree zero has no cohomology in positive degrees, so the zero complex is already an
approximation to it in degrees above zero. This file makes that precise on both sides of the
comparison of Stacks 09VF and Stacks 09UJ, and deduces that the comparison carries no content
above degree zero.

## Implementation notes

The witness on the sheaf side is the zero complex, which is strictly perfect in the sense of
Stacks 08C4: its non-vanishing degrees form the empty set, and its terms, being zero, are
retracts of `𝒪_X ^ 0`. The whole space serves as the open on which the approximation is defined,
so the local clause of Stacks 08CB is satisfied by a one-member covering. Restriction to an open
subspace preserves zero objects, which is all that is needed to see that the restricted complex
still has vanishing terms in the relevant degrees.

On the ring side the degree-zero case is not vacuous but is still automatic: by Stacks 0675 it is
exactly finiteness of the module, which for the structure sheaf is finiteness of a ring over
itself. Monotonicity of relative `m`-pseudo-coherence in `m`, which is
`PseudoCoherence.IsRelativelyPseudoCoherentFrom.mono` below, then covers every `0 ≤ m` at once,
so the ring side is known in one more degree than the sheaf side.

Apart from the positive-degree clause of Stacks 09UM, none of the results here carries a `stacks`
tag: they are the trivial range of statements whose content lies elsewhere, and the tags of those
statements belong on the declarations that prove them in full. The positive-degree clause is an
exception because the trivial range *is* its whole content.

## References

* [The Stacks Project, Lemma 36.60.1 (067Y)](https://stacks.math.columbia.edu/tag/067Y)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 36.61.8 (09UM)](https://stacks.math.columbia.edu/tag/09UM)
* [The Stacks Project, Definition 15.82.4 (065I)](https://stacks.math.columbia.edu/tag/065I)
* [The Stacks Project, Lemma 15.82.5 (0675)](https://stacks.math.columbia.edu/tag/0675)
* [The Stacks Project, Definition 20.46.4 (08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [The Stacks Project, Definition 20.46.1 (08C4)](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace ZeroObject
open scoped AlgebraicGeometry

universe u

namespace HomologicalComplex

/-- Homology is a subquotient of the term in the same degree, so it vanishes wherever that term
does. -/
public theorem isZero_homology_of_isZero_X {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h : Limits.IsZero (K.X i)) : Limits.IsZero (K.homology i) :=
  (K.exactAt_iff_isZero_homology i).mp (ShortComplex.exact_of_isZero_X₂ (K.sc i) h)

/-- Every term of the zero complex is a zero object. -/
private theorem isZero_X_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroObject C] {ι : Type*} {c : ComplexShape ι} (i : ι) :
    Limits.IsZero ((0 : HomologicalComplex C c).X i) :=
  (HomologicalComplex.eval C c i).map_isZero (Limits.isZero_zero (HomologicalComplex C c))

end HomologicalComplex

namespace StrictlyPerfect

/-- The zero complex of `𝒪_X`-modules is strictly perfect: no degree is non-zero, and the zero
module is a retract of `𝒪_X ^ 0`. -/
public theorem isStrictlyPerfect_zero {X : AlgebraicGeometry.RingedSpace.{u, u}} :
    IsStrictlyPerfect (0 : CochainComplex (OXMod.{u, u} X) ℤ) := by
  refine ⟨Set.Finite.subset Set.finite_empty fun i hi ↦ absurd ?_ hi, fun i ↦
    (isDirectSummandOfFiniteFree_iff_retract _).mpr ⟨0, ⟨⟨0, 0, ?_⟩⟩⟩⟩
  · exact HomologicalComplex.isZero_X_zero i
  · exact (HomologicalComplex.isZero_X_zero i).eq_of_src _ _

end StrictlyPerfect

end
