/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicArtinRees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.ComparisonInjectivity
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.PropertiesOfSchemes.FreeSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaf-level Artin–Rees and injectivity on formal sections

Let `X` be a quasi-compact locally Noetherian scheme, `I` a quasi-coherent ideal sheaf and
`f : M ⟶ N` a monomorphism of coherent modules. The Artin–Rees lemma, applied on each member of
a finite affine cover, produces a single `c` with `M ⊓ I ^ (n + c) N ≤ I ^ n M` for every `n`.
Consequently the induced map of inverse systems `Γ(X, M / I ⁿ M) ⟶ Γ(X, N / I ⁿ N)` is injective
on the inverse limits: a compatible family killed by it is killed at every level, because its
level `n + c` term is killed already at level `n`.

For `X = Spec(A) ∖ V(𝔞)` this is the injectivity of the left-hand vertical map of the ladder of
Stacks 0H48 on the limit side.

## Implementation notes

The constant is uniform only over a chosen finite affine cover, not over every affine open: the
Artin–Rees constant of a smaller affine open is not controlled by that of a larger one without a
flat base-change argument. That suffices, because the conclusion is about sections over `⊤`, and
a section of a sheaf vanishes as soon as it vanishes on a cover.

Injectivity on sections of a monomorphism is obtained from the evaluation functor, which
preserves finite limits; `AlgebraicGeometry.Scheme.Modules` is a `def` for
`SheafOfModules X.ringCatSheaf`, so the monomorphism hypothesis is transported by hand between
the two separately declared category instances, as elsewhere in this subtree.

## References

* [Stacks Project, Tag 00IN](https://stacks.math.columbia.edu/tag/00IN)
* [Stacks Project, Tag 0H48](https://stacks.math.columbia.edu/tag/0H48)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules (sectionsLinearMap)

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

variable {X : Scheme.{u}}

/-! ### Artin–Rees on an affine open -/

/-- A monomorphism of modules on a scheme is injective on the sections over every open:
evaluation at an open preserves finite limits, hence monomorphisms, and a monomorphism of
modules over a ring is an injective map. -/
theorem app_injective_of_mono {M N : X.Modules} (f : M ⟶ N) (hf : Mono (C := X.Modules) f)
    (U : X.Opens) : Function.Injective (f.app U) := by
  let T : X.Modules ⥤ ModuleCat Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
  have : PreservesFiniteLimits T :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op U)
  exact (ModuleCat.mono_iff_injective (T.map f)).1 (preserves_mono_of_preservesLimit T f)

end DCAG.Algebraization

end
