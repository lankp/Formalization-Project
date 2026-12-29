/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/RestrictIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf

/-!
# The ideal sheaf and the conormal sheaf are local on the ambient space

Let `i : Z ⟶ X` be a morphism of ringed spaces, let `U` be an open subspace of `X` and write
`V = i⁻¹U`, so that `i` restricts to `i|_V : Z|_V ⟶ X|_U`
(`AlgebraicGeometry.RingedSpace.restrictHom`). This file proves two things:

* the ideal sheaf of `i|_V` is the restriction to `U` of the ideal sheaf of `i`, and
* the conormal sheaf of `i|_V` is the restriction to `V` of the conormal sheaf of `i`.

The second is the content of the first assertion of [Stacks Project, Tag 01R3] part (1), that
the conormal sheaf of an immersion does not depend on which open subscheme the immersion is
factored through as a closed immersion: two such opens are compared through their intersection,
and over the intersection both computations are the one carried out here. See the implementation
notes for what still separates this from the statement of that tag.

Both statements are *isomorphisms*, not equalities, and both come with the lemma that pins them
down: a bundled isomorphism whose type does not mention its characterisation asserts nothing by
itself.

## Main definitions

* `DCAG.ClosedImmersion.restrictPushforwardUnitIso` is the base-change square
  `(i_* 𝒪_Z)|_U ≅ (i|_V)_* 𝒪_{Z|V}` of
  `AlgebraicGeometry.RingedSpace.restrictPushforwardStructureModuleIso`, restated at the
  `structureSheafRing` types.

## Implementation notes

The ideal sheaf is a kernel, so the first statement needs restriction to be left exact
(`AlgebraicGeometry.RingedSpace.moduleRestrict_preservesFiniteLimits`) and needs the restriction
of the structure-sheaf map of `i` to be the structure-sheaf map of `i|_V`. The latter is exactly
how `AlgebraicGeometry.RingedSpace.restrictHom` was built, so it holds by `rfl`; the rest is the
universal property of the kernel.

The two morphisms are written out with `CategoryTheory.Limits.kernel.lift` and the round trips
are checked by cancelling a monomorphism, rather than assembling
`CategoryTheory.Limits.PreservesKernel.iso`, `CategoryTheory.Limits.kernelIsoOfEq` and
`CategoryTheory.Limits.kernelCompMono` into a composite isomorphism. The composite exists and is
the same isomorphism, but its pinning lemma is then out of reach of `rw`: the object
`(moduleRestrict X U).obj (SheafOfModules.unit (structureSheafRing X))` and the structure sheaf
`SheafOfModules.unit (structureSheafRing (X|U))` of the open subspace are definitionally but not
syntactically equal, so a goal mentioning both is not type-correct at `implicit` transparency
and no rewrite motive can be built. Stating the two morphisms directly keeps every step either
`rfl`, a `CategoryTheory.Limits.kernel.lift_ι`, or an `Eq.trans` chain checked at default
transparency.

**Nothing here carries a `01R3` attribute.** What [Stacks Project, Tag 01R3] part (1) asserts is
that for an immersion `j : Z ⟶ X` of *schemes* and an open `U ⊆ X` through which `j` factors as
a closed immersion `j' : Z ⟶ U`, the conormal sheaf of `j` — defined through the factorization
over `X ∖ ∂Z` — is `(j')^* ℐ_{j'}`. That tag is proved in
`StacksFrontier.AlgebraicGeometry.Conormal.OpenFactorization`, but *not* by transporting
`restrictConormalSheafIso`: doing so would need the comparison of `↥U` with
`↥(j.coborderRange.ι ⁻¹ᵁ U)`, which are homeomorphic but not equal, together with
`Z|_⊤ ≅ Z` for the preimage of `U` in `Z`. Conjugating the structure-sheaf map of `j' ≫ ι_U`
along `ι_U` instead keeps every object in the vocabulary the tag is stated in and needs neither
comparison; see that module's docstring. The statements here are the ambient-locality form of
the same fact and are what a *second* open subspace would be compared through.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction 
open AlgebraicGeometry AlgebraicGeometry.RingedSpace

namespace DCAG.ClosedImmersion

universe u

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X) (U : Opens X.carrier)

/-! ### The ideal sheaf is local on the ambient space -/

/-- The inclusion of an ideal sheaf into the structure sheaf is a monomorphism: it is a
`CategoryTheory.Limits.kernel.ι`. -/
theorem mono_idealSheafι {W W' : RingedSpace.{u, u}} (j : W ⟶ W') : Mono (idealSheafι j) :=
  inferInstanceAs (Mono (kernel.ι (structureSheafModuleHom j)))

end DCAG.ClosedImmersion

end
