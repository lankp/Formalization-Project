/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalenceDefs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Length
public import Mathlib.Topology.Sober
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The cycle associated to a closed subscheme

Let `X` be a scheme locally of finite type over the base scheme `S` of chapter 42 and let
`i : Z ⟶ X` be a closed immersion. Each irreducible component of `Z` carries a multiplicity: at
its generic point `ξ` the stalk `𝒪_{Z,ξ}` is a module over `𝒪_{X,i ξ}` of finite length, and
that length is `m_{Z,ξ}`. The cycle associated to `Z` in dimension `k` is
`[Z]_k = ∑ m_{Z,ξ} [closure {i ξ}]`, the sum running over those components whose image has
delta-dimension `k`.

Local finiteness of this family of coefficients is exactly Stacks 0BE1: on a locally Noetherian
scheme the images of the irreducible components of a closed subscheme form a locally finite
family, and the generic points of the components inject into the components
(`TopologicalSpace.genericPoints.component_injective`), so the coefficient function has locally
finite support.

Stacks 02QU bounds the delta-dimension of `Z` by `k`; that bound is not needed to construct the
cycle, and the construction below is given for every `k`, so the bounded case is a special case.

## Main definitions

* `DCAG.Chow.componentMultiplicity` — the multiplicity `m_{Z,ξ}` of an irreducible component
  of a closed subscheme (Stacks 02QU, part (1)).

## Implementation notes

A closed subscheme is represented by a closed immersion `i : Z ⟶ X`, and the generic points of
its irreducible components by Mathlib's `TopologicalSpace.genericPoints Z`. The module structure
making `𝒪_{Z,ξ}` an `𝒪_{X,i ξ}`-module is restriction of scalars along the stalk map of `i`.
`Module.length` is `ℕ∞`-valued, and `ENat.toNat` lands the multiplicity in `ℤ`; on a component
of a closed subscheme of a locally Noetherian scheme the length is finite, so no information is
lost.

## References

* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 0BE1](https://stacks.math.columbia.edu/tag/0BE1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-- **Stacks 02QU.** The multiplicity of an irreducible component of a closed subscheme,
computed at its generic point as the length of the stalk of the subscheme over the stalk of the
ambient scheme. -/
@[stacks 02QU "part (1): multiplicity"]
def componentMultiplicity {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (ξ : genericPoints Z) : ℤ :=
  letI : Module (X.presheaf.stalk (i ξ.1)) (Z.presheaf.stalk ξ.1) :=
    Module.compHom (Z.presheaf.stalk ξ.1) (i.stalkMap ξ.1).hom
  (Module.length (X.presheaf.stalk (i ξ.1)) (Z.presheaf.stalk ξ.1)).toNat

end DCAG.Chow
