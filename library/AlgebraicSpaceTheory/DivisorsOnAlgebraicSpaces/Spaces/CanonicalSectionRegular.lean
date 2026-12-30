/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CanonicalSectionRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Meromorphic.RegularSections

/-!
# The canonical section of an effective Cartier divisor is regular

Let `X` be an algebraic space over a scheme `S` and let `D ⊆ X` be an effective Cartier divisor,
so that its defining ideal sheaf `𝓘_D ⊆ 𝒪_X` is an invertible `𝒪_X`-module and
`𝒪_X(D) = 𝓘_D^{⊗ -1}` carries the canonical global section `1_D` of Stacks 0841.  Following
Stacks 0843 a global section of an `𝒪_X`-module is *regular* when multiplication by it is a
monomorphism from the structure sheaf; this file proves that `1_D` is regular, which is part (1)
of Stacks 0847.

## Main definitions

* `AlgebraicGeometry.Space.canonicalSectionHom` is multiplication by `1_D`, the morphism
  `𝒪_X ⟶ 𝒪_X(D)` whose monicity is the assertion that `1_D` is regular.
* `AlgebraicGeometry.Space.unitTensorPresheafIso` is the left unit constraint
  `𝒪_X ⊗ 𝓘_D ≅ 𝓘_D` of the tensor product of presheaves of `𝒪_X`-modules, and

## Implementation notes

Multiplication by `1_D` is monic because tensoring by the invertible sheaf `𝓘_D` is an
autoequivalence of `𝒪_X`-modules, hence reflects monomorphisms, and the tensored morphism is —
after the evaluation pairing `𝒪_X(D) ⊗ 𝓘_D ≅ 𝒪_X` of Stacks 0841 and the unit constraint
`𝒪_X ⊗ 𝓘_D ≅ 𝓘_D` — the inclusion `𝓘_D ⟶ 𝒪_X` of a sheaf submodule, which is monic for free.
So no local trivialization of `𝓘_D` is needed, and in particular the étale-local description of
a locally free module of rank one does not enter.

Both tensor products are taken at the level of presheaves of modules and then sheafified, as the
tensor product of sheaves of modules is in this library.  The comparison between the two levels is
`AlgebraicGeometry.Space.hom_ext_of_toSheafify`: a morphism out of a sheafification into a sheaf
is determined by its restriction along the unit of sheafification.  The relevant value of the
evaluation pairing on sections, `1_D ⊗ t ↦ t`, is read off from
`AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv_apply` and
`AlgebraicGeometry.Space.canonicalSection_apply`, which pin down `𝒪_X(D)` and `1_D` by that
pairing.

## References

* [Stacks Project, Tag 0847](https://stacks.math.columbia.edu/tag/0847)
* [Stacks Project, Tag 0841](https://stacks.math.columbia.edu/tag/0841)
* [Stacks Project, Tag 0843](https://stacks.math.columbia.edu/tag/0843)
* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open DCAG.SheafOfModules.Invertible

namespace AlgebraicGeometry.Space

universe u

/-! ### Multiplication by the canonical section -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (D : ClosedSubspaces B S hS X.1)
    (hD : IsEffectiveCartierDivisor B S hS X D)

/-! ### Passing from presheaves to sheaves -/

/-- A morphism of `𝒪_X`-modules out of a sheafification (the sealed sheafification
`DCAG.SheafOfModules.Invertible.structureSheafification` that ends the sheaf tensor product) is
determined by its restriction along the unit of sheafification. -/
theorem hom_ext_of_toSheafify {P : PresheafOfModules.{u}
    (DCAG.ringPresheaf (structureCommRings B S hS X))}
    {N : SheafOfModules.{u} (structureRingSheaf B S hS X)}
    {p q : (structureSheafification (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property).obj P ⟶ N}
    (h : (structureSheafificationAdjunction (structureCommRings B S hS X)
          (structureRingSheaf B S hS X).property).unit.app P ≫ p.val =
        (structureSheafificationAdjunction (structureCommRings B S hS X)
          (structureRingSheaf B S hS X).property).unit.app P ≫ q.val) :
    p = q :=
  ((structureSheafificationAdjunction (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property).homEquiv P N).injective h

end AlgebraicGeometry.Space

end
