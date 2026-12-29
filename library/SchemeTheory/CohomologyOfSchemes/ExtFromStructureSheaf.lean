/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/ExtFromStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Extensions.ExtFromStructureSheaf
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# Morphisms out of the structure sheaf of a scheme compute sheaf cohomology

For a scheme `X` and a sheaf of `𝒪_X`-modules `ℱ` the group of morphisms
`𝒪_X ⟶ ℱ[i]` in the derived category of `𝒪_X`-modules is the sheaf cohomology `H^i(X, ℱ)`:

$$ \operatorname{Hom}_{D(\mathcal O_X)}(\mathcal O_X, \mathcal F[i]) = H^i(X, \mathcal F) . $$

The cohomology on the right is the one the development uses, the `i`-th right derived functor of
`SheafOfModules.evaluation X.ringCatSheaf (op ⊤)` valued in `Γ(X, 𝒪_X)`-modules, and for a
scheme over a field the same module read over the field is
`AlgebraicGeometry.cohomologyOverField`.

## Main results

* `AlgebraicGeometry.derivedHomStructureSheafEquivCohomology`:
  `Hom_{D(𝒪_X)}(𝒪_X, ℱ⟦i⟧) ≃+ H^i(X, ℱ)`.

## Implementation notes

A scheme is a ringed space, so both statements are
`DCAG.Cohomology.SpaceModules.derivedHomEquivModuleCohomology` at `R = X.ringCatSheaf` and
`U = ⊤`. Restriction of scalars along `k ≅ Γ(Spec k, 𝒪) ⟶ Γ(X, 𝒪_X)` does not change the
underlying additive group, which is why the second statement is the first one retyped.

The morphism group is `CategoryTheory.Abelian.zExt`, `Hom_{D(𝒪_X)}(𝒪_X[0], ℱ[0]⟦i⟧)`, taken at
`CategoryTheory.HasDerivedCategory.standard`: that is the model
`library/SchemeTheory/Varieties/EulerChar/Cohomology.lean` and the derived-duality
statements of [Stacks, Tag 0BS2] are written against. The cohomology side mentions no derived
category at all — `CategoryTheory.Functor.rightDerived` is computed from injective resolutions —
so the choice of model constrains only the left-hand side.

No `@[stacks]` attribute is placed; see the implementation notes of
`library/Preliminaries/CohomologyOnSites/Modules/ExtFromUnit.lean`.

## References

* [Stacks Project, Tag 0B3A](https://stacks.math.columbia.edu/tag/0B3A)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] HasExt.standard

/-- **Morphisms out of the structure sheaf in the derived category compute sheaf cohomology.**
For a scheme `X` and a sheaf of `𝒪_X`-modules `ℱ`, the group of morphisms `𝒪_X ⟶ ℱ[i]` in the
derived category of `𝒪_X`-modules is canonically `H^i(X, ℱ)`, the `i`-th right derived functor
of global sections. -/
public def derivedHomStructureSheafEquivCohomology (X : Scheme.{u}) (F : X.Modules) (i : ℕ) :
    Abelian.zExt (SheafOfModules.unit X.ringCatSheaf) F (i : ℤ) ≃+
      ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).obj F :=
  DCAG.Cohomology.SpaceModules.derivedHomEquivModuleCohomology X.ringCatSheaf F i

end AlgebraicGeometry

end
