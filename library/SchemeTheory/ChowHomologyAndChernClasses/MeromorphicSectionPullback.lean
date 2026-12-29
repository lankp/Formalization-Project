/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/MeromorphicSectionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction

/-!
# The pullback of a meromorphic section, in the generic-stalk model

Let `p : X ⟶ Y` be a morphism of schemes and let `L` be an `𝒪_Y`-module. For a point `x` of `X`
the stalk of the pullback at `x` is the base change of the stalk of `L` at `p(x)` along the
germ map `𝒪_{Y, p x} → 𝒪_{X, x}` ([Stacks, Tag 0098](https://stacks.math.columbia.edu/tag/0098)),
and the element `1 ⊗ m` of that base change is the **pullback of a stalk element**
`m ∈ L_{p x}`. This file constructs that map, `DCAG.Divisors.pullbackStalk`, and the three
facts about it that the order-of-vanishing calculus of
`StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder` needs:

* it carries germs to germs, the germ of `m` over `V` going to the germ of the pullback of a
  section over `p⁻¹V`;
* it is semilinear over the germ map `𝒪_{Y, p x} → 𝒪_{X, x}`;
* it carries a stalk basis to a stalk basis, because the base change of a free rank-one module
  is free of rank one.

In the generic-stalk model a meromorphic section of `L` on an integral scheme is an element of
the stalk `L_{η_Y}` at the generic point (see the module documentation of
`StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder`). A dominant morphism of integral schemes
takes `η_X` to `η_Y`, so `pullbackStalk` at `x = η_X`, transported along that equality, is the
**pullback of a meromorphic section** `DCAG.Divisors.genericStalkPullback`; it is semilinear
over the extension of function fields `AlgebraicGeometry.dominantFunctionFieldMap p`.

The result these are for is the last of them, `DCAG.Divisors.IsCoordinateAt.pullback`: if the
rational function `a` expresses the meromorphic section `s` in terms of a basis of `L_{p x}`,
then its image in `R(X)` expresses `p^*s` in terms of a basis of `(p^*L)_x`. That is the
coordinate identification the proof of
[Stacks, Tag 02ST](https://stacks.math.columbia.edu/tag/02ST) performs when it compares
`div_{p^*L}(p^*s)` with `div_L(s)` fibre by fibre.

## Main definitions

* `DCAG.Divisors.pullbackStalkBaseChange` — the chosen base-change equivalence
  `(p^*L)_x ≃ 𝒪_{X, x} ⊗_{𝒪_{Y, p x}} L_{p x}` of Stacks 0098, at the `Scheme.Modules`
  spelling.
* `DCAG.Divisors.pullbackStalk` — `m ↦ 1 ⊗ m`, the map `L_{p x} → (p^*L)_x`.

## Main results

* `DCAG.Divisors.pullbackStalk_germ`, `DCAG.Divisors.pullbackStalk_smul` and
  `DCAG.Divisors.IsStalkBasis.pullbackStalk` — the three facts listed above.

## What this is not

No declaration here carries a Stacks attribute. Stacks 0098 is carried by
`RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv`, which is what
`DCAG.Divisors.pullbackStalkBaseChange` chooses an equivalence from; the rest is the
bookkeeping that Tag 02ST's proof needs and is not itself a tagged statement.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
* [Stacks Project, Tag 02ST](https://stacks.math.columbia.edu/tag/02ST)
* [Stacks Project, Tag 0CC1](https://stacks.math.columbia.edu/tag/0CC1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

universe u

namespace DCAG.Divisors

/-! ### The stalk of a pullback as a base change -/

variable {X Y : Scheme.{u}}

/-- **Stacks 0098 at the `Scheme.Modules` spelling.** A chosen linear equivalence between the
stalk of `p^*L` at `x` and the base change of the stalk of `L` at `p(x)` along the germ map
`𝒪_{Y, p x} → 𝒪_{X, x}`, pinned down by `DCAG.Divisors.pullbackStalkBaseChange_germ`.

This is `RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv` for the underlying
morphism of ringed spaces; no transport is needed, the two spellings of the pullback agreeing by
`rfl`. The equivalence is unique, being determined on the germs of pullbacks of sections, which
span the stalk; uniqueness is not needed below and is not proved. -/
def pullbackStalkBaseChange (p : X ⟶ Y) (L : Y.Modules) (x : X) :
    letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
      (p.stalkMap x).hom.toAlgebra
    ((Scheme.Modules.pullback p).obj L).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x) ⊗[Y.presheaf.stalk (p.base x)] L.presheaf.stalk (p.base x) :=
  letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
    (p.stalkMap x).hom.toAlgebra
  (RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    p.toLRSHom.toShHom L x).choose

/-- **The characterization of `DCAG.Divisors.pullbackStalkBaseChange`:** the germ at `x` of the
pullback of a section `a` of `L` over `V` goes to `1 ⊗ (germ of a at p(x))`. -/
theorem pullbackStalkBaseChange_germ (p : X ⟶ Y) (L : Y.Modules) (x : X) (V : Y.Opens)
    (hx : p.base x ∈ V) (a : Γ(L, V)) :
    letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
      (p.stalkMap x).hom.toAlgebra
    pullbackStalkBaseChange p L x
        (((Scheme.Modules.pullback p).obj L).presheaf.germ (p ⁻¹ᵁ V) x hx
          (pullbackUnitSections p L V a)) =
      (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (p.base x)]
        L.presheaf.germ V (p.base x) hx a :=
  (RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    p.toLRSHom.toShHom L x).choose_spec V hx a

/-! ### The pullback of a stalk element -/

/-- **The pullback of an element of the stalk of `L` at `p(x)`**, an element of the stalk of
`p^*L` at `x`: the element `1 ⊗ m` of the base change, read through
`DCAG.Divisors.pullbackStalkBaseChange`. -/
def pullbackStalk (p : X ⟶ Y) (L : Y.Modules) (x : X) (m : L.presheaf.stalk (p.base x)) :
    ((Scheme.Modules.pullback p).obj L).presheaf.stalk x :=
  letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
    (p.stalkMap x).hom.toAlgebra
  (pullbackStalkBaseChange p L x).symm
    ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (p.base x)] m)

/-- **The pullback of a stalk element carries germs to germs.** The germ at `p(x)` of a section
`a` of `L` over `V` pulls back to the germ at `x` of the pullback of `a`, a section of `p^*L`
over `p⁻¹V`. -/
theorem pullbackStalk_germ (p : X ⟶ Y) (L : Y.Modules) (x : X) (V : Y.Opens)
    (hx : p.base x ∈ V) (a : Γ(L, V)) :
    pullbackStalk p L x (L.presheaf.germ V (p.base x) hx a) =
      ((Scheme.Modules.pullback p).obj L).presheaf.germ (p ⁻¹ᵁ V) x hx
        (pullbackUnitSections p L V a) :=
  let : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
    (p.stalkMap x).hom.toAlgebra
  (LinearEquiv.symm_apply_eq _).2 (pullbackStalkBaseChange_germ p L x V hx a).symm

end DCAG.Divisors

end
