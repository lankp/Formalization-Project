/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.LaurentAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-coherent sheaves on relative Proj: the sheaf attached to a quadruple

Let `S` be a scheme, `𝒜` a graded `𝒪_S`-algebra and `ℳ` a graded `𝒜`-module (Situation 01NN).
Tag 01O6 attaches to a quadruple `(d, f : T → S, L, ψ)` over a scheme `T`, as in Section 01NS,
the `𝒪_T`-module

`ℳ̃_T = (f^*ℳ^{(d)} ⊗_{f^*𝒜^{(d)}} (⨁_{n ∈ ℤ} L^{⊗ n}))₀`,

the degree-zero part of the tensor product of the graded `f^*𝒜^{(d)}`-modules `f^*ℳ^{(d)}` and
`⨁_{n ∈ ℤ} L^{⊗ n}`, the latter a graded `f^*𝒜^{(d)}`-algebra through `ψ`. This file constructs
that module.

The degree-`i` piece of a Veronese regrading `𝒜^{(d)}` is `𝒜_{id}`, so the pure tensors of
total degree zero form `⨁_{n ∈ ℤ} f^*ℳ_{nd} ⊗ L^{⊗ (-n)}`, and the degree-zero part of the
tensor product over `f^*𝒜^{(d)}` is the quotient of that direct sum by the balancing relations
`(x · a) ⊗ l = x ⊗ (ψ(a) · l)`, one for each pair of degrees. The quotient is realized as the
cokernel of a single morphism out of the direct sum of the bidegreewise relation summands.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting`: the map `ψ` of a quadruple, as a
  multiplicative, unit-preserving family `f^*𝒜_{id} ⟶ L^{⊗ i}`.

## Implementation notes

The target `⨁_{n ∈ ℤ} L^{⊗ n}` of `ψ` involves the negative tensor powers of `L`, so it is not
the tensor algebra `⨁_{n ≥ 0} L^{⊗ n}`; it is the Laurent algebra
`DCAG.SheafOfModules.TensorPower.laurentAlgebra` built from the coherent multiplication of
Tag 01CU. The source states `ψ` with target the tensor algebra and composes it in; the two
carry the same information, since the Laurent algebra agrees with the tensor algebra in
nonnegative degrees.

Surjectivity of the degree-one component of `ψ`, which Section 01NS also requires of a
quadruple, is deliberately **not** assumed: the formula of Tag 01O6 does not use it, so
assuming it would only weaken every statement here. The Veronese regrading is likewise not
built as a bundled graded algebra: only its homogeneous pieces `𝒜_{id}` and `ℳ_{nd}` and the
action between them occur in the formula, and they are indexed directly.

Everything is stated for the morphism of ringed spaces underlying a morphism of schemes, which
is the spelling in which the repository has the pullback of sheaves of modules
(`DCAG.PullbackTensorCoherence.pullbackFunctor`), its monoidality for the tensor product
sheaf of Tag 01CA and the comparison `f^*(X ⊗ Y) ≅ f^*X ⊗ f^*Y` of Tag 01CD. The abelian
structure and the coproducts, on the other hand, are available at Mathlib's
`AlgebraicGeometry.Scheme.Modules` spelling; `modulesAbelian` and `modulesHasCoproducts`
transport them, which is possible because the two types are equal by `rfl`.

## References

* [Stacks Project, Tag 01O6](https://stacks.math.columbia.edu/tag/01O6)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PresheafOfModules

open scoped TensorProduct

universe v u w

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-- Sheaves of modules on the ringed space of a scheme form an abelian category. This is the
instance of `AlgebraicGeometry.Scheme.Modules`, transported to the spelling
`DCAG.RingedSpace.structureRingSheaf` that the ringed-space pullback and the monoidal
structure of Tag 01CA use; the two types are equal by `rfl`. -/
@[instance_reducible]
def modulesAbelian (X : Scheme.{u}) :
    Abelian (SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :=
  inferInstanceAs (Abelian X.Modules)

/-- Sheaves of modules on the ringed space of a scheme have coproducts indexed by any type in
the lowest universe, transported to the `DCAG.RingedSpace.structureRingSheaf` spelling. -/
theorem modulesHasCoproducts (X : Scheme.{u}) :
    HasCoproducts.{0} (SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :=
  inferInstanceAs (HasCoproducts.{0} X.Modules)

attribute [local instance] modulesAbelian modulesHasCoproducts

variable {T S : Scheme.{u}}

/-- The morphism of ringed spaces underlying a morphism of schemes. -/
abbrev ringedSpaceHom (f : T ⟶ S) : T.toRingedSpace ⟶ S.toRingedSpace := f.toLRSHom.toShHom

/-- The sheaf condition on the structure presheaf of the ringed space of a scheme, in the form
the monoidal structure of Tag 01CA and the Laurent algebra take as an argument. -/
abbrev isSheafStruct (X : Scheme.{u}) :=
  (structureSheafRing X.toRingedSpace).property

variable (f : T ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
  (M : SheafOfModules.GradedModule.{u, u, u} A) (d : ℤ)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of all integral tensor powers of `L`, as a sheaf of
`ℤ`-graded `𝒪_T`-algebras. This is the target of the map `ψ` of a quadruple; it is not the
tensor algebra `⨁_{n ≥ 0} L^{⊗ n}`, because the formula of Tag 01O6 involves the negative
tensor powers as well. -/
abbrev laurent : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf T.toRingedSpace) :=
  laurentAlgebra T.toRingedSpace.presheaf (isSheafStruct T) L

/-- **The map `ψ` of a quadruple `(d, f : T → S, L, ψ)` of Section 01NS**: a homomorphism of
sheaves of graded algebras from the pullback `f^*𝒜^{(d)}` of the `d`-th Veronese regrading of
`𝒜` to the Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of `L`.

The degree-`i` piece of `𝒜^{(d)}` is `𝒜_{id}`, so the homogeneous components are the morphisms
`f^*𝒜_{id} ⟶ L^{⊗ i}`. The source states `ψ` with target the tensor algebra
`⨁_{n ≥ 0} L^{⊗ n}` and composes it into the Laurent algebra; the two formulations carry the
same information, since the Laurent algebra agrees with the tensor algebra in nonnegative
degrees.

The surjectivity of the degree-one component, which Section 01NS also requires of a quadruple,
is **not** assumed: the formula of Tag 01O6 does not use it, so assuming it would only weaken
every statement below. -/
structure Twisting where
  /-- The homogeneous components `f^*𝒜_{id} ⟶ L^{⊗ i}` of `ψ`. -/
  app (i : ℤ) : (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i
  /-- `ψ` is multiplicative: it carries the multiplication of `f^*𝒜^{(d)}`, i.e. the pullback of
  the multiplication of `𝒜`, to the multiplication of the Laurent algebra. -/
  app_mul (i j : ℤ) :
    MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
        app (i + j)
  /-- `ψ` preserves the distinguished degree-zero unit. -/
  app_one :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
        app 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
