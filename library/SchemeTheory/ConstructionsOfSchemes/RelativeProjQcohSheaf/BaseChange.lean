/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackCompMonoidal
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple

/-!
# Base change for the relative Proj functor

Let `S` be a scheme and `𝒜` a quasi-coherent graded `𝒪_S`-algebra (Situation 01NN), fix an
integer `d`, and let `F_d` be the functor of strict equivalence classes of quadruples of
Section 01NS. For a morphism of base schemes `g : S' ⟶ S` put `𝒜' = g^*𝒜` and let `F'_d` be the
functor of `(S', 𝒜')`. Tag 01NT asserts a canonical isomorphism
`F'_d ≅ h_{S'} ×_{h_S} F_d` of functors on `Sch^{opp}`.

The whole of the source's proof is one identification. A quadruple `(d, f' : T → S', L, ψ')`
for `(S', 𝒜')` and a quadruple `(d, f, L, ψ)` for `(S, 𝒜)` together with a factorization
`f = g ∘ f'` carry the same data, because

`(f')^*(𝒜')^{(d)} = (f')^*g^*(𝒜^{(d)}) = f^*𝒜^{(d)}`,

and `L` and `ψ` are simply carried across. This file **constructs** that identification: it is
`DCAG.PullbackCompMonoidal.comparisonIso`, which is an isomorphism — not an isomorphism
obtained from an existence statement, and not a `Nonempty` — and the bijection it induces on
the degreewise components of the map `ψ` of a quadruple is constructed from it.

Note that base change moves only the **source** of `ψ`. The invertible module `L` of a
quadruple lives on the test scheme `T`, which does not move, so the Laurent algebra
`⨁_{n ∈ ℤ} L^{⊗ n}` that is the target of `ψ` is literally the same object on both sides. This
is why the identification above is all that the correspondence of quadruples needs.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.baseAlgebra`: **the base-changed graded
  algebra `𝒜' = g^*𝒜`** of Tag 01NT, the degreewise pullback of `𝒜` along `g` with the pulled
  back multiplication and unit.

## Implementation notes

`𝒜' = g^*𝒜` is taken **literally**: `baseAlgebra g 𝒜` is the pulled-back sheaf of graded
algebras, so no hypothesis relating `𝒜'` to `𝒜` is assumed anywhere below. A formulation that
instead took a degreewise comparison of `𝒜'` with `g^*𝒜` as a hypothesis, with its
compatibility with multiplication and unit among the hypotheses, would be assuming what
`veroneseBaseChangeIso_tensor` and `veroneseBaseChangeIso_unit` prove.

Of the two pullbacks of a sheaf of graded algebras in the repository the one used here is
`DCAG.RingedSpace.pullbackGradedAlgebra`, whose multiplication is the pulled-back **bilinear
map on sections** and which is characterised by
`DCAG.RingedSpace.pullbackGradedAlgebra_mul_pullbackUnit`. The other,
`DCAG.PullbackGradedAlgebra.pullbackGradedAlgebra`, has the same pieces but takes its
multiplication from `DCAG.PullbackGradedAlgebra.pullbackMul`, i.e. from the monoidal
structure `pullbackStrictMonoidal`; see "Not done here".

The two spellings `ringedSpaceHom f' ≫ ringedSpaceHom g` and `ringedSpaceHom (f' ≫ g)` of the
morphism of ringed spaces underlying the composite are equal by `rfl`, so
`veroneseBaseChangeIso` is stated at the second, which is the one a quadruple over `f' ≫ g` is
indexed by, and `DCAG.PullbackCompMonoidal.comparisonIso` is accepted at it directly.

## Not done here

* **The isomorphism of functors is not constructed here**, and neither is the induced bijection
  on quadruples. Both are built from the material of this file in
  `SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChangeFunctor`: the bijection of
  quadruples is `...BaseChangeFunctor.Quadruple.baseChangeEquiv` and the isomorphism of functors
  is `...BaseChangeFunctor.Fd.isLimitBaseChangeCone` together with
  `...BaseChangeFunctor.Fd.baseChangePullbackIso`. The two inputs that construction needs beyond
  what is proved here are the identification of the multiplication and of the unit of
  `baseAlgebra g 𝒜` with the pullbacks of those of `𝒜` through the comparison of Tag 01CD and
  through the structure-sheaf comparison, which are `...BaseChangeFunctor.baseMul_eq` and
  `baseOne_eq`; they are proved on the pullback-unit images of the local sections, by
  `DCAG.PullbackTensorCoherence.pullback_tensor_hom_ext` and `pullback_hom_ext`, so neither
  the multiplicativity of the comparison on stalks for an iterated pullback nor the
  identification of the tensorator of
  `DCAG.PullbackGradedAlgebra.pullbackStrictMonoidal` with the inverse of the comparison of
  Tag 01CD — which `Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence` still
  records as an open dedup — is needed.
* No universe generality beyond `Scheme.{u}` with modules in `u`, inherited from
  `SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple` and ultimately from
  `RingedSpaceModuleAdjunction.modulePullback`. Nothing is narrowed relative to the imports.
* Quasi-coherence of `𝒜` is not used, exactly as in Section 01NS's treatment of quadruples.

## References

* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S S' T : Scheme.{u}}

/-- **Stacks Project, Tag 01NT.** The base-changed graded algebra `𝒜' = g^*𝒜` along a morphism
`g : S' ⟶ S` of base schemes: its homogeneous pieces are the pullbacks of those of `𝒜`, and its
multiplication and unit are the pullbacks of those of `𝒜`. -/
def baseAlgebra (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S'.toRingedSpace) :=
  DCAG.RingedSpace.pullbackGradedAlgebra (ringedSpaceHom g) A

/-- The degree `n` piece of `g^*𝒜` is the pullback `g^*𝒜_n` of the degree `n` piece of `𝒜`. -/
@[simp] theorem baseAlgebra_piece (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (n : ℤ) :
    (baseAlgebra g A).piece n = (pullbackFunctor (ringedSpaceHom g)).obj (A.piece n) :=
  rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
