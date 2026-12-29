/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/TermwiseTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.InvertibleTwistDerived

/-!
# The derived twist by an invertible module, as a single isomorphism

`DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleIso` identifies
`K ⊗^𝐋_{𝒪_X} L[0]` with the class of the total tensor complex `Tot(K ⊗ L[0])`, and
`DCAG.AmpleNonvanishing.totalTensorSingleIso` identifies that total complex with the termwise
twist `p ↦ K^p ⊗_{𝒪_X} L`. This file names the termwise twist and composes the two, identifying
the derived twist `K ⊗^𝐋_{𝒪_X} L[0]` with the complex whose degree-`p` term is `K^p ⊗ L`.

## Main definitions

* `DCAG.AmpleNonvanishing.termwiseTwist`: the complex `p ↦ K^p ⊗_{𝒪_X} L`.

## References

* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

namespace DCAG.AmpleNonvanishing

/-- **The termwise twist of a complex by a module**, the complex `p ↦ K^p ⊗_{𝒪_X} L` with the
differentials of `K` tensored with the identity. No hypothesis on `L`. -/
def termwiseTwist (X : Scheme.{u}) (L : X.Modules) (K : DCAG.Duality.TensorComplex X) :
    DCAG.Duality.TensorComplex X :=
  CochainComplex.KFlatBifunctor.rowComplex
    (DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf) K L

/-- **The total tensor complex against a module in degree zero is the termwise twist**, at the
name `DCAG.AmpleNonvanishing.termwiseTwist`. -/
def totalTensorSingleTermwiseIso (X : Scheme.{u}) (L : X.Modules)
    (K : DCAG.Duality.TensorComplex X) :
    DCAG.Duality.totalTensorComplex K
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L) ≅ termwiseTwist X L K :=
  totalTensorSingleIso X L K

end DCAG.AmpleNonvanishing

end
