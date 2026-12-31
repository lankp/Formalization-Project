/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Relative

/-!
# Relatively finitely presented sheaves of modules

## Main definitions

* `AlgebraicGeometry.IsFinitelyPresentedRelative`: finite presentation of a sheaf of modules
  relative to a morphism of schemes.

## References

* [Stacks Project, Tag 05H1](https://stacks.math.columbia.edu/tag/05H1)
* [Stacks Project, Tag 09TD](https://stacks.math.columbia.edu/tag/09TD)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A sheaf of modules `M` on `X` is finitely presented relative to `S` if there are affine opens
`V` that cover `S`, and for each of them affine opens `U` that cover its inverse image, such that
`Γ(M, U)` is finitely presented relative to `Γ(S, V)`. -/
@[stacks 05H1]
abbrev IsFinitelyPresentedRelative {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ (J : Type u) (V : J → S.Opens), IsOpenCover V ∧ (∀ j, IsAffineOpen (V j)) ∧
    ∀ j, ∃ (I : Type u) (U : I → X.Opens) (hU : (⨆ i, U i) = f ⁻¹ᵁ (V j)),
      (∀ i, IsAffineOpen (U i)) ∧
        ∀ i,
          letI : Algebra Γ(S, V j) Γ(X, U i) :=
            (f.appLE (V j) (U i) ((le_iSup U i).trans hU.le)).hom.toAlgebra;
          Module.FinitePresentationRel Γ(S, V j) Γ(X, U i) Γ(M, U i)

end AlgebraicGeometry
