/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePushforwardQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePushforwardFiniteType

/-!
# The direct image along a finite morphism

The direct image along a finite morphism of algebraic spaces preserves quasi-coherence.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of a quasi-coherent module along a finite morphism of algebraic spaces is
quasi-coherent. -/
theorem isQuasicoherentOnSite_smallBaseChangeModulePushforward
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsFinite B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hqc : F.IsQuasicoherentOnSite) :
    ((smallBaseChangeModulePushforward B S hS f
      (relativelyRepresentable_hom_of_isFinite B S hS f hf)).obj F).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_smallBaseChangeModulePushforward_of_isAffineHom f _ hf.isAffineHom hqc

end AlgebraicGeometry.Space

end
