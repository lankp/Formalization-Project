/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Modifications.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# The open complement of a subspace

## Main definitions

* `AlgebraicGeometry.Space.openComplement`: the sections of a presheaf on the big fppf site that lie
  in a subfunctor only over the empty scheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0AS2
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The open complement of a closed subspace `T`: a section lies in it if its restrictions that lie
in `T` are over the empty scheme. -/
def openComplement {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T : Subfunctor W) : Subfunctor W where
  obj U := {x | ∀ (A : (BigFppfOver B S hS)ᵒᵖ) (a : U ⟶ A),
    W.map a x ∈ T.obj A → IsEmpty ((BigFppfOver.toScheme B S hS).obj A.unop)}
  map i x hx A a ha := hx A (i ≫ a) (by simpa only [Functor.map_comp_apply] using ha)

end AlgebraicGeometry.Space

end
