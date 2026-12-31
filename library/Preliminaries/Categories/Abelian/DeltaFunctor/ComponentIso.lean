/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedEffaceability/EffaceabilityInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic

/-!
# The components of an isomorphism of δ-functors

## Main definitions

* `CategoryTheory.DeltaFunctor.appIso`: the isomorphism of functors in degree $n$ which an
  isomorphism of δ-functors gives.

## References

* [Stacks Project, Tag 010R](https://stacks.math.columbia.edu/tag/010R)
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.DeltaFunctor

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B]

/-- The component in degree $n$ of an isomorphism of δ-functors. -/
@[simps]
def appIso {F G : DeltaFunctor A B} (α : F ≅ G) (n : ℕ) : F.functor n ≅ G.functor n where
  hom := α.hom.app n
  inv := α.inv.app n
  hom_inv_id := congrArg (fun h : F ⟶ F ↦ h.app n) α.hom_inv_id
  inv_hom_id := congrArg (fun h : G ⟶ G ↦ h.app n) α.inv_hom_id

end CategoryTheory.DeltaFunctor

end
