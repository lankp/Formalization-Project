/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TensorComplex/ExactFunctor/IsTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent
import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.LeftMappingCone
import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.RightMappingCone
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor product with a fixed complex is a triangulated functor

Let $C$ be a preadditive monoidal category with additive tensor product, and let $G$ be a complex in
$C$.  The functors $F \mapsto \operatorname{Tot}(G \otimes F)$ and
$F \mapsto \operatorname{Tot}(F \otimes G)$ on the homotopy category are triangulated.

## Main results

* `CochainComplex.exists_isTriangulated_tleft`: the functor $\operatorname{Tot}(G \otimes -)$.
* `CochainComplex.exists_isTriangulated_tright`: the functor $\operatorname{Tot}(- \otimes G)$.

## References

* [Stacks Project, Tag 06Y8](https://stacks.math.columbia.edu/tag/06Y8)
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace CochainComplex

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [HasBinaryBiproducts C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [∀ (K₁ K₂ : CochainComplex C ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (curriedTensor C) (ComplexShape.up ℤ)]

/-- For a complex $G$ the functor $F \mapsto \operatorname{Tot}(G \otimes F)$ on the homotopy
category is triangulated, with the isomorphisms
$\operatorname{Tot}(G \otimes F[1]) \cong \operatorname{Tot}(G \otimes F)[1]$. -/
@[stacks 06Y8, sga "4 XVII 7.3.3" "special case"]
theorem exists_isTriangulated_tleft (G : CochainComplex C ℤ) :
    ∃ e : (CochainComplex.tleft G).CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (CochainComplex.tleft G) e _ _ _ _ _ _ _ _ :=
  let := CochainComplex.tleftCommShift G
  ⟨this, ⟨CochainComplex.tleft_mapTriangle_distinguished G⟩⟩

/-- For a complex $G$ the functor $F \mapsto \operatorname{Tot}(F \otimes G)$ on the homotopy
category is triangulated, with the isomorphisms
$\operatorname{Tot}(F[1] \otimes G) \cong \operatorname{Tot}(F \otimes G)[1]$. -/
@[stacks 06Y8, sga "4 XVII 7.3.3" "special case"]
theorem exists_isTriangulated_tright (G : CochainComplex C ℤ) :
    ∃ e : (CochainComplex.tright G).CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (CochainComplex.tright G) e _ _ _ _ _ _ _ _ :=
  let := CochainComplex.trightCommShift G
  ⟨this, ⟨CochainComplex.tright_mapTriangle_distinguished G⟩⟩

end CochainComplex

end
