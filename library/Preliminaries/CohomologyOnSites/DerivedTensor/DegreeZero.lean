/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex

/-!
# The degree-zero cohomology of a derived tensor product of two modules

Let `(C, O)` be a ringed site and let `A` and `B` be sheaves of `O`-modules. The canonical map

`A[0] ⊗^𝐋_O B[0] ⟶ Tot(A[0] ⊗_O B[0])`

of [Stacks, Tag 06YU] from the derived to the ordinary total tensor product induces an isomorphism
on cohomology in degree zero: `H⁰(A ⊗^𝐋 B) = A ⊗_O B`. This is the degree-zero case of the
identification of `H^{-i}(A ⊗^𝐋 B)` with `Tor_i(A, B)`, and it holds because the tensor product
is right exact.

## Main results

* `HomologicalComplex.isIso_homologyMap_mapHomologicalComplex_zero`: a right exact functor
  applied degreewise to a morphism of complexes vanishing in positive degrees preserves the
  property of inducing an isomorphism on cohomology in degree zero.

## Implementation notes

Resolve `A[0]` by a complex `F` of flat modules vanishing in positive degrees, by
[Stacks, Tag 05T7]; it is K-flat by [Stacks, Tag 06YQ], so the canonical map at `F` is
invertible, and by naturality the canonical map at `A[0]` is invertible on `H⁰` exactly when
`Tot(F ⊗ B[0]) ⟶ Tot(A[0] ⊗ B[0])` is. That map is `- ⊗ B` applied degreewise to the resolution
`F ⟶ A[0]`, and on complexes vanishing in positive degrees the cohomology in degree zero is a
cokernel, which the right exact `- ⊗ B` preserves.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 05T7](https://stacks.math.columbia.edu/tag/05T7)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace HomologicalComplex

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] (G : A ⥤ B)
  [G.Additive] [PreservesFiniteColimits G]

/-- **A right exact functor preserves the cohomology in degree zero of a complex vanishing in
positive degrees**, compatibly with morphisms: if `f : K ⟶ L` induces an isomorphism on `H⁰`,
so does `G` applied degreewise to `f`. In degree zero such a complex has zero outgoing
differential, so its cohomology is the cokernel of the incoming one, which `G` preserves. -/
lemma isIso_homologyMap_mapHomologicalComplex_zero {K L : CochainComplex A ℤ} (f : K ⟶ L)
    [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] [IsIso (homologyMap f 0)] :
    IsIso (homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0) := by
  have key (M : CochainComplex A ℤ) [M.IsStrictlyLE 0] : G.PreservesLeftHomologyOf (M.sc 0) :=
    G.preservesLeftHomology_of_zero_g (M.sc 0)
      ((M.isZero_of_isStrictlyLE 0 _ (by simp)).eq_of_tgt _ _)
  have := key K
  have := key L
  have e : homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0 ≫
      ((L.sc 0).mapHomologyIso G).hom = ((K.sc 0).mapHomologyIso G).hom ≫
        G.map (homologyMap f 0) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor A (ComplexShape.up ℤ) 0).map f) G
  have : IsIso (homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0 ≫
      ((L.sc 0).mapHomologyIso G).hom) := by
    rw [e]
    have h2 : IsIso (G.map (homologyMap f 0)) := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (by convert h2 using 0; exact Iff.rfl)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom _) this

end HomologicalComplex

end
