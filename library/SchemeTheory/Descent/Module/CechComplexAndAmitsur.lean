/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/CechComplexAndAmitsur.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Sites.Cohomology.Cech.CoproductRefinement
public import SchemeTheory.EtaleCohomology.Descent.Module.AmitsurAcyclic

/-!
# The Čech complex of a covering and the Amitsur complex `s((A/R)_• ⊗_R M)`

Let `R → A` be a map of commutative rings and let `M` be an `R`-module. The complex
`s((A/R)_• ⊗_R M)` of Stacks Section 023F is the alternating coface map complex of the
cosimplicial module `(A/R)_• ⊗_R M`, that is, the Amitsur cochain complex
`A ⊗_R M → A ⊗_R A ⊗_R M → ⋯` *without* the augmentation term `M`. The extended complex
`AlgebraicTopology.amitsurExtendedCochainComplex` is its augmentation by `M`, so the acyclicity of
the extended complex says exactly that `s((A/R)_• ⊗_R M)` is exact in every *positive* degree when
`R → A` is faithfully flat.

This file proves the two steps of Stacks 03FJ which do not depend on the geometry of a site of
schemes:

* the reduction of the Čech complex of a finite family `{U_i → U}` to the Čech complex of the
  one-element family `{∐ U_i → U}`, the abstract form of Stacks 03FI (3), as an isomorphism of
  complexes; and
* the passage from an isomorphism `Č^•(𝒰, ℱ) ≅ s((A/R)_• ⊗_R M)` to the vanishing
  `Ȟ^p(𝒰, ℱ) = 0` for `p ≥ 1`.

The identification of `Γ(V ×_U ⋯ ×_U V, ℱ^a)` with `A ⊗_R ⋯ ⊗_R A ⊗_R M`, compatibly with the
differentials, is taken as a hypothesis: either as an isomorphism of complexes or as an
isomorphism of cosimplicial objects for the one-element family.

## Main definitions

* `DCAG.Descent.amitsurCochainComplex` is `s((A/R)_• ⊗_R M)`.

## Main results

* `DCAG.Descent.exactAt_amitsurCochainComplex_succ` and
  `DCAG.Descent.isZero_homology_amitsurCochainComplex_succ`: for `A` faithfully flat over
  `R`, the complex `s((A/R)_• ⊗_R M)` is exact in every positive degree.

## Implementation notes

The Čech complex of a `PreZeroHypercover.{w}` is formed in a category with `w`-indexed products,
so the coefficient category of the statements combining the two sides is
`ModuleCat.{max u v w} R` for `R : Type u`, `A : Type v` and `M : Type w`, with the family indexed
in `Type (max u v w)`. The purely Čech-theoretic statements leave the coefficient category
arbitrary.

## References

* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
* [Stacks Project, Tag 03FI](https://stacks.math.columbia.edu/tag/03FI)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v v' u u'

namespace DCAG.Descent

variable (R : Type u) (A : Type v) (M : Type w) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- The complex `s((A/R)_• ⊗_R M)` of Stacks Section 023F: the alternating coface map complex
of the cosimplicial module `(A/R)_• ⊗_R M`, indexed so that its degree-`p` term is
`(A/R)_p ⊗_R M`, i.e. the `(p + 1)`-fold tensor power of `A` over `R` tensored with `M`. -/
noncomputable def amitsurCochainComplex : CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  (alternatingCofaceMapComplex (ModuleCat.{max u v w} R)).obj (amitsurAugmentation R A M).right

/-- **The complex `s((A/R)_• ⊗_R M)` is exact in every positive degree** when `A` is a
faithfully flat `R`-algebra. -/
theorem exactAt_amitsurCochainComplex_succ [Module.FaithfullyFlat R A] (p : ℕ) :
    (amitsurCochainComplex R A M).ExactAt (p + 1) := by
  have h := (HomologicalComplex.acyclic_iff _).1
    (amitsurExtendedCochainComplex_acyclic_of_faithfullyFlat R A M) (p + 2)
  rw [HomologicalComplex.exactAt_iff' _ (p + 1) (p + 2) (p + 3) (by simp) (by simp)] at h
  rwa [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp)]

end DCAG.Descent

end
