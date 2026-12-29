/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerived/CechIsTheDerivedFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable

/-!
# Čech cohomology as a derived functor

For an open covering of an open `U` of a ringed space, Čech cohomology of presheaves of
modules, in all degrees at once, is a cohomological δ-functor with values in modules over the
ring of sections on `U`, and degree-zero Čech cohomology is left exact. The assertion of
Stacks 01EN is that this δ-functor is the right-derived δ-functor of its degree-zero part,
normalized by `Functor.toRightDerivedZero`.

The argument is the one of Stacks 010T: both δ-functors are universal, the Čech one because
its higher terms are effaceable, the right-derived one because higher right derived functors
vanish on injectives; universal δ-functors with the same degree-zero part are uniquely
isomorphic (Stacks 010U). The two universality statements are proved here. The effaceability
input — vanishing of the higher Čech cohomology of an *injective presheaf* of modules, which is
the content of Stacks 01EL and 01EM — is carried as a hypothesis, as is the existence of a
δ-functor realizing the right derived functors.

## Main definitions

* `deltaFunctor` is the cohomological δ-functor `Hⁿ(E(-))` of an additive functor `E` into
  cochain complexes that carries short exact sequences to short exact sequences.
* `cechComplexFunctor` is the Čech cochain complex functor on presheaves of modules, built
  from the Čech cosimplicial object `cechCosimplicial` whose degree-`n` term is the Čech
  cochain functor `cechObj` of Stacks 01EJ; `cechCohomologyFunctor` is its cohomology and
  `cechDeltaFunctor` the resulting δ-functor.

## Implementation notes

The Čech complex is assembled as the alternating coface map complex of a cosimplicial object
in the category of functors, so that the vanishing of the square of the differential is
Mathlib's, and so that the degree-`n` term is *definitionally* the Čech cochain functor of
Stacks 01EJ (`cechComplexFunctor_comp_eval`); exactness is therefore exactly the degreewise
exactness proved there. The module universe is the one fixed by that construction; the
abbreviation `Modules` records it.

Mathlib has no long exact sequence for `Functor.rightDerived`: there is no horseshoe lemma for
injective resolutions, and `Functor.rightDerivedFunctorPlus` is not yet known to be
triangulated. The δ-functor structure on the right derived functors is therefore an argument
of `deltaIsoRightDerived` rather than a construction here.

## References

* [Stacks Project, Tag 01EN](https://stacks.math.columbia.edu/tag/01EN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe v₁ v₂ u₁ u₂

namespace DCAG.Cohomology.CechDerived

/-- The alternating coface map complex functor is additive: a natural transformation of
cosimplicial objects acts on the associated cochain complexes degree by degree. -/
instance alternatingCofaceMapComplex_additive (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    (AlgebraicTopology.alternatingCofaceMapComplex C).Additive where
  map_add {_ _ _ _} := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl

end DCAG.Cohomology.CechDerived

end
