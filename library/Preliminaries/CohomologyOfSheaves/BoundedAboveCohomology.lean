/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedAboveCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.CohomologyOfSheaves.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.BoundedComplex
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentLocal

/-!
# Pseudo-coherence of a bounded above object from its cohomology sheaves

Let `X` be a ringed space, let `m` be an integer and let `E` be an object of `D(𝒪_X)` whose
cohomology sheaves vanish in high degrees on a neighbourhood of every point. If the cohomology
sheaf `H^i(E)`, viewed in degree zero, is `(m - i)`-pseudo-coherent for every `i ≥ m`, then `E` is
`m`-pseudo-coherent.

This is the companion of Stacks 09V7, which is the same statement with the *terms* of a complex
representing `E` in place of its cohomology sheaves; the source proves both with the hint "use
Lemma 08CD and truncations", and here the truncations are the canonical ones of the standard
t-structure rather than the stupid ones.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_isGE_of_isLE`: an object concentrated in
  a single degree `a` is `m`-pseudo-coherent as soon as its cohomology there is
  `(m - a)`-pseudo-coherent in degree zero.

## Implementation notes

No declaration in this file carries a `stacks` attribute. The statement about the cohomology
sheaves is a tag of its own in the source, but in this development it is a step towards the
relative statement of Stacks 09UQ, which is where the attribute sits; the tag is recorded in the
references below as a source, in the same spirit as
`SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairs`.

The induction is on the number of degrees between `m` and an upper bound for the cohomology, with
`m` fixed and the bound descending. At each step the canonical triangle
`τ^{<d}E ⟶ E ⟶ τ^{≥d}E` of the standard t-structure splits off the top cohomology degree: the
third vertex is concentrated in degree `d` and the first has one degree less room above `m`, so
Stacks 08CD part (2) assembles the two. The two comparison facts the induction needs about the
truncations are that `τ^{<d}` does not change the cohomology in degrees below `d` and `τ^{≥d}`
does not change it in degrees at least `d`; these are
`DerivedCategory.isIso_homologyFunctor_map_truncLTι` and
`DerivedCategory.isIso_homologyFunctor_map_truncGEπ`. When the bound equals
`m` the first vertex has no cohomology at all in degrees at least `m` and
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_isZero_homology_ge` finishes it.

An object concentrated in a single degree is isomorphic to its cohomology sheaf placed in that
degree (`DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE`), and the passage from
degree zero to degree `a` is
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_singleFunctor_of_singleFunctor_zero`.

The hypothesis on the cohomology sheaves is only used in degrees at least `m`, which is weaker
than the source's hypothesis in every degree; the conclusion is the same.

Localizing is `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_restrict`, and it needs
the two hypotheses carried to the open subspace. Restriction is exact, so it commutes with
cohomology — that is
`CategoryTheory.Functor.mapDerivedCategoryObjHomologyIso` at the restriction functor, named here
`AlgebraicGeometry.RingedSpace.derivedRestrictModulesHomologyIso` — and
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedRestrictModules` together with
`AlgebraicGeometry.RingedSpace.derivedRestrictSingleFunctorIso` carries the pseudo-coherence of
each cohomology sheaf.

## References

* [Stacks Project, Lemma 20.46.15 (Tag 09V8)](https://stacks.math.columbia.edu/tag/09V8)
* [Stacks Project, Lemma 20.46.14 (Tag 09V7)](https://stacks.math.columbia.edu/tag/09V7)
* [Stacks Project, Lemma 20.46.10 (Tag 08CD)](https://stacks.math.columbia.edu/tag/08CD)
* [Stacks Project, Lemma 36.61.10 (Tag 09UQ)](https://stacks.math.columbia.edu/tag/09UQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect

universe d d' u v₁ u₁ v₂ u₂

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- **An object concentrated in a single degree is `m`-pseudo-coherent as soon as its cohomology
there is.** If `E` has no cohomology outside the degree `a` and `H^a(E)`, placed in degree zero, is
`(m - a)`-pseudo-coherent, then `E` is `m`-pseudo-coherent.

Such an `E` is isomorphic to `H^a(E)` placed in degree `a`
(`DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE`, with the module it produces
identified with `H^a(E)` through `DerivedCategory.singleFunctorCompHomologyFunctorIso`), and
placing a module in degree `a` shifts the pseudo-coherence bound by `a`
(`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_singleFunctor_of_singleFunctor_zero`). -/
public theorem isPseudoCoherentFrom_of_isGE_of_isLE (E : DerivedCategory (OXMod.{u, u} X))
    (a m : ℤ) [E.IsGE a] [E.IsLE a]
    (h : IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) a).obj E)) (m - a)) :
    IsPseudoCoherentFrom E m := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E a
  have q : (DerivedCategory.homologyFunctor (OXMod.{u, u} X) a).obj E ≅ Y :=
    (DerivedCategory.homologyFunctor (OXMod.{u, u} X) a).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (OXMod.{u, u} X) a).app Y
  exact (isPseudoCoherentFrom_singleFunctor_of_singleFunctor_zero _ m a h).ofIso
    ((DerivedCategory.singleFunctor (OXMod.{u, u} X) a).mapIso q ≪≫ e.symm)

end AlgebraicGeometry.RingedSpace

end
