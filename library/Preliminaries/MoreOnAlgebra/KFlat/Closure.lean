/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/Closure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.Tags.StacksAttribute

@[expose] public section

/-!
# Closure properties of K-flatness: translation, direct sums, split extensions

Let `R` be a commutative ring. K-flatness of a cochain complex of `R`-modules (Stacks 06XZ) is
stable under three operations beyond the two recognition principles of
`Preliminaries.MoreOnAlgebra.KFlat.Flat`:

* translation, `K` K-flat implies `K⟦n⟧` K-flat;
* arbitrary direct sums, a coproduct of K-flat complexes being K-flat;
* two-out-of-three along a *degreewise split* short exact sequence.

The third is what the two-out-of-three property of
`CochainComplex.KFlat.kFlat_two_out_of_three` (Stacks 0BYH) cannot supply: that statement
requires the quotient to be termwise flat, which a direct sum of translates of a merely K-flat
complex is not. A degreewise splitting replaces that hypothesis, because the splitting is itself
the termwise direct-sum decomposition that flatness was being used to produce.

## Main results

* `CochainComplex.KFlat.kFlat_shift`: a translate of a K-flat complex is K-flat.

## Implementation notes

*Translation.* `Tot(M ⊗_R -)` is `(curriedTensor _).map₂CochainComplex.obj M`, which carries
Mathlib's `Functor.CommShift ℤ` instance — the Koszul-signed comparison
`Tot(M ⊗ K⟦n⟧) ≅ Tot(M ⊗ K)⟦n⟧` of Stacks 0FNG. So the translate of an acyclic complex is all
that is needed, which is `acyclic_shiftFunctor`.

*Direct sums.* This is the argument of `CochainComplex.KFlat.kFlat_colimit` (Stacks 06Y3) run
with the shape `Discrete ι` instead of a filtered category. Filteredness enters that proof
only through exactness of colimits of the given shape in `ModuleCat R`; for a coproduct that is
Grothendieck's AB4, which holds in a module category. The rest — that
`Tot(M ⊗_R -)` commutes with colimits, because tensoring with a fixed module is a left adjoint
and the total complex is formed degreewise from coproducts — is the shared toolkit of
`Preliminaries.MoreOnAlgebra.KFlat.Flat`, reused here through
`CochainComplex.KFlat.preservesColimit_mapBifunctorObj` and
`CochainComplex.KFlat.preservesColimit_totalFunctor`.

*Split extensions.* A degreewise split short exact sequence of cochain complexes gives a
distinguished triangle in the homotopy category,
`CochainComplex.trianglehOfDegreewiseSplit_distinguished`, and K-flatness is a two-out-of-three
property of distinguished triangles by
`CochainComplex.KFlat.kFlat_two_out_of_three_of_distTriang` (Stacks 06Y2). This is the route the
proof of Stacks 0BYZ takes, which is why it cites 06Y2 and not 0BYH.

*Universes.* Translation and direct sums are stated with the module universe `max u v`
independent of the ring's universe `u`, as `CochainComplex.KFlat` itself is, the index type of
the coproduct lying in the module universe. The split two-out-of-three is stated at `v = u`,
the generality of `CochainComplex.KFlat.kFlat_two_out_of_three_of_distTriang`, whose homotopy
category of `ModuleCat.{u} R` is where the triangle lives.

## References

* [The Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ), K-flatness.
* [The Stacks Project, Tag 06Y2](https://stacks.math.columbia.edu/tag/06Y2), two-out-of-three
  for a distinguished triangle.
* [The Stacks Project, Tag 06Y3](https://stacks.math.columbia.edu/tag/06Y3), filtered colimits.
* [The Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG), the comparison of
  the total tensor product with the translation.
-/

open CategoryTheory MonoidalCategory Limits

universe u v

namespace CochainComplex.KFlat

/-- **A translate of a K-flat complex is K-flat.** Tensoring with a fixed complex commutes with
the translation (Stacks 0FNG, the `Functor.CommShift` instance of
`Functor.map₂CochainComplex`), and a translate of an acyclic complex is acyclic. -/
theorem kFlat_shift {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) (n : ℤ) :
    (K⟦n⟧).KFlat := by
  let _ := ModuleCat.liftedModuleMonoidalStruct.{u, v} (R := R)
  let _ := ModuleCat.liftedModuleMonoidal.{u, v} (R := R)
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso
    ((((curriedTensor (ModuleCat.{max u v} R)).map₂CochainComplex.obj M).commShiftIso n).app K).symm
    (acyclic_shiftFunctor _ (hK M hM) n)

end CochainComplex.KFlat

end
