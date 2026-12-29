/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/UniversallyBoundedFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Preliminaries.MoreOnAlgebra.FiniteLocallyFreeRank.Module
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms whose fibres are universally bounded

A bound on the degrees of the fibres of a morphism of schemes is produced here in two ways.

First, a finite locally free morphism of rank `d` has every fibre of degree `d`: a fibre is a
base change, and the rank of a finite locally free morphism is stable under base change.

Second, for a morphism of affine schemes coming from a ring map that makes the source ring a
finitely generated module over the target ring, the number of generators bounds the degrees of
the fibres. The fibre of such a morphism at a prime `p` is the spectrum of the fibre algebra
`κ(p) ⊗_A B`, a `κ(p)`-vector space spanned by the images of those generators, hence finite free
of rank at most their number.

## Main results

* `Module.IsFiniteLocallyFreeOfRank.of_basis`: a module with a basis indexed by `Fin n` is
  finite locally free of rank `n`.

## Implementation notes

The covering family witnessing `Module.IsFiniteLocallyFreeOfRank` is taken to be the single
element `1`, whose away-localization is the ring itself; the basis is transported along
`Module.Basis.ofIsLocalizedModule`. The index type of the covering family lives in the same
universe as the ring, so `PUnit` rather than `Unit` is used.

Passing from the sheaf-level rank condition to the module-level one uses
`DCAG.Morphisms.sheafOfModules_isFiniteLocallyFreeOfRank_iff_module`, whose algebra structure
on the global sections of the source is the one induced by the morphism. For a morphism of
spectra that structure is identified with the given algebra structure through
`AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality`, which is what makes the inverse of
`AlgebraicGeometry.Scheme.ΓSpecIso` a linear equivalence.

The fibre of a morphism of spectra is identified with the spectrum of the fibre algebra by
Mathlib's `AlgebraicGeometry.Spec.fiberToSpecResidueFieldIso`, an isomorphism of arrows; the rank
condition is transported across it as a morphism property, which respects isomorphisms. No
computation of the global sections of the fibre is needed.

The spanning family is indexed by an arbitrary finite type, in its own universe, rather than by
`Fin n`: the generating set supplied by `Module.Finite` is a `Finset`, so coercing it to `Fin` its
cardinality would add a reindexing step to every use, while `Fin n` lives in `Type 0` and so
cannot instantiate an index type constrained to the ring's universe. The `Fin n` form of the
statement, which is the one the source states, is recorded separately.

## References

* [Stacks Project, Tag 03J4](https://stacks.math.columbia.edu/tag/03J4)
* [Stacks Project, Tag 0CC2](https://stacks.math.columbia.edu/tag/0CC2)
* [Stacks Project, Tag 03JA](https://stacks.math.columbia.edu/tag/03JA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u v

/-- A module with a basis indexed by `Fin n` is finite locally free of rank `n`: the single
element `1` covers the spectrum, and the away-localization at `1` is the module itself.

`Module.IsFiniteLocallyFreeOfRank.of_basis'` is the same statement with the module left in a
universe unrelated to that of the ring. -/
public theorem Module.IsFiniteLocallyFreeOfRank.of_basis {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Module.IsFiniteLocallyFreeOfRank R M n := by
  classical
  refine ⟨PUnit, fun _ => 1, by simp, ?_⟩
  intro _
  let : Algebra R (Localization.Away (1 : R)) :=
    @OreLocalization.instAlgebra R _ (Submonoid.powers (1 : R)) _ R _ (Algebra.id R)
  let : IsLocalization (Submonoid.powers (1 : R)) (Localization.Away (1 : R)) :=
    Localization.isLocalization (R := R) (M := Submonoid.powers 1)
  exact ⟨b.ofIsLocalizedModule (Localization.Away (1 : R)) (Submonoid.powers (1 : R))
    (LocalizedModule.mkLinearMap (Submonoid.powers (1 : R)) M)⟩

end
