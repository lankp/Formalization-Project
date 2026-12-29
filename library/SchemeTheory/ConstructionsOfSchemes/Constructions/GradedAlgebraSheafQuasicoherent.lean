/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/GradedAlgebraSheafQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Pullback
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent

/-!
# Quasi-coherence of the algebra sheaf of a graded algebra, and of `Sym(ℰ)`

`DCAG.RelativeSpec.gradedAlgebraSheaf X A hc` is a sheaf of graded `𝒪_X`-algebras with
commuting homogeneous multiplication, read as a sheaf of commutative `𝒪_X`-algebras. This file
identifies its underlying module with the coproduct of the homogeneous pieces, when those are
concentrated in nonnegative degrees, and so proves it quasi-coherent as soon as that coproduct
is.

The consequence is **[Stacks, Tag 01CK] in the form the relative spectrum consumes**: the
symmetric algebra of a quasi-coherent module sheaf on a scheme is a quasi-coherent sheaf of
commutative algebras. It is an instance, and
`StacksFrontier.AlgebraicGeometry.Constructions.VectorBundleOfModule` imports this file, so the
vector bundle `𝐕(ℰ)` and its projection are constructed there for any quasi-coherent `ℰ` with no
hypothesis beyond quasi-coherence of `ℰ` itself.

## Main definitions

* `DCAG.RelativeSpec.gradedCoprodIntIsoUnderlyingModule`: it is the coproduct of the pieces
  over *all* of `ℤ`, with no hypothesis on the grading.
* `DCAG.RelativeSpec.gradedCoprodIsoUnderlyingModule`: for pieces concentrated in nonnegative
  degrees, it is the coproduct of the nonnegative pieces.

## Main results

* `DCAG.RelativeSpec.isQuasicoherent_gradedAlgebraSheaf`: **`gradedAlgebraSheaf` is
  quasi-coherent as soon as the coproduct of its homogeneous pieces is.**
* `DCAG.RelativeSpec.isQuasicoherent_gradedAlgebraSheaf_of_piece` (in
  `GradedAlgebraSheafQuasicoherentInt`): **`gradedAlgebraSheaf` is quasi-coherent as soon as
  every homogeneous piece is**, with no hypothesis on which degrees are occupied.

## Implementation notes

**Why there is a `ℤ`-indexed form as well as an `ℕ`-indexed one.** [Stacks, Tag 0FQW] grades a
sheaf of algebras by `n ∈ ℤ`, and `SheafOfModules.GradedAlgebra` follows it, so a consumer with a
genuinely `ℤ`-graded algebra cannot supply `isQuasicoherent_gradedAlgebraSheaf`'s `hzero`.
`DCAG.RelativeSpec.gradedCoprodIntIsoUnderlyingModule` and
`isQuasicoherent_gradedAlgebraSheaf_of_piece` are the same statements with the `ℕ`-indexed
coproduct and `hzero` removed; they cost nothing, because
`DCAG.gradedDirectSumIsoUnderlyingModule` is already stated on the `ℤ`-indexed direct sum and
`DCAG.sheafifyDirectSumIso` is indifferent to the index type. The `ℕ`-indexed pair is kept:
it is the form `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_symmetricAlgebraSheaf` and the
`Sym`/cone consumers are written against, and `hzero` is free for them.

There are two ungraded realizations of a sheaf of graded algebras in this library, and the
distinction is the whole reason this file is needed.

`DCAG.RelativeSpec.ungradedAlgebraSheaf` sheafifies the `CommRingCat`-valued presheaf of direct
sums, and `DCAG.RelativeSpec.isQuasicoherent_ungradedAlgebraSheaf` proves *it* quasi-coherent.
`DCAG.RelativeSpec.gradedAlgebraSheaf` instead takes the `RingCat`-sheafification
`SheafOfModules.GradedAlgebra.ungradedSheaf` and upgrades it to `CommRingCat` without
re-sheafifying, which is why `DCAG.RelativeSpec.ringSheaf_gradedAlgebraSheaf` holds by `rfl`.
The two are isomorphic — that is
`DCAG.RelativeSpec.ringSheafIsoUngradedSheaf` — but only as sheaves of *rings*, so transporting
quasi-coherence along it would need that iso upgraded to `CommRingCat` and shown to commute with
the two structure morphisms. It is cheaper, and gives a cleaner statement, to instantiate the
generic comparison `DCAG.GradedAlgebra.directSumIsoUnderlyingModule` at the second realization
directly, which is what the four declarations below do: they mirror
`DCAG.RelativeSpec.{ungradedDirectSumHom, directSumIsoUnderlyingModule, coprodDirectSumHom,
coprodIsoUnderlyingModule}` with the sheafification unit `DCAG.RelativeSpec.ungradedRingUnit`
replaced by `SheafOfModules.GradedAlgebra.toTotalSheaf`.

Local injectivity and local surjectivity of that unit are proved here rather than taken from the
instances of `Preliminaries.ModulesOnSites.Sheaf.UngradedRealization`: those sit under
`[J.WEqualsLocallyBijective RingCat]`, which does not synthesize for the Zariski site, so
`inferInstance` fails on them. They are instead read off `toSheafify` directly, by
`Presheaf.equalizerSieve_mem` and `Presheaf.imageSieve_mem`, exactly as
`DCAG.RelativeSpec.isLocallyInjective_ungradedRingUnit` does for the other realization.

The factorisation hypothesis holds by `rfl`, because
`SheafOfModules.GradedAlgebra.ungradedStructureMap` is
`structureHom ≫ toTotalSheaf` by definition and
`DCAG.CommRingSheaf.homMk` does not change the underlying morphism of sheaves of rings.

The record at `StacksFrontier/AlgebraicGeometry/Constructions/ConeOfGradedAlgebra.lean:52-63`
asserts that the modules declaring the two realizations cannot be imported together, both
declaring `DCAG.GradedAlgebra.mul_comm_total`. That is stale: the second is now
`DCAG.GradedAlgebra.mul_comm_total_of_addCommMonoid`
(`DeRham/LineBundle/TotalSpace.lean:95`), the names no longer collide, and this file imports both.

## References

* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
* [Stacks Project, Tag 01M2](https://stacks.math.columbia.edu/tag/01M2)
* [Stacks Project, Tag 05JS](https://stacks.math.columbia.edu/tag/05JS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeSpec

variable (X : Scheme.{u}) (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)
  (hc : ∀ (i j : ℤ) (W : (Opens ↥X)ᵒᵖ) (a : (A.piece i).val.obj W) (b : (A.piece j).val.obj W),
    HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))

/-- The sheafification unit of the ungraded realization is compatible with the structure map of
the graded algebra and the structure morphism of `DCAG.RelativeSpec.gradedAlgebraSheaf`. -/
theorem structureHom_comp_toTotalSheaf :
    A.toPresheafGradedAlgebra.structureHom ≫
        A.toPresheafGradedAlgebra.toTotalSheaf (Opens.grothendieckTopology (X : TopCat)) =
      (AlgebraSheaf.structureMap (gradedAlgebraSheaf X A hc)).hom :=
  rfl

/-- The sheafification unit of the ungraded realization is locally injective. -/
theorem isLocallyInjective_toTotalSheaf :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (X : TopCat))
      (A.toPresheafGradedAlgebra.toTotalSheaf (Opens.grothendieckTopology (X : TopCat))) :=
  ⟨fun x y h => Presheaf.equalizerSieve_mem (Opens.grothendieckTopology (X : TopCat))
    (CategoryTheory.toSheafify (Opens.grothendieckTopology (X : TopCat))
      A.toPresheafGradedAlgebra.totalPresheaf) x y h⟩

/-- The sheafification unit of the ungraded realization is locally surjective. -/
theorem isLocallySurjective_toTotalSheaf :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (X : TopCat))
      (A.toPresheafGradedAlgebra.toTotalSheaf (Opens.grothendieckTopology (X : TopCat))) :=
  ⟨fun s => Presheaf.imageSieve_mem (Opens.grothendieckTopology (X : TopCat))
    (CategoryTheory.toSheafify (Opens.grothendieckTopology (X : TopCat))
      A.toPresheafGradedAlgebra.totalPresheaf) s⟩

/-- The comparison morphism from the direct sum of the homogeneous components to the module
underlying `DCAG.RelativeSpec.gradedAlgebraSheaf`. -/
def gradedDirectSumHom :
    DCAG.directSum (fun n : ℤ => (A.piece n).val) ⟶
      (AlgebraSheaf.underlyingModule (gradedAlgebraSheaf X A hc)).val :=
  DCAG.GradedAlgebra.directSumHom A.toPresheafGradedAlgebra
    (AlgebraSheaf.structureMap (gradedAlgebraSheaf X A hc))
    (A.toPresheafGradedAlgebra.toTotalSheaf _) (structureHom_comp_toTotalSheaf X A hc)

/-- `DCAG.RelativeSpec.gradedDirectSumHom`, restricted to the nonnegative degrees. -/
def gradedCoprodDirectSumHom :
    DCAG.directSum (fun n : ℕ => (A.piece (n : ℤ)).val) ⟶
      (AlgebraSheaf.underlyingModule (gradedAlgebraSheaf X A hc)).val :=
  DCAG.directSumNatToInt (fun n : ℤ => (A.piece n).val) ≫ gradedDirectSumHom X A hc

/-- **The module underlying `DCAG.RelativeSpec.gradedAlgebraSheaf` of a graded algebra
concentrated in nonnegative degrees is the coproduct of its homogeneous pieces.** -/
def gradedCoprodIsoUnderlyingModule (hzero : ∀ n : ℤ, n < 0 → IsZero (A.piece n)) :
    (∐ fun n : ℕ => A.piece (n : ℤ)) ≅
      AlgebraSheaf.underlyingModule (gradedAlgebraSheaf X A hc) :=
  (DCAG.sheafifyDirectSumIso (fun n : ℕ => A.piece (n : ℤ))).symm ≪≫
    DCAG.sheafifyIsoOfLocallyBijective (gradedCoprodDirectSumHom X A hc)
      (DCAG.isLocallyInjective_toPresheaf_map_comp _ _ _
        (DCAG.isLocallyInjective_directSumNatToInt _ _
          fun n hn U => DCAG.subsingleton_of_isZero (hzero n hn) U)
        (DCAG.GradedAlgebra.isLocallyInjective_toPresheaf_map_directSumHom _ _ _ _
          (isLocallyInjective_toTotalSheaf X A)))
      (DCAG.isLocallySurjective_toPresheaf_map_comp _ _ _
        (DCAG.isLocallySurjective_directSumNatToInt _ _
          fun n hn U => DCAG.subsingleton_of_isZero (hzero n hn) U)
        (DCAG.GradedAlgebra.isLocallySurjective_toPresheaf_map_directSumHom _ _ _ _
          (isLocallySurjective_toTotalSheaf X A)))

/-- **`DCAG.RelativeSpec.gradedAlgebraSheaf` of a graded algebra concentrated in nonnegative
degrees is quasi-coherent as soon as the coproduct of its homogeneous pieces is.** This is the
datum a relative spectrum requires. -/
theorem isQuasicoherent_gradedAlgebraSheaf (hzero : ∀ n : ℤ, n < 0 → IsZero (A.piece n))
    (hqc : (∐ fun n : ℕ => A.piece (n : ℤ)).IsQuasicoherent) :
    AlgebraSheaf.IsQuasicoherent (gradedAlgebraSheaf X A hc) :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (gradedCoprodIsoUnderlyingModule X A hc hzero) hqc

end DCAG.RelativeSpec

end
