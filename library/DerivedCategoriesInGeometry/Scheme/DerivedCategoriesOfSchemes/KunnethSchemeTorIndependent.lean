/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/KunnethSchemeTorIndependent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedBaseChangeGlobal
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.KunnethIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorIsoCompositionLaw
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import Preliminaries.MoreOnAlgebra.TorIndependence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatPairDescent
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.LeftComparisonAlongAComposite
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Mathlib.Algebra.Homology.Additive
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorBraided
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorMonoidalLift
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackComplexMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorPullCompatibility
public import Preliminaries.Categories.Monoidal.ReseatConstraints
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedTensorReseat
public import Preliminaries.DerivedCategories.DerivedCategory.SubcategoryLocalization
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.Categories.Monoidal.Reseat
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatDerivedBifunctor
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.RelativeCupProductCommutativity

/-!
# Tag 0FLQ at the fibre product of two schemes, reduced to Tag 08EU and Tag 08IB

Let `a : X ⟶ S` and `b : Y ⟶ S` be quasi-compact quasi-separated morphisms of schemes with `X`
and `Y` Tor independent over `S`, let `W = X ×_S Y` with projections `p` and `q`, and let
`K ∈ D_QCoh(𝒪_X)`, `M ∈ D_QCoh(𝒪_Y)`.  Tag 0FLQ asserts that the relative Künneth morphism of
Tag 0FLP

`Ra_*K ⊗^𝐋_{𝒪_S} Rb_*M ⟶ R(p ≫ a)_*(Lp^*K ⊗^𝐋_{𝒪_W} Lq^*M)`

is an isomorphism, and that over an affine base the global map of Tag 0G7V is one too.

`DCAG.Cohomology.DerivedKunneth.isIso_kunnethMap_of_projectionFormulas_of_baseChange` proves
this for an *arbitrary* commuting square of *ringed spaces* from three explicit invertibility
hypotheses `hproj₁`, `hbase`, `hproj₂`.  At that generality the three cannot be discharged: for a
square that is not cartesian the base change of Tag 08IB is false.  This module specializes that
statement to the tag's own situation — a cartesian square of schemes, with the tag's
quasi-compactness, quasi-separatedness, Tor-independence and quasi-coherence hypotheses — and
discharges what the library has.

**What is discharged.**  `hbase`, completely, from the library's carried form of Tag 08IB.
`hproj₁`, completely, from the library's carried form of Tag 08EU: its two geometric hypotheses
are the tag's own, and the quasi-coherence of `Rb_*M` it needs is Tag 08D5 part (1).

`hproj₂` as well.  It is the projection formula at `p` with the *two tensor factors
interchanged*, and Tag 08EU gives the standard order; the two are conjugate under the
commutativity constraints of Tag 0FPB, so `hproj₂` follows from Tag 08EU together with the
compatibility of the monoidality comparison of Tag 079U with those constraints.  That
compatibility is
`DCAG.Cohomology.DerivedRelativeCupProduct.PullbackTensorComparisonBraided`, and it is
**proved**: `DCAG.Cohomology.DerivedRelativeCupProduct.pullbackTensorComparisonBraided` in
`StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
RelativeCupProductCommutativity.lean`.

**What is left.**  Exactly the two propositions the source cites, Tag 08EU and Tag 08IB, which
the final statements below take as the arguments `h08EU` and `h08IB`; no declaration in this
module carries the tag `0FLQ`.  Both are proved elsewhere in the library, by
`AlgebraicGeometry.projectionFormulaIsIsoOnQuasicoherent` and
`AlgebraicGeometry.derivedBaseChangeIsIsoOnQuasicoherent`, and the tag's two conclusions with
nothing carried are `DCAG.Cohomology.DerivedKunneth.isIso_kunnethMapScheme` and
`DCAG.Cohomology.DerivedKunneth.isIso_kunnethGlobalMapScheme`.

## Main results

All in the namespace `DCAG.Cohomology.DerivedKunneth`.

* `adjunctionTensorMapRight_braiding`: **the two orders of the projection-formula map are
  conjugate** under a pair of symmetries compatible with the monoidality comparison; stated at
  the level of abstract adjunctions, where its content lies.

## Implementation notes

*The two cited inputs, in the library's own spelling.*  Tag 08EU and Tag 08IB are the two results
the source's first proof of Tag 0FLQ cites, and the library already names both at their full
hypotheses, as the carried propositions
`AlgebraicGeometry.ProjectionFormulaIsIsoOnQuasicoherent` and
`AlgebraicGeometry.DerivedBaseChangeIsIsoOnQuasicoherent` of
`Scheme/DerivedCategoriesOfVarieties/FourierMukai/Composition.lean`.  They are taken
as hypotheses here rather than restated, so that substituting an unconditional proof of either is
a single edit.  Nothing weaker is assumed and nothing is duplicated: in particular the
Tor-independence input of Tag 08IB on affine charts,
`AlgebraicGeometry.BaseChangeChart.isIso_derivedBaseChangeComparison`, is *not* used below — see
the next note.

*Why the chartwise Tag 08IB does not suffice for `hbase`.*  `hbase` asks for invertibility of the
derived base-change map `La^*Rb_*M ⟶ Rp_*Lq^*M` of Tag 08HY, a morphism of `D(𝒪_X)`.  What
`AlgebraicGeometry.BaseChangeChart.isIso_derivedBaseChangeComparison` supplies is invertibility of
the *ring-level* comparison `K ⊗^𝐋_R R' ⟶ K ⊗^𝐋_A A'` of Tag 065Z on a cartesian affine-open
chart; its own docstring records that it "does not say that the derived base-change map
`Lg^*Rf_*K ⟶ Rf'_*L(g')^*K` of Stacks 08HY is an isomorphism", the passage between the two being
Tag 0DJ9.  Tag 0DJ9 is itself carried, in
`library/SchemeTheory/CohomologyOfSchemes/BaseChange/TorIndependence/GlobalBaseChange.lean`, on the
three
hypotheses `BaseChangeAffineOpenCase`, `BaseChangeMayerVietorisStep` and the reduction to an
affine base.  So the chartwise statement cannot discharge `hbase`, and the carried global form is
what is used.

*The orientation of the square.*  In the Künneth square `q ≫ b = p ≫ a` the arrow playing the
base-change morphism `g` of Tag 08HY is `a` and the one playing `f` is `b`; the complex that
travels is `M`, on `Y`.  So Tag 08IB is applied with `f := b`, `g := a`, `f' := p`, `g' := q`, and
what it asks of the square is `QuasiCompact b`, `QuasiSeparated b`, `TorIndependent b a` and
`M ∈ D_QCoh(𝒪_Y)` — all four of them hypotheses of Tag 0FLQ, the third after the symmetry of Tor
independence.  The cartesian square in that orientation is `(IsPullback.of_hasPullback a b).flip`.

*The two orders of the projection formula.*  `hproj₁` is
`DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap` at `a`, which is
`CategoryTheory.adjunctionTensorMap`: the map `Ra_*K ⊗ N ⟶ Ra_*(K ⊗ La^*N)`,
exactly the shape of Tag 08EU.  `hproj₂` is
`DCAG.Cohomology.DerivedKunneth.adjunctionTensorMapRight` at `p`: the map
`K ⊗_X Rp_*G ⟶ Rp_*(Lp^*K ⊗_W G)` at `G = Lq^*M`, which is Tag 08EU with the two tensor factors
interchanged — the order in which the chain of
`isIso_kunnethMap_of_projectionFormulas_of_baseChange` composes without a braiding.  Tag 08EU in
the standard order at `p` gives instead `Rp_*(Lq^*M) ⊗_X K ⟶ Rp_*(Lq^*M ⊗_W Lp^*K)`, which is
`isIso_projectionFormulaMap_pullbackFst_of_projectionFormula` below.
`adjunctionTensorMapRight_braiding` identifies the two: they are conjugate under the
commutativity constraints of Tag 0FPB on `D(𝒪_X)` and on `D(𝒪_W)`, which are available as
`DCAG.Cohomology.DerivedRelativeCupProduct.derivedBraiding`, *provided* the monoidality
comparison of Tag 079U for `p` is compatible with them, i.e. that derived pullback is a braided
monoidal functor for that comparison.  That last is
`DCAG.Cohomology.DerivedRelativeCupProduct.PullbackTensorComparisonBraided`, and it is proved
by `DCAG.Cohomology.DerivedRelativeCupProduct.pullbackTensorComparisonBraided` in
`StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
RelativeCupProductCommutativity.lean`.
So `hproj₂` reduces to Tag 08EU, and no further.

*Why no tag is registered.*  Every statement below carries a hypothesis beyond those of
Tag 0FLQ — the carried Tag 08EU and the carried Tag 08IB, and in the two statements that keep it
`hproj₂` — so none of them proves the tag.  The two
conditional registrations of Tag 0FLQ in
`library/Preliminaries/CohomologyOfSheaves/DerivedPushforward/KunnethIsomorphism.lean` are left
untouched.

*Symmetry of Tor independence.*  This is `AlgebraicGeometry.TorIndependent.symm` of
`library/SchemeTheory/MoreOnMorphisms/Perfect/TorIndependence.lean`, beside the affine criterion of
Tag 0FXV that proves it.

## References

* [Stacks Project, Tag 0FLQ](https://stacks.math.columbia.edu/tag/0FLQ)
* [Stacks Project, Tag 0FLP](https://stacks.math.columbia.edu/tag/0FLP)
* [Stacks Project, Tag 0G7V](https://stacks.math.columbia.edu/tag/0G7V)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 0FXV](https://stacks.math.columbia.edu/tag/0FXV)
* [Stacks Project, Tag 00M3](https://stacks.math.columbia.edu/tag/00M3)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0FP5](https://stacks.math.columbia.edu/tag/0FP5)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.Cohomology.DerivedBaseChange
open DCAG.Cohomology.DerivedRelativeCupProduct
open DCAG.SheafOfModules.DerivedMonoidal
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedKunneth

attribute [local instance 100000] HasDerivedCategory.standard

-- The pullback/pushforward development and the tensor-product development name the structure
-- sheaf of a ringed space differently, by `structureSheafRing` and by
-- `DCAG.SheafOfModules.Tensor.ringSheaf`; the symmetry of the derived tensor product is
-- stated at the second spelling and consumed here at the first, exactly as in
-- `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
-- RelativeCupProductCommutativity.lean`.
attribute [local implicit_reducible] structureSheafRing

/-! ### The two orders of the projection formula, and what separates them -/

section Braiding

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)
  (sA : ∀ M N : C, A.obj (M, N) ⟶ A.obj (N, M))
  (sB : ∀ G G' : D, B.obj (G, G') ⟶ B.obj (G', G))

/-- **The two orders of the projection-formula map differ by the two symmetries.**  For an
adjunction `L ⊣ R`, bifunctors `A` on the source and `B` on the target and a monoidality
comparison `α`, if `sB` is natural and `α` carries `sA` to `sB`, then the opposite-order
projection-formula map `DCAG.Cohomology.DerivedKunneth.adjunctionTensorMapRight` is the
standard-order one `CategoryTheory.adjunctionTensorMap` conjugated by `sA` and `sB`.

Nothing about ringed spaces or derived categories enters, and no coherence axiom of the two
symmetries is used — only the naturality `hsB` and the compatibility `hα`.  This is the
`adjunctionTensorMap` analogue of
`DCAG.Cohomology.DerivedRelativeCupProduct.adjunctionBitensorMap_braiding`, with the same
proof: transpose both sides under the adjunction and the two hypotheses close the square. -/
theorem adjunctionTensorMapRight_braiding
    (hsB : ∀ {G G' H H' : D} (g : G ⟶ H) (g' : G' ⟶ H'),
      B.map (g ×ₘ g') ≫ sB H H' = sB G G' ≫ B.map (g' ×ₘ g))
    (hα : ∀ M N : C,
      L.map (sA M N) ≫ α.app (N, M) = α.app (M, N) ≫ sB (L.obj M) (L.obj N))
    (H : C) (G : D) :
    sA (R.obj G) H ≫ adjunctionTensorMapRight adj A B α H G =
      CategoryTheory.adjunctionTensorMap adj A B α G H ≫ R.map (sB G (L.obj H)) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [adjunctionTensorMapRight, CategoryTheory.adjunctionTensorMap,
    Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  simp only [Functor.comp_obj, Functor.prod_obj, Equiv.symm_apply_apply]
  rw [← Category.assoc, hα]
  simp only [Category.assoc]
  rw [hsB]

/-- **The interchanged order of the projection-formula map is invertible when the standard one
is**, the two symmetries being invertible.  `adjunctionTensorMapRight_braiding` makes the two
conjugate, and `CategoryTheory.IsIso.of_isIso_comp_left` cancels the symmetry on the left.

Stated here, at the abstract level, rather than at the geometric application: every morphism in
the equation is then a local variable, so the rewrite matches on the nose.  At the derived
functors of module sheaves the same rewrite performed on the geometric terms does not, the two
spellings of the symmetry differing in their instance arguments. -/
theorem isIso_adjunctionTensorMapRight_of_braiding
    (hsB : ∀ {G G' H H' : D} (g : G ⟶ H) (g' : G' ⟶ H'),
      B.map (g ×ₘ g') ≫ sB H H' = sB G G' ≫ B.map (g' ×ₘ g))
    (hα : ∀ M N : C,
      L.map (sA M N) ≫ α.app (N, M) = α.app (M, N) ≫ sB (L.obj M) (L.obj N))
    (H : C) (G : D) (hsAiso : IsIso (sA (R.obj G) H)) (hsBiso : IsIso (sB G (L.obj H)))
    (hstd : IsIso (CategoryTheory.adjunctionTensorMap adj A B α G H)) :
    IsIso (adjunctionTensorMapRight adj A B α H G) := by
  have := hsAiso
  have := hsBiso
  have := hstd
  have hcomp : IsIso (sA (R.obj G) H ≫ adjunctionTensorMapRight adj A B α H G) := by
    rw [adjunctionTensorMapRight_braiding adj A B α sA sB hsB hα H G]
    infer_instance
  exact IsIso.of_isIso_comp_left (sA (R.obj G) H) (adjunctionTensorMapRight adj A B α H G)

end Braiding

/-- **The symmetry of the derived tensor product is invertible**: it is the braiding of the
symmetric monoidal structure of Tag 0FPB on `D(𝒪_Z)`, read through
`DCAG.Cohomology.DerivedRelativeCupProduct.derivedBraiding_eq`. -/
theorem isIso_derivedBraiding (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G G' : DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod Z.sheaf)) :
    IsIso (derivedBraiding Z G G') :=
  let := canonicalDerivedMonoidal Z.sheaf
  let := canonicalDerivedSymmetric Z.sheaf
  (β_ G G').isIso_hom

end DCAG.Cohomology.DerivedKunneth

end
