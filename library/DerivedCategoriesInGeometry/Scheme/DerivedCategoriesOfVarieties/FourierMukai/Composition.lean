/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedTensorReseat
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula

/-!
# Composition of Fourier-Mukai functors

Let `S` be a scheme and let `X`, `Y`, `Z` be schemes over `S` whose structure morphisms are
quasi-compact and quasi-separated.  Let `K` be a complex on `X ×_S Y` and `K'` a complex on
`Y ×_S Z`, both with quasi-coherent cohomology sheaves, and let

`Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`,  `Φ_{K'} : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_Z)`

be the Fourier-Mukai functors they define ([Stacks, Tag 0FYQ], [Stacks, Tag 0FYR]).  If `X` and
`Z` are tor independent over `S` and `Y ⟶ S` is flat, then `Φ_{K'} ∘ Φ_K = Φ_{K''}` where

`K'' = R pr_{13,*}(L pr_{12}^* K ⊗^𝐋_{𝒪_{X ×_S Y ×_S Z}} L pr_{23}^* K')`

on `X ×_S Z`.  This is [Stacks, Tag 0FYS].

The source's proof is a seven-step chain of equalities, run here as a chain of natural
isomorphisms: derived base change for the cartesian square `X ×_S Y ×_S Z ⟶ Y ×_S Z` over
`X ×_S Y ⟶ Y`, the monoidality of derived pullback ([Stacks, Tag 079U]), the projection formula
at `pr_{23}`, associativity of `⊗^𝐋`, the composition isomorphisms for derived pullback and
derived direct image ([Stacks, Tag 0D5S], [Stacks, Tag 079W]), and the projection formula at
`pr_{13}` together with the commutativity of `⊗^𝐋`.

## Main definitions

* `AlgebraicGeometry.DerivedBaseChangeIsIsoOnQuasicoherent`,
  `AlgebraicGeometry.ProjectionFormulaIsIsoOnQuasicoherent` — the statements of
  [Stacks, Tag 08IB] and [Stacks, Tag 08EU], as propositions.

## Implementation notes

*An isomorphism, not an equality.*  The source writes `Φ_{K'} ∘ Φ_K = Φ_{K''}`.  Here the two
functors are built from derived pullback, the derived tensor product and derived direct image,
which are characterized by universal properties and so agree only up to canonical isomorphism;
each of the source's seven equalities is such a canonical isomorphism.  The honest rendering of
the conclusion is therefore a natural isomorphism of functors, and that is what is proved.
Nothing is weakened: every comparison in the chain is invertible, and the conclusion is an
isomorphism of the two functors on all of `D_QCoh(𝒪_X)`.

*The two Stacks inputs are parameters here.*  The source's proof uses two results whose proofs
live downstream of this file, so the chain is built from arbitrary proofs of them:

* `DerivedBaseChangeIsIsoOnQuasicoherent` is **[Stacks, Tag 08IB]**, the invertibility of the
  derived base change map `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap`
  ([Stacks, Tag 08HY]) on complexes with quasi-coherent cohomology; it is proved as
  `AlgebraicGeometry.derivedBaseChangeIsIsoOnQuasicoherent`.
* `ProjectionFormulaIsIsoOnQuasicoherent` is **[Stacks, Tag 08EU]**, the invertibility of the
  projection-formula map `DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap`
  ([Stacks, Tag 0B53]) on complexes with quasi-coherent cohomology; it is proved as
  `AlgebraicGeometry.projectionFormulaIsIsoOnQuasicoherent`.

`AlgebraicGeometry.quasiCoherentFourierMukaiCompNatIso` supplies both proofs.

Everything else is derived: [Stacks, Tag 0FXW] for the tor independence of the two factors over
`Y`, [Stacks, Tag 08DW], [Stacks, Tag 08DX] and [Stacks, Tag 08D5] for quasi-coherence of every
intermediate object, Schemes [Stacks, Tag 01K5] and [Stacks, Tag 01KU] for quasi-compactness and
quasi-separatedness of the projections, [Stacks, Tag 079U] for the monoidality of derived
pullback, [Stacks, Tag 0FPB] for the associativity and commutativity of `⊗^𝐋`, and
[Stacks, Tag 0D5S] and [Stacks, Tag 079W] for the two composition isomorphisms.

*The monoidal structure.*  Associativity and commutativity of `⊗^𝐋` are read through
`DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal` and
`DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric`, the symmetric monoidal
structure of [Stacks, Tag 0FPB] whose tensor bifunctor *is*
`DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor`.  That identification is an
equality of bifunctors, so `CategoryTheory.MonoidalCategory.tensorRight` is on the nose the
tensor factor of `AlgebraicGeometry.fourierMukaiTensor`, and the Mathlib natural isomorphisms
`CategoryTheory.MonoidalCategory.tensorRightTensor` and
`CategoryTheory.BraidedCategory.tensorLeftIsoTensorRight` apply without transport.  Only
naturality of those two constraints is used, never a coherence axiom.

*The triple product is left associated,* `(X ×_S Y) ×_S Z`, so that `pr_{12}` is a structural
projection and `pr_{23}`, `pr_{13}` are induced.  Quasi-compactness and quasi-separatedness of
the two induced maps are obtained by cancelling the structure morphism to `S`, rather than by
exhibiting each as a base change, which would need the associativity isomorphism of fibre
products.

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
* [Stacks Project, Tag 0FYR](https://stacks.math.columbia.edu/tag/0FYR)
* [Stacks Project, Tag 0FXW](https://stacks.math.columbia.edu/tag/0FXW)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The two Stacks inputs, as propositions -/

/-- **[Stacks, Tag 08IB] for complexes with quasi-coherent cohomology.**  For a cartesian square
of schemes with `f` quasi-compact and quasi-separated and `X`, `S'` tor independent over `S`, the
derived base change map `L g^*(R f_* K) ⟶ R f'_*(L g'^* K)` of [Stacks, Tag 08HY] is an
isomorphism for every `K` whose cohomology sheaves are quasi-coherent.

It is proved as `AlgebraicGeometry.derivedBaseChangeIsIsoOnQuasicoherent`. -/
abbrev DerivedBaseChangeIsIsoOnQuasicoherent : Prop :=
  ∀ {X' X S' S : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S),
    IsPullback g' f' f g → QuasiCompact f → QuasiSeparated f → TorIndependent f g →
      ∀ (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
          f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom) (K : DerivedCategory X.Modules),
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent) →
        IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap
          g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq K)

/-- **[Stacks, Tag 08EU].**  For a quasi-compact and quasi-separated morphism of schemes
`p : V ⟶ W` and complexes `E` on `V` and `A` on `W` with quasi-coherent cohomology sheaves, the
projection-formula map `R p_* E ⊗^𝐋_{𝒪_W} A ⟶ R p_*(E ⊗^𝐋_{𝒪_V} L p^* A)` of
[Stacks, Tag 0B53] is an isomorphism.

It is proved as `AlgebraicGeometry.projectionFormulaIsIsoOnQuasicoherent`. -/
abbrev ProjectionFormulaIsIsoOnQuasicoherent : Prop :=
  ∀ {V W : Scheme.{u}} (p : V ⟶ W), QuasiCompact p → QuasiSeparated p →
    ∀ (E : DerivedCategory V.Modules) (A : DerivedCategory W.Modules),
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor V.Modules j).obj E).IsQuasicoherent) →
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor W.Modules j).obj A).IsQuasicoherent) →
      IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
        p.toLRSHom.toShHom E A)

/-! ### Notation for the three derived operations -/

section Notation

variable {V W : Scheme.{u}}

/-- `L p^* : D(𝒪_W) ⥤ D(𝒪_V)`, the derived pullback along a morphism of schemes. -/
public abbrev dpull (p : V ⟶ W) : DerivedCategory W.Modules ⥤ DerivedCategory V.Modules :=
  derivedPullback p.toLRSHom.toShHom

/-- `R p_* : D(𝒪_V) ⥤ D(𝒪_W)`, the derived direct image along a morphism of schemes. -/
public abbrev dpush (p : V ⟶ W) : DerivedCategory V.Modules ⥤ DerivedCategory W.Modules :=
  derivedPushforward p.toLRSHom.toShHom

/-- `- ⊗^𝐋_{𝒪_W} A`, the derived tensor product with a fixed complex `A` on `W`. -/
public abbrev dtenR (W : Scheme.{u}) (A : DerivedCategory W.Modules) :
    DerivedCategory W.Modules ⥤ DerivedCategory W.Modules :=
  (derivedTensorProductFunctor W.toRingedSpace.sheaf).flip.obj A

/-- Quasi-coherence of every cohomology sheaf of a complex on a scheme. -/
public abbrev IsQCohAll (A : DerivedCategory W.Modules) : Prop :=
  ∀ j : ℤ, ((DerivedCategory.homologyFunctor W.Modules j).obj A).IsQuasicoherent

/-- The morphism of ringed spaces underlying a composite of morphisms of schemes is the
composite of the underlying morphisms of ringed spaces. -/
public lemma shHom_comp {U : Scheme.{u}} (p : U ⟶ V) (q : V ⟶ W) :
    (p ≫ q).toLRSHom.toShHom = p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom := by
  rw [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom]

/-- Two equal composites of morphisms of schemes have equal underlying composites of morphisms
of ringed spaces. -/
public lemma shHom_comp_eq {U V V' W : Scheme.{u}} {p : U ⟶ V} {q : V ⟶ W} {p' : U ⟶ V'}
    {q' : V' ⟶ W} (hpq : p ≫ q = p' ≫ q') :
    p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom =
      p'.toLRSHom.toShHom ≫ q'.toLRSHom.toShHom := by
  rw [← shHom_comp p q, ← shHom_comp p' q', hpq]

/-- Quasi-coherence is preserved by derived pullback, [Stacks, Tag 08DW] part (1). -/
public lemma isQCohAll_dpull (p : V ⟶ W) {A : DerivedCategory W.Modules} (hA : IsQCohAll A) :
    IsQCohAll ((dpull p).obj A) :=
  fun j => DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel p A hA j

/-- Quasi-coherence is preserved by the derived tensor product, [Stacks, Tag 08DX] part (1). -/
public lemma isQCohAll_dtenR {A B : DerivedCategory W.Modules} (hA : IsQCohAll A)
    (hB : IsQCohAll B) : IsQCohAll ((dtenR W B).obj A) :=
  fun j => TorFormula.isQuasicoherent_homology_derivedTensor W A B hA hB j

end Notation

/-! ### The comparison maps, as natural transformations -/

section Comparisons

/-- Specializing a bifunctorial comparison at its second argument: an isomorphism of
bifunctors `T(-, -) ∘ P ≅ T'(P -, P -)` gives, for each `A`, an isomorphism of functors
`(- ⊗ A) ⋙ P ≅ P ⋙ (- ⊗ P A)`. -/
public def flipWhiskerIso {C D : Type*} [Category C] [Category D]
    {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D} {P : C ⥤ D}
    (e : Functor.uncurry.obj T ⋙ P ≅ P.prod P ⋙ Functor.uncurry.obj T') (A : C) :
    T.flip.obj A ⋙ P ≅ P ⋙ T'.flip.obj (P.obj A) := by
  refine NatIso.ofComponents (fun M => e.app (M, A)) ?_
  intro M N a
  have hn := e.hom.naturality (X := (M, A)) (Y := (N, A)) (a, 𝟙 A)
  dsimp at hn ⊢
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using hn

variable {V W : Scheme.{u}}

/-- **[Stacks, Tag 079U] at a fixed second factor**: the monoidality of derived pullback read as
an isomorphism of functors in the first factor,
`(- ⊗^𝐋 A) ⋙ L p^* ≅ L p^* ⋙ (- ⊗^𝐋 L p^* A)`. -/
public def dpullTensorIso (p : V ⟶ W) (A : DerivedCategory W.Modules) :
    dtenR W A ⋙ dpull p ≅ dpull p ⋙ dtenR V ((dpull p).obj A) :=
  flipWhiskerIso (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
    p.toLRSHom.toShHom) A

/-- The derived base change transformation `R f_* ⋙ L g^* ⟶ L g'^* ⋙ R f'_*` of
[Stacks, Tag 08HY], attached to a commutative square of schemes. -/
public abbrev dbaseChange {X' X S' S : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S)
    (g : S' ⟶ S) (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom) :
    dpush f ⋙ dpull g ⟶ dpull g' ⋙ dpush f' :=
  DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeSquare g'.toLRSHom.toShHom
    f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq

end Comparisons

end AlgebraicGeometry

end
