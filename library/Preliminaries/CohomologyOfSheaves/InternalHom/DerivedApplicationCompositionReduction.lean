/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationCompositionReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCurryingOnARingedSpace
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingInternalHomNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingSourceNaturality

/-!
# The application morphism against a whiskering, and the composition law (C) without application

Let `(X, O_X)` be a ringed space.  The application morphism of **Stacks 08J8**,
`ε_{K,M} : RSheafHom(K, M) ⊗^L_{O_X} K ⟶ M`
(`DCAG.SheafOfModules.derivedSheafHomCounit`), is the value of the bijection of Stacks 08DI at
the identity, so every composite of it with a whiskering is again a value of that bijection.
This file proves the two such identities — one for each whiskering — and uses them to remove the
application morphism from the equation the derived-duality cluster calls **(C)**:

`cmp_{K,L,M} ▷ K ≫ ε_{K,M} = (α_ H G K).hom ≫ (H ◁ ε_{K,L}) ≫ ε_{L,M}`,

where `cmp_{K,L,M}` is the composition morphism of **Stacks 0A8V**,
`H = RSheafHom(L, M)` and `G = RSheafHom(K, L)`.  (C) is the `hcomp` hypothesis of
`DCAG.SheafOfModules.derivedTensorDualToSheafHom_whiskerRight_comp_derivedSheafHomCounit_of_laws`
and of `DCAG.SheafOfModules.exactPairingDerivedDualOfCompositionUnitLaws` of
`Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionLaw`, which
reduce the left-dual clause of Example 0FPC to it and to the right unit law (UR).

## Main results

* `DCAG.SheafOfModules.derivedTensor_map_app_comp_derivedSheafHomCounit`: for
  `y : A ⟶ RSheafHom(K, M)`, `y ▷ K ≫ ε_{K,M}` is the value of the bijection of Stacks 08DI at
  `y`.  This is `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_eq_tensor_evaluation` at a
  ringed space, for an *arbitrary* source `A`;
  `DCAG.SheafOfModules.derivedTensor_map_app_comp_derivedSheafHomCounit` of
  `…InternalHom.DerivedApplicationUnitLaw` is its case `A = O_X`.
* `DCAG.SheafOfModules.derivedSheafHomTensorEquiv_dinaturality`: Stacks 08J8's dinaturality
  clause at a ringed space.
* `DCAG.SheafOfModules.derivedSheafHomCounit_whiskerLeft_eq`: for `v : B' ⟶ B`,
  `RSheafHom(B, M) ◁ v ≫ ε_{B,M}` is the value of the bijection at the map
  `RSheafHom(B, M) ⟶ RSheafHom(B', M)` induced by `v`.  This is the dinaturality clause at an
  identity.

  `Φ_{H ⊗ G, K, M}(cmp_{K,L,M}) = (α_ H G K).hom ≫ Φ_{H, G ⊗ K, M}(RSheafHom(ε_{K,L}, M))`,

  `Φ` being the bijection of Stacks 08DI.  So (C) asks exactly that the composition morphism of
  Stacks 0A8V be the transpose of the double contraction, and nothing about evaluation.
* Its `structureSheafMiddle` specialisation: the same at intermediate object the structure
  sheaf, written in the exact shape of the `hcomp` hypothesis of the two consumers above, so that
  (C′) there feeds them directly.

## Nothing here is tagged

Stacks 08J8's two naturality clauses are already carried, at the ringed site, by
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_naturality_source` and
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_dinaturality`; the declarations below are
those clauses read at a ringed space and specialised at an identity, together with a
reformulation of (C).  (C) itself is a compatibility of Stacks 0A8V with Stacks 08J8 that
neither tag asserts — the reason `…InternalHom.DerivedApplicationCompositionLaw` and
`…InternalHom.DerivedCompositionUnit` give for carrying no attribute either.  So no declaration
below carries a `@[stacks]` attribute.

## What (C′) still owes, and why it is not plumbing

(C′) is the statement that the composition morphism of Stacks 0A8V — which this development
builds, as the source does, from the composition morphism of internal Hom *complexes* of
Stacks 0A91 — is the morphism the tensor–internal-Hom bijection of Stacks 08DI attaches to the
double contraction.  That is a comparison of two constructions, and
`…InternalHom.DerivedTensorInternalHom` states it from the other side ("that the two agree is a
statement about two constructions and is not proved here").  Four separate searches establish
that no part of it is in the library, and record what each part would need.

1. **The chain-level content of (C) is available.**
   `AlgebraicGeometry.RingedSite.compositionSection_apply` of `…InternalHom.CompositionMorphism`
   says that evaluating a composite hom-section is evaluating the two factors in turn, with no
   extra sign, and `AlgebraicGeometry.RingedSite.compositionSection_assoc` of
   `…InternalHom.CompositionAssociativity` is its triple case.  Both are unconditional.

2. **The application morphism has no chain-level model.**  What would carry (C) down to 1 is the
   identification of `ε` with the chain-level evaluation morphism
   `AlgebraicGeometry.RingedSite.cochainEvaluation` of `…InternalHom.CurryingHomEquiv`,
   conjugated by the K-flat comparison of Stacks 06YU and the K-injective model comparison of
   Stacks 0A97.  That identification is **the evaluation square of Tag 0GM7**, and
   `…InternalHom.StrictlyPerfectHomComparisonEvaluation` *reduces* it to a K-flat source
   (`AlgebraicGeometry.RingedSite.evaluationSquare_of_curryingSquare_kFlatResolution`, with the
   comparison `σ` a variable) without proving it.  Nothing else in the tree mentions
   `DerivedCategory.Q.map (cochainEvaluation …)` at all, and there is no formula for
   `cochainEvaluation` on homogeneous local sections — its only characterisations are
   `AlgebraicGeometry.RingedSite.curryHomEquiv_symm_cochainEvaluation` and
   `AlgebraicGeometry.RingedSite.curryHomEquiv_eq_tensor_evaluation`, both inside the bijection.
   So (C) is **shared with Tag 0GM7**: the square that releases one releases the other.

3. **The derived evaluation morphism of Stacks 0A97 does have a chain-level model**
   (`AlgebraicGeometry.RingedSite.derivedEvaluation_model`, at a K-flat source and K-injective
   middle and target), but it is the map
   `RSheafHom(L, M) ⊗^L_{O_X} K ⟶ RSheafHom(RSheafHom(K, L), M)` of Stacks 0A92, not `ε`, and
   nothing in the tree identifies the two.  Reading `ε` off it would need the identity section
   of `RSheafHom(L, L)`, which `…InternalHom.DerivedCompositionUnit` records as absent.

4. **There is no associativity coherence for the bijection**, at either level: nothing relates
   `derivedCurryHomEquiv X (A ⊗ B) C Z` to `derivedCurryHomEquiv X A (B ⊗ C) Z` through the
   associator and the currying isomorphism of Stacks 08J9, and there is no chain-level analogue
   for `AlgebraicGeometry.RingedSite.curryHomEquiv`.  The available coherences of Stacks 08J9 are
   its naturality in each of the three objects and its *left* unit law.  So (C′) cannot be
   transposed into a statement about `cmp` alone, and the `α_` in it cannot be moved across the
   bijection.  `…InternalHom.CompositionMapAssociativity` records the reason an associator-level
   statement is absent at chain level: the total tensor complex of this development has no
   associator, the good-trifunctor instances not being available.

## References

* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 0GM7](https://stacks.math.columbia.edu/tag/0GM7)
* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

-- The ring sheaf of `StructureSheafModules Rc` is `structureSheaf Rc`, i.e.
-- `CategoryTheory.sheafCompose` applied to `Rc`, while the site-level clauses rewritten with
-- below are stated at `DCAG.SheafOfModules.Tensor.ringSheaf Rc`, which writes that composite
-- presheaf out.  The two are the same sheaf of rings and elaboration unfolds the gap, but `rw`
-- matches at the `instances` transparency, where neither plain `def` unfolds; both are therefore
-- made `implicit_reducible` for this file, as the files upstream of it already do for
-- `sheafCompose`.
attribute [local implicit_reducible] CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

-- The additivity of `⊗_{O_X}` in each variable and the existence of the total tensor complexes
-- are carried as instance BINDERS and not pinned to file-local constants.  They occur in the
-- types of every result below, and a consumer that has pinned its own copies — as
-- `…InternalHom.DerivedApplicationCompositionLaw` does, under the `CompositionLaw` names —
-- would then have to unify its constants with this file's, which exhausts the recursion limit
-- of a single elaboration.  That is the discipline
-- `…InternalHom.DerivedApplicationUnitLaw` records, and it applies here: with the
-- instances pinned, the specialisation of
-- `DCAG.SheafOfModules.derivedTensor_map_app_comp_derivedSheafHomCounit` to the
-- structure-sheaf case fails with `maximum recursion depth`, and with binders it is immediate.
variable [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-! ### The application morphism against each whiskering -/

/-- **Stacks 08J8, dinaturality in the internal-Hom variable, at a ringed space.**
Postcomposing `y : A ⟶ RSheafHom(B, M)` with the map induced by `v : B' ⟶ B` corresponds, under
the bijection of Stacks 08DI, to precomposing the morphism matched with `y` with `1_A ⊗ v`.

This is `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_dinaturality` read along
`DCAG.SheafOfModules.ringedSite`.  The step is a `rw` with the site-level clause rather than
an `exact` against it, for the reason given above. -/
theorem derivedSheafHomTensorEquiv_dinaturality
    {B B' : DerivedCategory (StructureSheafModules Rc)}
    (A M : DerivedCategory (StructureSheafModules Rc)) (v : B' ⟶ B)
    (y : A ⟶ ((derivedSheafHom Rc).obj (op B)).obj M) :
    ((derivedTensor Rc).obj A).map v ≫ derivedSheafHomTensorEquiv Rc A B M y =
      derivedSheafHomTensorEquiv Rc A B' M (y ≫ ((derivedSheafHom Rc).map v.op).app M) := by
  rw [derivedSheafHomTensorEquiv_eq Rc A B M, derivedSheafHomTensorEquiv_eq Rc A B' M,
    RingedSite.derivedCurryHomEquiv_dinaturality (ringedSite Rc) A M v y]

/-- **Contracting the right-hand tensor factor against the application morphism is a transpose
too.**  For `v : B' ⟶ B`,

`1_{RSheafHom(B,M)} ⊗ v ≫ ε_{B,M} = Φ_{RSheafHom(B,M), B', M}(RSheafHom(v, M))`,

where `RSheafHom(v, M) : RSheafHom(B, M) ⟶ RSheafHom(B', M)` is the map induced by `v`.  This is
`derivedSheafHomTensorEquiv_dinaturality` at `y = 𝟙`, the identity being absorbed by `congrArg`
rather than by a rewrite: `rw [Category.id_comp]` is available here but the congruence is one
step and does not re-check the goal at a transparency these composites do not survive. -/
theorem derivedSheafHomCounit_whiskerLeft_eq
    {B B' : DerivedCategory (StructureSheafModules Rc)}
    (M : DerivedCategory (StructureSheafModules Rc)) (v : B' ⟶ B) :
    ((derivedTensor Rc).obj (((derivedSheafHom Rc).obj (op B)).obj M)).map v ≫
        derivedSheafHomCounit Rc B M =
      derivedSheafHomTensorEquiv Rc (((derivedSheafHom Rc).obj (op B)).obj M) B' M
        (((derivedSheafHom Rc).map v.op).app M) :=
  (derivedSheafHomTensorEquiv_dinaturality Rc (((derivedSheafHom Rc).obj (op B)).obj M) M v
      (𝟙 (((derivedSheafHom Rc).obj (op B)).obj M))).trans
    (congrArg
      (fun t => derivedSheafHomTensorEquiv Rc (((derivedSheafHom Rc).obj (op B)).obj M) B' M t)
      (Category.id_comp (((derivedSheafHom Rc).map v.op).app M)))

end DCAG.SheafOfModules

end
