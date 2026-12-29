/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SheafyTraceQuasiCoherentCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProduct
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedPullbackOfInternalHom
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.SheafLevel
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties

/-!
# Criteria for the sheafy trace of the right adjoint of pushforward to be an isomorphism

Let `f : X ⟶ Y` be a morphism of schemes along which derived direct image preserves
quasi-coherence of cohomology, let `a` be a right adjoint of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, and let `L` in `D_QCoh(𝒪_X)` and `K` in `D_QCoh(𝒪_Y)`. The
sheafy trace map of [Stacks, Tag 0B6H],

`Rf_*R𝓗om_{𝒪_X}(L, a(K)) ⟶ R𝓗om_{𝒪_Y}(Rf_*L, K)`,

is a morphism of the unrestricted derived category `D(𝒪_Y)`: neither side need have
quasi-coherent cohomology. Write `DQ_Y : D(𝒪_Y) ⥤ D_QCoh(𝒪_Y)` for the coherator, a right
adjoint of the inclusion `D_QCoh(𝒪_Y) ⥤ D(𝒪_Y)`. By [Stacks, Tag 0A9Q] the trace becomes an
isomorphism after applying `DQ_Y`. The content of [Stacks, Tag 0GEV] is that `DQ_Y` can be
*erased* as soon as both sides already lie in `D_QCoh(𝒪_Y)`:

* the right-hand side lies in `D_QCoh(𝒪_Y)` exactly when `R𝓗om_{𝒪_Y}(Rf_*L, K)` does;
* the left-hand side lies in `D_QCoh(𝒪_Y)` as soon as `R𝓗om_{𝒪_X}(L, a(K))` lies in
  `D_QCoh(𝒪_X)`, since `Rf_*` preserves quasi-coherence of cohomology — the identity
  `DQ_Y ∘ Rf_* = Rf_* ∘ DQ_X` of [Stacks, Tag 0CR1] in the source's formulation.

For an object of `D(𝒪_Y)` with quasi-coherent cohomology the counit `DQ_Y(−) ⟶ −` of the
coherator adjunction is an isomorphism, because the inclusion `D_QCoh(𝒪_Y) ⥤ D(𝒪_Y)` is fully
faithful. Naturality of that counit at the trace then exhibits the trace as a composition of
three isomorphisms, so it is an isomorphism itself.

The two sufficient conditions of [Stacks, Tag 0GEV] put the two derived internal Homs in
`D_QCoh` by [Stacks, Tag 0A6H]:

1. `L` and `Rf_*L` are perfect — then `R𝓗om_{𝒪_X}(L, a(K))` and `R𝓗om_{𝒪_Y}(Rf_*L, K)` have
   quasi-coherent cohomology for any `K`, since `a(K)` and `K` already do;
2. `K` is bounded below and `L` and `Rf_*L` are pseudo-coherent — then `a(K)` is bounded below
   by [Stacks, Tag 0A9I], and the bounded-below half of [Stacks, Tag 0A6H] applies on both
   sides.

## Main results

* `DCAG.Duality.isIso_counit_app_of_prop` — for a right adjoint of the inclusion of a full
  subcategory, the counit at an object of the subcategory is an isomorphism.
* `DCAG.Duality.isIso_of_isIso_rightAdjoint_map` — a morphism between two objects at which the
  counit of such an adjunction is invertible is invertible as soon as the right adjoint sends it
  to an isomorphism.

## Implementation notes

*The coherator is data.* The statements here take a right adjoint `DQ_Y` of
`D_QCoh(𝒪_Y) ⥤ D(𝒪_Y)` as an argument, so that they apply to any choice of it; nothing below
uses anything about `DQ_Y` other than the adjunction. For quasi-compact quasi-separated schemes
the coherator of [Stacks, Tag 0CR0] is constructed in this development, and
`DCAG.Duality.sheafyTrace_quasiCoherent_criteria` (in
`StacksFrontier/AlgebraicGeometry/Duality/SheafyTraceQuasiCoherentCriterionUnconditional.lean`)
instantiates these criteria there.

*The right adjoint of `Rf_*` is an argument*, as it is for the trace map itself; see the
implementation notes of `StacksFrontier/AlgebraicGeometry/Duality/SheafyTrace.lean`.

*The inputs the source cites are arguments, named for the tags they are.* This makes the
criteria reusable beyond the qcqs case:

* `h0A9Q` is [Stacks, Tag 0A9Q]: the trace becomes an isomorphism after `DQ_Y`. For qcqs
  schemes this is `DCAG.Duality.isIso_coherator_map_sheafyTrace_of_qcqs`.
* `h0A6HX` and `h0A6HY` are the perfect part of [Stacks, Tag 0A6H], taken separately on `X` and
  on `Y`; for schemes this is `InternalHom.derivedCategoryB_derivedSheafHom_of_isPerfect`. The
  bounded-below pseudo-coherent part is
  `AlgebraicGeometry.derivedCategoryB_derivedSheafHom_of_isPseudoCoherent`, used directly.
* `h0A9I` is [Stacks, Tag 0A9I] at the single object `K`: `a(K)` is bounded below when `K` is;
  at the standard model for qcqs schemes this is
  `DCAG.Duality.isBoundedBelow_twistedInverseImage_obj_standard`.

The registration of [Stacks, Tag 0GEV] is `DCAG.Duality.sheafyTrace_quasiCoherent_criteria`,
together with the erasure statements of
`StacksFrontier/AlgebraicGeometry/Duality/SheafyTraceCoheratorErasure.lean`.

*Why `Rf_*` replaces [Stacks, Tag 0CR1].* The source erases `DQ_Y` on the left of the trace by
rewriting `DQ_Y(Rf_*−)` as `Rf_*(DQ_X−)`. What that rewriting is used for is the single
conclusion that `Rf_*R𝓗om_{𝒪_X}(L, a(K))` has quasi-coherent cohomology once
`R𝓗om_{𝒪_X}(L, a(K))` does, and that is exactly the argument `hpush` already carried
throughout the `DCAG.Duality` namespace, which is [Stacks, Tag 08D5] part (1). The natural
isomorphism itself, at the standard model, is `DCAG.Duality.coheratorDerivedPushforwardIsoStd`.

## References

* [Stacks Project, Tag 0GEV](https://stacks.math.columbia.edu/tag/0GEV)
* [Stacks Project, Tag 0B6H](https://stacks.math.columbia.edu/tag/0B6H)
* [Stacks Project, Tag 0A9Q](https://stacks.math.columbia.edu/tag/0A9Q)
* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
* [Stacks Project, Tag 0CR0](https://stacks.math.columbia.edu/tag/0CR0)
* [Stacks Project, Tag 0CR1](https://stacks.math.columbia.edu/tag/0CR1)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite TopologicalSpace
open DCAG.DerivedTensor.RingedSite

namespace DCAG.Duality

universe u

/-! ### Erasing a right adjoint of a fully faithful inclusion -/

section Erase

variable {C D : Type*} [Category C] [Category D]

/-- For a right adjoint `R` of the inclusion `ι : P.FullSubcategory ⥤ D` of a full subcategory,
the counit `ι(R A) ⟶ A` is an isomorphism at every object `A` of `D` satisfying `P`.

Indeed `A` is then the image under `ι` of an object of the subcategory, and the counit of an
adjunction whose left adjoint is fully faithful is invertible on the essential image of that
left adjoint. -/
theorem isIso_counit_app_of_prop {P : ObjectProperty D} {R : D ⥤ P.FullSubcategory}
    (adj : P.ι ⊣ R) {A : D} (hA : P A) : IsIso (adj.counit.app A) :=
  adj.isIso_counit_app_of_iso (Y := ⟨A, hA⟩) (Iso.refl A)

/-- **Erasing the right adjoint of a fully faithful inclusion.** Let `ι : C ⥤ D` be fully
faithful with right adjoint `R`, and let `g : A ⟶ B` in `D`. If `R g` is an isomorphism and the
counit of `ι ⊣ R` is an isomorphism at `A` and at `B`, then `g` is an isomorphism.

Naturality of the counit at `g` gives `ι(R g) ≫ ε_B = ε_A ≫ g`, so `g` is the composition of
the inverse of `ε_A`, the isomorphism `ι(R g)` and `ε_B`. -/
theorem isIso_of_isIso_rightAdjoint_map {ι : C ⥤ D} [ι.Full] [ι.Faithful] {R : D ⥤ C}
    (adj : ι ⊣ R) {A B : D} (g : A ⟶ B) (hA : IsIso (adj.counit.app A))
    (hB : IsIso (adj.counit.app B)) (hg : IsIso (R.map g)) : IsIso g := by
  have := hA
  have := hB
  have := hg
  have hnat : ι.map (R.map g) ≫ adj.counit.app B = adj.counit.app A ≫ g :=
    adj.counit.naturality g
  have hfac : g = inv (adj.counit.app A) ≫ ι.map (R.map g) ≫ adj.counit.app B := by
    rw [hnat, IsIso.inv_hom_id_assoc]
  rw [hfac]
  infer_instance

end Erase

end DCAG.Duality

end
