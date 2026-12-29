/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RelativeCupProductCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProduct
import Preliminaries.Tags.StacksAttribute

/-!
# Coherence of the relative cup product: associativity, commutativity, composition

Let `f : (Sh(C), 𝒪) ⟶ (Sh(C'), 𝒪')` be a morphism of ringed topoi.  The relative cup product of
[Stacks, Tag 0B6C] is

`Rf_*K ⊗^L_{𝒪'} Rf_*L ⟶ Rf_*(K ⊗^L_𝒪 L)`,

the adjoint transpose of the comparison of [Stacks, Tag 07A4] followed by the counit of
`Lf^* ⊣ Rf_*` in both tensor factors.  This file proves the three coherence properties of that
map that the source states right after the construction.

## Main results

Each is proved first in the abstract setting of an adjunction `L ⊣ R` with a bifunctor on each
side and a comparison of the two along `L`, and then instantiated at the relative cup product.

## Implementation notes

*What the source draws and what is stated here.*  All three statements of the source are the
commutativity of a square, i.e. an equality of two composites; that is what is stated, and in
each case the two composites differ.  The source draws its diagrams with `⊗^L` treated as
strictly associative and with `R(f' ∘ f)_*` *equal* to `Rf'_* ∘ Rf_*`.  Neither is an equality
here, so the constraints appear explicitly:

* For [Stacks, Tag 0FPL] the two associativity constraints — one for `⊗^L_{𝒪'}` and one for
  `⊗^L_𝒪` — are arguments, since the source's suppressed `Rf_*K ⊗ Rf_*L ⊗ Rf_*M` has to be
  bracketed to be a Lean object.
* For [Stacks, Tag 0FPM] the commutativity constraint `ψ` of [Stacks, Tag 0FPT] is an argument
  on each side, and it occurs as `ψ` on the source of the cup product and as `Rf_*ψ` on its
  target, exactly as in the source's square.
* For the composition square of [Stacks, Tag 0FPN] this file proves the version for the
  composite adjunction `L(f')^*Lf^*… ⊣ Rf_* ⋙ Rf'_*` of `CategoryTheory.Adjunction.comp`, whose
  counit is the composition of the two counits ([Stacks, Tag 0DV0]), with the composite of the
  two comparisons of [Stacks, Tag 07A4].  Its left edge is therefore not the relative cup product
  of the morphism `f' ∘ f`.  The transport to `relativeCupProduct (f'.comp f)`, along the
  composition isomorphism
  `DCAG.Cohomology.DerivedBaseChangePasting.derivedPushforwardCompIso` and using the
  compatibility of the comparison of [Stacks, Tag 07A4] with composition
  (`DCAG.Sheaves.DerivedPullback.derivedPullbackTensorIso_hom_app_comp`), is done in
  `RelativeCupProductCompositionTransport.lean`, where [Stacks, Tag 0FPN] is registered.

*The hypotheses carried beyond the source.*  The source gets its diagrams from the symmetric
monoidal structure of [Stacks, Tag 0FPT] on `D(𝒪)` and `D(𝒪')` together with the fact that
`Lf^*` is a symmetric monoidal functor for the comparison of [Stacks, Tag 07A4].  This
file is upstream of both, so the associativity and commutativity statements below take the
constraints and the monoidality of the comparison as explicit hypotheses.  For associativity
these are discharged downstream: the canonical constraint `derivedAssociator` and the
associativity law of the comparison are proved in
`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RelativeCupProductAssociativity.lean`
and `RelativeCupProductAssociativityOfToposHom.lean`, which state [Stacks, Tag 0FPL] with no
hypothesis.  For [Stacks, Tag 0FPM] the constraint `canonicalBraidingHom` of Tag 0FPT and the
braidedness of the comparison have since been supplied, and the tag is registered on
`DCAG.Cohomology.RelativeCupProductOfToposHom.relativeCupProduct_braiding` rather than here.
The composition square carries no hypothesis beyond the data of the two morphisms of
ringed topoi.

*Why the abstract layer.*  Each statement is an equality between composites of maps built from a
bifunctor applied to a pair of large objects of a derived category.  Proving the identities over
an arbitrary adjunction and arbitrary bifunctors keeps every term small; the concrete statements
are then one `exact` each.

## References

* [Stacks Project, Tag 0FPL](https://stacks.math.columbia.edu/tag/0FPL)
* [Stacks Project, Tag 0FPM](https://stacks.math.columbia.edu/tag/0FPM)
* [Stacks Project, Tag 0FPN](https://stacks.math.columbia.edu/tag/0FPN)
* [Stacks Project, Tag 0B6C](https://stacks.math.columbia.edu/tag/0B6C)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0DV0](https://stacks.math.columbia.edu/tag/0DV0)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.DerivedTensor.RingedSite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.RelativeCupProductOnRingedTopoi

universe v₀ v₁ v₂ u₀ u₁ u₂ u

/-! ### Transposition lemmas for the abstract cup product -/

section Transpose

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- The defining property of `adjunctionCupProduct`: its adjoint transpose is the comparison
followed by the counit in both factors. Tagged `@[reassoc]` so that it can be used as a rewrite
rule in the middle of a composite. -/
@[reassoc]
lemma adjunctionCupProduct_transpose (G H : D) :
    L.map (adjunctionCupProduct adj A B α G H) ≫ adj.counit.app (B.obj (G, H)) =
      α.app (R.obj G, R.obj H) ≫ B.map (adj.counit.app G ×ₘ adj.counit.app H) := by
  have h := (adj.homEquiv (A.obj (R.obj G, R.obj H)) (B.obj (G, H))).symm_apply_apply
    (α.app (R.obj G, R.obj H) ≫ B.map (adj.counit.app G ×ₘ adj.counit.app H))
  rwa [Adjunction.homEquiv_counit] at h

end Transpose

/-! ### Compatibility with composition in the abstract setting -/

section Composition

variable {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
  {Lf : C₁ ⥤ C₀} {Rf : C₀ ⥤ C₁} (adjf : Lf ⊣ Rf)
  {Lg : C₂ ⥤ C₁} {Rg : C₁ ⥤ C₂} (adjg : Lg ⊣ Rg)
  (B₀ : C₀ × C₀ ⥤ C₀) (B₁ : C₁ × C₁ ⥤ C₁) (B₂ : C₂ × C₂ ⥤ C₂)
  (αf : B₁ ⋙ Lf ⟶ Lf.prod Lf ⋙ B₀) (αg : B₂ ⋙ Lg ⟶ Lg.prod Lg ⋙ B₁)

/-- The comparison of the composite `Lg ⋙ Lf` with the two outer bifunctors: `Lf` applied to the
comparison for `Lg`, followed by the comparison for `Lf`.  This is the monoidal structure of a
composite of two monoidal functors, and it is the identification the source suppresses when it
writes `L(f' ∘ f)^*(A ⊗ B) = L(f' ∘ f)^*A ⊗ L(f' ∘ f)^*B`. -/
def compComparison : B₂ ⋙ (Lg ⋙ Lf) ⟶ (Lg ⋙ Lf).prod (Lg ⋙ Lf) ⋙ B₀ where
  app P := Lf.map (αg.app P) ≫ αf.app (Lg.obj P.1, Lg.obj P.2)
  naturality P Q h := by
    have h1 := αg.naturality h
    have h2 := αf.naturality (Lg.map h.1 ×ₘ Lg.map h.2)
    dsimp at h1 h2 ⊢
    rw [← Category.assoc, ← Lf.map_comp, h1, Lf.map_comp, Category.assoc, h2,
      ← Category.assoc]

/-- The composite comparison at a pair of objects. -/
lemma compComparison_app (P : C₂ × C₂) :
    (compComparison B₀ B₁ B₂ αf αg).app P =
      Lf.map (αg.app P) ≫ αf.app (Lg.obj P.1, Lg.obj P.2) :=
  rfl

end Composition

end DCAG.Cohomology.RelativeCupProductOnRingedTopoi

end
