/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/RelativeCupProductBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorIsoCompositionLaw
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProductCoherence
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# Derived pullback and tensor products around a commutative square

Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`, `f' : X' ⟶ Y'`,
`g : Y' ⟶ Y` and `g' : X' ⟶ X`. The two composites `Lg^* ⋙ Lf'^*` and `Lf^* ⋙ Lg'^*` are isomorphic.
This isomorphism is compatible with the comparisons of these functors with derived tensor products.

## Main definitions

* `DCAG.Cohomology.DerivedRelativeCupProduct.ComparisonCompatibleWithSquare`: the condition on
  functors and bifunctors.

## Main results

* `DCAG.Cohomology.DerivedRelativeCupProduct.derivedPullbackTensorIso_comparison_square`: the
  statement.

## References

* [Stacks Project, Tag 0H99](https://stacks.math.columbia.edu/tag/0H99)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedRelativeCupProduct

/-! ### Composites of comparisons -/

section Cancellation

universe v₁ v₂ u₁ u₂ w₁

/-- Suppose that the comparisons of the two composites around a square are compatible with
composition, and that their targets are identified compatibly. Then the isomorphism of the two
composites is compatible with the comparisons. -/
private lemma comparison_square_of_composition_laws {D : Type u₁} [Category.{v₁} D]
    {u w₁ w₂ v m₁ m₂ bu bw₁ bw₂ bv : D}
    (c₁ : u ⟶ w₁) (e : w₁ ⟶ w₂) (c₂ : v ⟶ w₂) (c₂inv : w₂ ⟶ v)
    (C₁a : u ⟶ m₁) (C₁b : m₁ ⟶ bu) (A₁ : w₁ ⟶ bw₁) (A₂ : w₂ ⟶ bw₂)
    (C₂a : v ⟶ m₂) (C₂b : m₂ ⟶ bv)
    (mc₁ : bu ⟶ bw₁) (me : bw₁ ⟶ bw₂) (mc₂ : bv ⟶ bw₂) (mc₂inv : bw₂ ⟶ bv)
    (κ : u ⟶ v) (mκ : bu ⟶ bv)
    (hκ : κ = (c₁ ≫ e) ≫ c₂inv) (hmκ : mκ = mc₁ ≫ me ≫ mc₂inv)
    (hc₂ : c₂inv ≫ c₂ = 𝟙 w₂) (hmc₂ : mc₂ ≫ mc₂inv = 𝟙 bv)
    (ha : c₁ ≫ A₁ = C₁a ≫ C₁b ≫ mc₁) (hb : c₂ ≫ A₂ = C₂a ≫ C₂b ≫ mc₂)
    (hcc : A₁ ≫ me = e ≫ A₂) :
    (C₁a ≫ C₁b) ≫ mκ = κ ≫ C₂a ≫ C₂b := by
  have h : c₂ ≫ A₂ ≫ mc₂inv = C₂a ≫ C₂b := by
    rw [reassoc_of% hb, hmc₂, Category.comp_id]
  have hA₂ : A₂ ≫ mc₂inv = c₂inv ≫ C₂a ≫ C₂b := by rw [← h, reassoc_of% hc₂]
  rw [hκ, hmκ]
  simp only [Category.assoc]
  rw [← reassoc_of% ha, reassoc_of% hcc, hA₂]

/-- Let `Φ i` be a family of functors with comparisons `α i` of bifunctors along them. If `i = j`,
then the isomorphism `Φ i ≅ Φ j` is compatible with `α i` and `α j`. -/
private lemma comparison_eqToIso_transport {A : Type u₁} {B : Type u₂}
    [Category.{v₁} A] [Category.{v₂} B]
    {ι : Type w₁} (AP : A × A ⥤ A) (AQ : B × B ⥤ B) (Φ : ι → (A ⥤ B))
    (α : ∀ i, AP ⋙ Φ i ⟶ (Φ i).prod (Φ i) ⋙ AQ) {i j : ι} (e : i = j) (M N : A) :
    (α i).app (M, N) ≫
        AQ.map ((eqToIso (congrArg Φ e)).hom.app M ×ₘ (eqToIso (congrArg Φ e)).hom.app N) =
      (eqToIso (congrArg Φ e)).hom.app (AP.obj (M, N)) ≫ (α j).app (M, N) := by
  subst e
  simp

/-- A bifunctor applied to a pair of three-fold composites splits into three applications. -/
private lemma map_mkHom_comp₃ {A B : Type u₁} [Category.{v₁} A] [Category.{v₁} B]
    (T : A × A ⥤ B) {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : A}
    (p₁ : a₁ ⟶ a₂) (p₂ : a₂ ⟶ a₃) (p₃ : a₃ ⟶ a₄)
    (q₁ : b₁ ⟶ b₂) (q₂ : b₂ ⟶ b₃) (q₃ : b₃ ⟶ b₄) :
    T.map (((p₁ ≫ p₂) ≫ p₃) ×ₘ ((q₁ ≫ q₂) ≫ q₃)) =
      T.map (p₁ ×ₘ q₁) ≫ T.map (p₂ ×ₘ q₂) ≫ T.map (p₃ ×ₘ q₃) := by
  rw [show (((p₁ ≫ p₂) ≫ p₃) ×ₘ ((q₁ ≫ q₂) ≫ q₃) : ((a₁, b₁) : A × A) ⟶ (a₄, b₄)) =
      (p₁ ×ₘ q₁) ≫ (p₂ ×ₘ q₂) ≫ (p₃ ×ₘ q₃) from
        CategoryTheory.Prod.hom_ext (Category.assoc p₁ p₂ p₃) (Category.assoc q₁ q₂ q₃),
    T.map_comp, T.map_comp]

/-- A bifunctor applied to a pair of mutually inverse morphisms in each factor is the identity. -/
private lemma map_mkHom_comp_id {A B : Type u₁} [Category.{v₁} A] [Category.{v₁} B]
    (T : A × A ⥤ B) {a₁ a₂ b₁ b₂ : A} {p : a₁ ⟶ a₂} {p' : a₂ ⟶ a₁} {q : b₁ ⟶ b₂} {q' : b₂ ⟶ b₁}
    (hp : p ≫ p' = 𝟙 a₁) (hq : q ≫ q' = 𝟙 b₁) :
    T.map (p ×ₘ q) ≫ T.map (p' ×ₘ q') = 𝟙 (T.obj (a₁, b₁)) := by
  rw [← T.map_comp,
    show ((p ×ₘ q) ≫ (p' ×ₘ q') : ((a₁, b₁) : A × A) ⟶ (a₁, b₁)) = 𝟙 (a₁, b₁) from
      CategoryTheory.Prod.hom_ext hp hq,
    T.map_id]

end Cancellation

/-! ### Compatibility around a square -/

section Predicates

universe w₁

variable {P P' Q Q' : Type*} [Category P] [Category P'] [Category Q] [Category Q']

/-- Let `Lg ⋙ Lf' ≅ Lc` and `Lf ⋙ Lg' ≅ Lc` be isomorphisms of functors, each factor having a
comparison with bifunctors. This is the condition that the resulting isomorphism
`Lg ⋙ Lf' ≅ Lf ⋙ Lg'` is compatible with the comparisons of the composites. -/
def ComparisonCompatibleWithSquare
    {Lg : P ⥤ P'} {Lf' : P' ⥤ Q'} {Lf : P ⥤ Q} {Lg' : Q ⥤ Q'} {Lc : P ⥤ Q'}
    (AP : P × P ⥤ P) (AP' : P' × P' ⥤ P') (AQ : Q × Q ⥤ Q) (AQ' : Q' × Q' ⥤ Q')
    (αg : AP ⋙ Lg ⟶ Lg.prod Lg ⋙ AP') (αf' : AP' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ AQ')
    (αf : AP ⋙ Lf ⟶ Lf.prod Lf ⋙ AQ) (αg' : AQ ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ AQ')
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) : Prop :=
  ∀ M N : P,
    (DCAG.Cohomology.RelativeCupProductOnRingedTopoi.compComparison
          AQ' AP' AP αf' αg).app (M, N) ≫
        AQ'.map ((eg.hom ≫ ef.inv).app M ×ₘ (eg.hom ≫ ef.inv).app N) =
      (eg.hom ≫ ef.inv).app (AP.obj (M, N)) ≫
        (DCAG.Cohomology.RelativeCupProductOnRingedTopoi.compComparison
          AQ' AQ AP αg' αf).app (M, N)

/-- Let `Φ i` be a family of functors with comparisons `α i`, and `i = j`. Suppose that
`Lg ⋙ Lf' ≅ Φ i` and `Lf ⋙ Lg' ≅ Φ j` are compatible with the comparisons. Then the condition
`ComparisonCompatibleWithSquare` holds. -/
lemma comparisonCompatibleWithSquare_of_composition_laws
    {Lg : P ⥤ P'} {Lf' : P' ⥤ Q'} {Lf : P ⥤ Q} {Lg' : Q ⥤ Q'}
    (AP : P × P ⥤ P) (AP' : P' × P' ⥤ P') (AQ : Q × Q ⥤ Q) (AQ' : Q' × Q' ⥤ Q')
    (αg : AP ⋙ Lg ⟶ Lg.prod Lg ⋙ AP') (αf' : AP' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ AQ')
    (αf : AP ⋙ Lf ⟶ Lf.prod Lf ⋙ AQ) (αg' : AQ ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ AQ')
    {ι : Type w₁} (Φ : ι → (P ⥤ Q'))
    (α : ∀ i, AP ⋙ Φ i ⟶ (Φ i).prod (Φ i) ⋙ AQ') {i j : ι} (e : i = j)
    (c₁ : Lg ⋙ Lf' ≅ Φ i) (ef : Lf ⋙ Lg' ≅ Φ j)
    (eg : Lg ⋙ Lf' ≅ Φ j) (heg : eg = c₁ ≪≫ eqToIso (congrArg Φ e))
    (ha : Functor.whiskerLeft AP c₁.hom ≫ α i =
      Functor.whiskerRight αg Lf' ≫ Functor.whiskerLeft (Lg.prod Lg) αf' ≫
        Functor.whiskerRight (NatTrans.prod c₁.hom c₁.hom) AQ')
    (hb : Functor.whiskerLeft AP ef.hom ≫ α j =
      Functor.whiskerRight αf Lg' ≫ Functor.whiskerLeft (Lf.prod Lf) αg' ≫
        Functor.whiskerRight (NatTrans.prod ef.hom ef.hom) AQ') :
    ComparisonCompatibleWithSquare AP AP' AQ AQ' αg αf' αf αg' eg ef := by
  subst heg
  intro M N
  exact comparison_square_of_composition_laws
    (c₁.hom.app (AP.obj (M, N))) ((eqToIso (congrArg Φ e)).hom.app (AP.obj (M, N)))
    (ef.hom.app (AP.obj (M, N))) (ef.inv.app (AP.obj (M, N)))
    (Lf'.map (αg.app (M, N))) (αf'.app (Lg.obj M, Lg.obj N))
    ((α i).app (M, N)) ((α j).app (M, N))
    (Lg'.map (αf.app (M, N))) (αg'.app (Lf.obj M, Lf.obj N))
    (AQ'.map (c₁.hom.app M ×ₘ c₁.hom.app N))
    (AQ'.map ((eqToIso (congrArg Φ e)).hom.app M ×ₘ (eqToIso (congrArg Φ e)).hom.app N))
    (AQ'.map (ef.hom.app M ×ₘ ef.hom.app N))
    (AQ'.map (ef.inv.app M ×ₘ ef.inv.app N))
    _ _ rfl (map_mkHom_comp₃ AQ' _ _ _ _ _ _) (ef.inv_hom_id_app _)
    (map_mkHom_comp_id AQ' (ef.hom_inv_id_app M) (ef.hom_inv_id_app N))
    (NatTrans.congr_app ha (M, N)) (NatTrans.congr_app hb (M, N))
    (comparison_eqToIso_transport AP AQ' Φ α e M N)

end Predicates

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### The compatibility for ringed spaces -/

section Canonical

variable {X' X Y' Y : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) (sq : g' ≫ f = f' ≫ g)
  [HasSheafify (Opens.grothendieckTopology X'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`,
`f' : X' ⟶ Y'`, `g : Y' ⟶ Y` and `g' : X' ⟶ X`. The isomorphism `Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ Lg'^*` is
compatible with the comparisons of these functors with derived tensor products. -/
theorem derivedPullbackTensorIso_comparison_square :
    ComparisonCompatibleWithSquare
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y'.sheaf))
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X'.sheaf))
      (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison g)
      (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f')
      (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f)
      (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison g')
      (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g' f' f g sq)
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g' f) :=
  comparisonCompatibleWithSquare_of_composition_laws
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y'.sheaf))
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X'.sheaf))
    (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison g)
    (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f')
    (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f)
    (DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison g')
    (fun h : X' ⟶ Y ↦ DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback h)
    (fun h ↦ DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison h) sq.symm
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f' g)
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g' f)
    (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g' f' f g sq) rfl
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_comp f' g)
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_comp g' f)

end Canonical

end DCAG.Cohomology.DerivedRelativeCupProduct

end
