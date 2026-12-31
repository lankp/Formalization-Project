/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeProjectionFormulaCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.Adjunction.BaseChangeProjectionFormulaPointwise
public import Preliminaries.Categories.Adjunction.KunnethBaseChange
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous

/-!
# Base change and the projection formula for adjunctions

Consider a square of adjunctions `Lf ⊣ Rf`, `Lf' ⊣ Rf'`, `Lg ⊣ Rg`, `Lg' ⊣ Rg'` with
`Lg ⋙ Lf' ≅ Lc ≅ Lf ⋙ Lg'`, bifunctors `TA`, `TB`, `TA'`, `TB'` on the four categories and
compatible comparisons of the four left adjoints with them. Let `J` be an object of `A` with an
isomorphism `v : TB(Lf J, K) ⟶ K`. The base change map at `K`, after `Rg`, is then a
projection-formula map up to isomorphisms. For the derived functors of a Tor-independent square of
schemes and `J` the structure sheaf, this deduces the base change isomorphism over an affine base
from the projection formula ([Stacks, Tag 08IB]).

## Main definitions

* `DCAG.CategoryTheory.BaseChange.unitDescent`: the map `TA(J, Rf K) ⟶ Rf K` that `v` induces.
* `DCAG.CategoryTheory.BaseChange.sourceTensorMap`: the map `TA(Rg (Lg J), Rf K) ⟶ Rg (Lg (Rf K))`.
* `DCAG.CategoryTheory.BaseChange.targetTensorMap`: the map `TB(Lf (Rg (Lg J)), W) ⟶ Rg' (Lg' W)`.

## Main results

* `DCAG.CategoryTheory.BaseChange.pullbackPushforwardSquare_natTrans_app`: the comparison
  `pullbackPushforwardSquare` at an object is the base change map of the transposed square.
* `DCAG.CategoryTheory.BaseChange.pushforward_map_eq_adjunctionTensorMapRight`: the image under `Rg`
  of the base change map at `K` is the projection-formula map of `Lf ⊣ Rf` at `(Rg (Lg J), K)`, up
  to isomorphisms.
* `DCAG.CategoryTheory.BaseChange.isIso_pushforward_map_of_isIso_adjunctionTensorMapRight`: the
  first is an isomorphism if the second is one.

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.TwoSquare
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### Invertibility in a bifunctor, with the witness explicit -/

section Aux

variable {C₁ : Type u₁} {C₂ : Type u₂} [Category.{v₁} C₁] [Category.{v₂} C₂]

/-- A bifunctor sends an isomorphism in the first argument and an identity in the second to an
isomorphism. -/
theorem isIso_bifunctor_map_left (F : C₁ × C₁ ⥤ C₂) {X Y : C₁} (u : X ⟶ Y) (hu : IsIso u)
    (W : C₁) : IsIso (F.map (u ×ₘ 𝟙 W)) := by
  have := hu
  exact (F.mapIso (Iso.prod (asIso u) (Iso.refl W))).isIso_hom

/-- A morphism in the first argument of a bifunctor followed by one in the second is their common
image. -/
@[reassoc]
theorem bifunctorSplitRight (F : C₁ × C₁ ⥤ C₂) {X Y Z W : C₁} (u : X ⟶ Y) (x : Z ⟶ W) :
    F.map (u ×ₘ 𝟙 Z) ≫ F.map (𝟙 Y ×ₘ x) = F.map (u ×ₘ x) := by
  rw [← F.map_comp, prod_comp]
  simp

/-- A morphism in the second argument of a bifunctor followed by one in the first is their common
image. -/
@[reassoc]
theorem bifunctorSplitLeft (F : C₁ × C₁ ⥤ C₂) {X Y Z W : C₁} (u : X ⟶ Y) (x : Z ⟶ W) :
    F.map (𝟙 X ×ₘ x) ≫ F.map (u ×ₘ 𝟙 W) = F.map (u ×ₘ x) := by
  rw [← F.map_comp, prod_comp]
  simp

/-- A bifunctor sends a pair of identities to the identity. -/
theorem bifunctorMapProdId (F : C₁ × C₁ ⥤ C₂) (X Y : C₁) :
    F.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 (F.obj (X, Y)) := by
  rw [← CategoryTheory.prod_id]
  exact F.map_id _

/-- A bifunctor sends composites in both arguments to the composite. -/
@[reassoc]
theorem bifunctorSplitBoth (F : C₁ × C₁ ⥤ C₂) {X Y Y' Z W W' : C₁} (u : X ⟶ Y) (u' : Y ⟶ Y')
    (x : Z ⟶ W) (x' : W ⟶ W') :
    F.map (u ×ₘ x) ≫ F.map (u' ×ₘ x') = F.map ((u ≫ u') ×ₘ (x ≫ x')) := by
  rw [← F.map_comp, prod_comp]

end Aux

section Square

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Rg : A' ⥤ A} {Lg' : B ⥤ B'} {Rg' : B' ⥤ B} {Lc : A ⥤ B'}

/-! ### The canonical comparison at an object -/

/-- The inverse of the comparison `squareCompositeIso` of the transposed square is
`pullbackComparisonIso`. -/
theorem squareCompositeIso_inv_app_eq (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) (E : A) :
    (DCAG.AffineProjectionFormula.squareCompositeIso ef eg).inv.app E =
      (pullbackComparisonIso eg ef).hom.app E :=
  rfl

/-- The comparison `squareCompositeIso` of the transposed square is the inverse of
`pullbackComparisonIso`. -/
theorem squareCompositeIso_hom_app_eq (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) (E : A) :
    (DCAG.AffineProjectionFormula.squareCompositeIso ef eg).hom.app E =
      (pullbackComparisonIso eg ef).inv.app E :=
  rfl

/-- The comparison `pullbackPushforwardSquare` at `E` is the base change map of the transposed
square at `Lg E`, followed by `Rg'` of the comparison of the two composites at `E`. -/
theorem pullbackPushforwardSquare_natTrans_app (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) (E : A) :
    (pullbackPushforwardSquare adjg adjg' eg ef).app E =
      map adjg adjg' ef eg (Lg.obj E) ≫ Rg'.map ((pullbackComparisonIso eg ef).hom.app E) := by
  rw [pullbackPushforwardSquare, TwoSquare.hComp]
  simp only [NatTrans.comp_app, CategoryTheory.Functor.associator_hom_app,
    CategoryTheory.Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  rfl

/-! ### The three identifications -/

/-- The map `TA(J, Rf K) ⟶ Rf K` induced by `v : TB(Lf J, K) ⟶ K`: the projection-formula map at
`(J, K)` followed by `Rf v`. -/
def unitDescent (adjf : Lf ⊣ Rf) (TA : A × A ⥤ A) (TB : B × B ⥤ B)
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K) :
    TA.obj (J, Rf.obj K) ⟶ Rf.obj K :=
  CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf J K ≫ Rf.map v

/-- The map `TB(Lf J, Lf (Rf K)) ⟶ Lf (Rf K)` given by `Lf` of `unitDescent` and the inverse of
`αf`. -/
def pulledBackUnit (adjf : Lf ⊣ Rf) (TA : A × A ⥤ A) (TB : B × B ⥤ B)
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hαf : IsIso (αf.app (J, Rf.obj K))) :
    TB.obj (Lf.obj J, Lf.obj (Rf.obj K)) ⟶ Lf.obj (Rf.obj K) :=
  haveI := hαf
  inv (αf.app (J, Rf.obj K)) ≫ Lf.map (unitDescent adjf TA TB αf J K v)

/-- The map `TA'(Lg J, Lg (Rf K)) ⟶ Lg (Rf K)` given by `Lg` of `unitDescent` and the inverse of
`αg`. -/
def sourceUnit (adjf : Lf ⊣ Rf) (TA : A × A ⥤ A) (TB : B × B ⥤ B) (TA' : A' × A' ⥤ A')
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (αg : TA ⋙ Lg ⟶ Lg.prod Lg ⋙ TA') (J : A) (K : B)
    (v : TB.obj (Lf.obj J, K) ⟶ K) (hαg : IsIso (αg.app (J, Rf.obj K))) :
    TA'.obj (Lg.obj J, Lg.obj (Rf.obj K)) ⟶ Lg.obj (Rf.obj K) :=
  haveI := hαg
  inv (αg.app (J, Rf.obj K)) ≫ Lg.map (unitDescent adjf TA TB αf J K v)

/-- The map `TA(Rg (Lg J), Rf K) ⟶ Rg (Lg (Rf K))`: the projection-formula map of `Lg ⊣ Rg` at
`(Lg J, Rf K)` followed by `Rg` of `sourceUnit`. -/
def sourceTensorMap (adjf : Lf ⊣ Rf) (adjg : Lg ⊣ Rg) (TA : A × A ⥤ A) (TB : B × B ⥤ B)
    (TA' : A' × A' ⥤ A') (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB)
    (αg : TA ⋙ Lg ⟶ Lg.prod Lg ⋙ TA') (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hαg : IsIso (αg.app (J, Rf.obj K))) :
    TA.obj (Rg.obj (Lg.obj J), Rf.obj K) ⟶ (Lg ⋙ Rg).obj (Rf.obj K) :=
  CategoryTheory.adjunctionTensorMap adjg TA TA' αg (Lg.obj J) (Rf.obj K) ≫
    Rg.map (sourceUnit adjf TA TB TA' αf αg J K v hαg)

/-- The map `TB'(Lf' (Lg J), Lg' W) ⟶ Lg' W` given by `Lg'` of a map `w : TB(Lf J, W) ⟶ W`, the
inverse of `αg'` and the comparison of the two composites at `J`. -/
def targetUnit (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) (TB : B × B ⥤ B)
    (TB' : B' × B' ⥤ B') (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB') (J : A) (W : B)
    (w : TB.obj (Lf.obj J, W) ⟶ W) (hαg' : IsIso (αg'.app (Lf.obj J, W))) :
    TB'.obj (Lf'.obj (Lg.obj J), Lg'.obj W) ⟶ Lg'.obj W :=
  haveI := hαg'
  TB'.map ((pullbackComparisonIso eg ef).hom.app J ×ₘ 𝟙 (Lg'.obj W)) ≫
    inv (αg'.app (Lf.obj J, W)) ≫ Lg'.map w

/-- The map `TB(Lf (Rg (Lg J)), W) ⟶ Rg' (Lg' W)`: the base change map of the transposed square at
`Lg J` in the first argument, the projection-formula map of `Lg' ⊣ Rg'` at `(Lf' (Lg J), W)`, and
`Rg'` of `targetUnit`. -/
def targetTensorMap (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg') (eg : Lg ⋙ Lf' ≅ Lc)
    (ef : Lf ⋙ Lg' ≅ Lc) (TB : B × B ⥤ B) (TB' : B' × B' ⥤ B')
    (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB') (J : A) (W : B) (w : TB.obj (Lf.obj J, W) ⟶ W)
    (hαg' : IsIso (αg'.app (Lf.obj J, W))) :
    TB.obj (Lf.obj (Rg.obj (Lg.obj J)), W) ⟶ (Lg' ⋙ Rg').obj W :=
  TB.map (map adjg adjg' ef eg (Lg.obj J) ×ₘ 𝟙 W) ≫
    CategoryTheory.adjunctionTensorMap adjg' TB TB' αg' (Lf'.obj (Lg.obj J)) W ≫
      Rg'.map (targetUnit eg ef TB TB' αg' J W w hαg')

/-! ### The counit clause -/

/-- The map `pulledBackUnit` followed by the counit at `K` is the counit in the second argument
followed by `v`. -/
theorem pulledBackUnit_comp_counit (adjf : Lf ⊣ Rf) (TA : A × A ⥤ A) (TB : B × B ⥤ B)
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hαf : IsIso (αf.app (J, Rf.obj K))) :
    pulledBackUnit adjf TA TB αf J K v hαf ≫ adjf.counit.app K =
      TB.map (𝟙 (Lf.obj J) ×ₘ adjf.counit.app K) ≫ v := by
  have := hαf
  have key : Lf.map (unitDescent adjf TA TB αf J K v) ≫ adjf.counit.app K =
      αf.app (J, Rf.obj K) ≫ TB.map (𝟙 (Lf.obj J) ×ₘ adjf.counit.app K) ≫ v := by
    have hc : Lf.map (Rf.map v) ≫ adjf.counit.app K =
        adjf.counit.app (TB.obj (Lf.obj J, K)) ≫ v := adjf.counit_naturality v
    rw [unitDescent, CategoryTheory.Functor.map_comp, Category.assoc, hc,
      map_adjunctionTensorMapSnd_comp_counit_assoc adjf TA TB αf J K v]
  rw [pulledBackUnit, Category.assoc, key, IsIso.inv_hom_id_assoc]

/-- The map `targetUnit` at `Lf (Rf K)` followed by `Lg'` of the counit is `Lg'` of the counit in
the second argument followed by `targetUnit` at `K`. -/
theorem targetUnit_comp_map_counit (adjf : Lf ⊣ Rf) (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (TA : A × A ⥤ A) (TB : B × B ⥤ B) (TB' : B' × B' ⥤ B')
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB') (J : A) (K : B)
    (v : TB.obj (Lf.obj J, K) ⟶ K) (hαf : IsIso (αf.app (J, Rf.obj K)))
    (hαg'₁ : IsIso (αg'.app (Lf.obj J, Lf.obj (Rf.obj K))))
    (hαg'₂ : IsIso (αg'.app (Lf.obj J, K))) :
    targetUnit eg ef TB TB' αg' J (Lf.obj (Rf.obj K))
          (pulledBackUnit adjf TA TB αf J K v hαf) hαg'₁ ≫
        Lg'.map (adjf.counit.app K) =
      TB'.map (𝟙 (Lf'.obj (Lg.obj J)) ×ₘ Lg'.map (adjf.counit.app K)) ≫
        targetUnit eg ef TB TB' αg' J K v hαg'₂ := by
  have := hαg'₁
  have := hαg'₂
  have h0 : Lg'.map (TB.map (𝟙 (Lf.obj J) ×ₘ adjf.counit.app K)) ≫
      αg'.app (Lf.obj J, K) =
      αg'.app (Lf.obj J, Lf.obj (Rf.obj K)) ≫
        TB'.map (𝟙 (Lg'.obj (Lf.obj J)) ×ₘ Lg'.map (adjf.counit.app K)) := by
    have h := αg'.naturality
      (X := ((Lf.obj J, Lf.obj (Rf.obj K)) : B × B)) (Y := ((Lf.obj J, K) : B × B))
      (𝟙 (Lf.obj J) ×ₘ adjf.counit.app K)
    simpa only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.prod_map,
      CategoryTheory.Functor.map_id] using h
  have hnat : inv (αg'.app (Lf.obj J, Lf.obj (Rf.obj K))) ≫
      Lg'.map (TB.map (𝟙 (Lf.obj J) ×ₘ adjf.counit.app K)) =
      TB'.map (𝟙 (Lg'.obj (Lf.obj J)) ×ₘ Lg'.map (adjf.counit.app K)) ≫
        inv (αg'.app (Lf.obj J, K)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact h0
  rw [targetUnit, targetUnit]
  simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp Lg' (pulledBackUnit adjf TA TB αf J K v hαf)
      (adjf.counit.app K),
    pulledBackUnit_comp_counit adjf TA TB αf J K v hαf,
    CategoryTheory.Functor.map_comp Lg' (TB.map (𝟙 (Lf.obj J) ×ₘ adjf.counit.app K)) v,
    reassoc_of% hnat, bifunctorSplitRight_assoc, bifunctorSplitLeft_assoc]

/-- The map `targetTensorMap` at `Lf (Rf K)` followed by `Lg' ⋙ Rg'` of the counit is the counit in
the second argument followed by `targetTensorMap` at `K`. -/
theorem targetTensorMap_comp_map_counit (adjf : Lf ⊣ Rf) (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (TA : A × A ⥤ A) (TB : B × B ⥤ B) (TB' : B' × B' ⥤ B')
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB') (J : A) (K : B)
    (v : TB.obj (Lf.obj J, K) ⟶ K) (hαf : IsIso (αf.app (J, Rf.obj K)))
    (hαg'₁ : IsIso (αg'.app (Lf.obj J, Lf.obj (Rf.obj K))))
    (hαg'₂ : IsIso (αg'.app (Lf.obj J, K))) :
    targetTensorMap adjg adjg' eg ef TB TB' αg' J (Lf.obj (Rf.obj K))
          (pulledBackUnit adjf TA TB αf J K v hαf) hαg'₁ ≫
        (Lg' ⋙ Rg').map (adjf.counit.app K) =
      TB.map (𝟙 (Lf.obj (Rg.obj (Lg.obj J))) ×ₘ adjf.counit.app K) ≫
        targetTensorMap adjg adjg' eg ef TB TB' αg' J K v hαg'₂ := by
  have hnat : TB.map (𝟙 (Rg'.obj (Lf'.obj (Lg.obj J))) ×ₘ adjf.counit.app K) ≫
      CategoryTheory.adjunctionTensorMap adjg' TB TB' αg' (Lf'.obj (Lg.obj J)) K =
      CategoryTheory.adjunctionTensorMap adjg' TB TB' αg'
          (Lf'.obj (Lg.obj J)) (Lf.obj (Rf.obj K)) ≫
        Rg'.map (TB'.map (𝟙 (Lf'.obj (Lg.obj J)) ×ₘ Lg'.map (adjf.counit.app K))) := by
    have h := CategoryTheory.adjunctionTensorMap_natural adjg' TB TB' αg'
      (𝟙 (Lf'.obj (Lg.obj J)))
      (show Lf.obj (Rf.obj K) ⟶ K from adjf.counit.app K)
    simpa only [CategoryTheory.Functor.map_id] using h
  rw [targetTensorMap, targetTensorMap]
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.id_obj, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp Rg'
      (targetUnit eg ef TB TB' αg' J (Lf.obj (Rf.obj K))
        (pulledBackUnit adjf TA TB αf J K v hαf) hαg'₁) (Lg'.map (adjf.counit.app K)),
    targetUnit_comp_map_counit adjf eg ef TA TB TB' αf αg' J K v hαf hαg'₁ hαg'₂,
    CategoryTheory.Functor.map_comp Rg'
      (TB'.map (𝟙 (Lf'.obj (Lg.obj J)) ×ₘ Lg'.map (adjf.counit.app K)))
      (targetUnit eg ef TB TB' αg' J K v hαg'₂),
    ← reassoc_of% hnat, bifunctorSplitRight_assoc, bifunctorSplitLeft_assoc]

end Square

/-! ### The coherence -/

section Coherence

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'}
  {Lg : A ⥤ A'} {Rg : A' ⥤ A} {Lg' : B ⥤ B'} {Rg' : B' ⥤ B} {Lc : A ⥤ B'}

/-- The comparison `αf'` at `(Lg J, Lg (Rf K))` followed by `targetUnit` is `Lf'` of `sourceUnit`,
up to the comparison of the two composites. -/
theorem αf'_app_comp_targetUnit (adjf : Lf ⊣ Rf)
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (TA : A × A ⥤ A) (TB : B × B ⥤ B) (TA' : A' × A' ⥤ A') (TB' : B' × B' ⥤ B')
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (αf' : TA' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ TB')
    (αg : TA ⋙ Lg ⟶ Lg.prod Lg ⋙ TA') (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB')
    (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hαf : IsIso (αf.app (J, Rf.obj K))) (hαg : IsIso (αg.app (J, Rf.obj K)))
    (hαg'₁ : IsIso (αg'.app (Lf.obj J, Lf.obj (Rf.obj K))))
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible ef eg
      TA TB TA' TB' αg αg' αf αf' J (Rf.obj K)) :
    αf'.app (Lg.obj J, Lg.obj (Rf.obj K)) ≫
        TB'.map (𝟙 (Lf'.obj (Lg.obj J)) ×ₘ
          (pullbackComparisonIso eg ef).hom.app (Rf.obj K)) ≫
          targetUnit eg ef TB TB' αg' J (Lf.obj (Rf.obj K))
            (pulledBackUnit adjf TA TB αf J K v hαf) hαg'₁ =
      Lf'.map (sourceUnit adjf TA TB TA' αf αg J K v hαg) ≫
        (pullbackComparisonIso eg ef).hom.app (Rf.obj K) := by
  have := hαf
  have := hαg
  have := hαg'₁
  have hmain : Lf'.map (αg.app (J, Rf.obj K)) ≫ αf'.app (Lg.obj J, Lg.obj (Rf.obj K)) =
      (pullbackComparisonIso eg ef).hom.app (TA.obj (J, Rf.obj K)) ≫
        (Lg'.map (αf.app (J, Rf.obj K)) ≫
          αg'.app (Lf.obj J, Lf.obj (Rf.obj K)) ≫
            TB'.map ((pullbackComparisonIso eg ef).inv.app J ×ₘ
              (pullbackComparisonIso eg ef).inv.app (Rf.obj K))) := by
    rw [DCAG.AffineProjectionFormula.TensorComparisonCompatible] at hsq
    simp only [squareCompositeIso_hom_app_eq] at hsq
    rw [hsq, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have hc : Lf'.map (Lg.map (unitDescent adjf TA TB αf J K v)) ≫
      (pullbackComparisonIso eg ef).hom.app (Rf.obj K) =
      (pullbackComparisonIso eg ef).hom.app (TA.obj (J, Rf.obj K)) ≫
        Lg'.map (Lf.map (unitDescent adjf TA TB αf J K v)) := by
    have h := (pullbackComparisonIso eg ef).hom.naturality
      (unitDescent adjf TA TB αf J K v)
    simpa only [CategoryTheory.Functor.comp_map] using h
  rw [sourceUnit, CategoryTheory.Functor.map_comp, Category.assoc, hc,
    CategoryTheory.Functor.map_inv, IsIso.eq_inv_comp, targetUnit]
  simp only [CategoryTheory.Functor.comp_obj]
  rw [bifunctorSplitLeft_assoc, reassoc_of% hmain, bifunctorSplitBoth_assoc,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app, bifunctorMapProdId]
  simp only [CategoryTheory.Functor.comp_obj, Category.id_comp]
  rw [IsIso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, pulledBackUnit,
    IsIso.hom_inv_id_assoc]

/-- The comparison `αf` at `(Rg (Lg J), Rf K)` followed by `targetTensorMap` at `Lf (Rf K)` is `Lf`
of `sourceTensorMap` followed by `pullbackPushforwardSquare` at `Rf K` ([Stacks, Tag 0B6B], for the
transposed square). -/
theorem αf_app_comp_targetTensorMap (adjf : Lf ⊣ Rf) (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (TA : A × A ⥤ A) (TB : B × B ⥤ B) (TA' : A' × A' ⥤ A') (TB' : B' × B' ⥤ B')
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (αf' : TA' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ TB')
    (αg : TA ⋙ Lg ⟶ Lg.prod Lg ⋙ TA') (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB')
    (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hαf : IsIso (αf.app (J, Rf.obj K))) (hαg : IsIso (αg.app (J, Rf.obj K)))
    (hαg'₁ : IsIso (αg'.app (Lf.obj J, Lf.obj (Rf.obj K))))
    (hsq₁ : DCAG.AffineProjectionFormula.TensorComparisonCompatible ef eg
      TA TB TA' TB' αg αg' αf αf' (Rg.obj (Lg.obj J)) (Rf.obj K))
    (hsq₂ : DCAG.AffineProjectionFormula.TensorComparisonCompatible ef eg
      TA TB TA' TB' αg αg' αf αf' J (Rf.obj K)) :
    αf.app (Rg.obj (Lg.obj J), Rf.obj K) ≫
        targetTensorMap adjg adjg' eg ef TB TB' αg' J (Lf.obj (Rf.obj K))
          (pulledBackUnit adjf TA TB αf J K v hαf) hαg'₁ =
      Lf.map (sourceTensorMap adjf adjg TA TB TA' αf αg J K v hαg) ≫
        (pullbackPushforwardSquare adjg adjg' eg ef).app (Rf.obj K) := by
  have h0 := DCAG.AffineProjectionFormula.adjunctionTensorMap_baseChange_square
    adjg adjg' ef eg TA TB TA' TB' αg αg' αf αf' (Lg.obj J) (Rf.obj K) hsq₁
  simp only [squareCompositeIso_inv_app_eq] at h0
  have hstar := αf'_app_comp_targetUnit adjf eg ef TA TB TA' TB' αf αf' αg αg'
    J K v hαf hαg hαg'₁ hsq₂
  have hnat := map_naturality adjg adjg' ef eg (sourceUnit adjf TA TB TA' αf αg J K v hαg)
  rw [targetTensorMap, sourceTensorMap, pullbackPushforwardSquare_natTrans_app]
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_obj,
    Category.assoc]
  rw [reassoc_of% h0, ← CategoryTheory.Functor.map_comp Rg', Category.assoc, hstar,
    CategoryTheory.Functor.map_comp Rg', ← reassoc_of% hnat]

end Coherence

/-! ### Invertibility, and the conclusion -/

section Conclusion

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Rg : A' ⥤ A} {Lg' : B ⥤ B'} {Rg' : B' ⥤ B} {Lc : A ⥤ B'}

/-- The map `unitDescent` is an isomorphism if `v` and the projection-formula map of `Lf ⊣ Rf` at
`(J, K)` are. -/
theorem isIso_unitDescent (adjf : Lf ⊣ Rf) (TA : A × A ⥤ A) (TB : B × B ⥤ B)
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hv : IsIso v)
    (hd : IsIso (CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf J K)) :
    IsIso (unitDescent adjf TA TB αf J K v) := by
  have := hd
  have := hv
  rw [unitDescent]
  infer_instance

/-- The map `pulledBackUnit` is an isomorphism if `v` and the projection-formula map of `Lf ⊣ Rf` at
`(J, K)` are. -/
theorem isIso_pulledBackUnit (adjf : Lf ⊣ Rf) (TA : A × A ⥤ A) (TB : B × B ⥤ B)
    (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hv : IsIso v)
    (hd : IsIso (CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf J K))
    (hαf : IsIso (αf.app (J, Rf.obj K))) :
    IsIso (pulledBackUnit adjf TA TB αf J K v hαf) := by
  have := hαf
  have := isIso_unitDescent adjf TA TB αf J K v hv hd
  rw [pulledBackUnit]
  infer_instance

/-- The map `sourceTensorMap` is an isomorphism if `v` and the projection-formula maps of `Lf ⊣ Rf`
at `(J, K)` and of `Lg ⊣ Rg` at `(Lg J, Rf K)` are. -/
theorem isIso_sourceTensorMap (adjf : Lf ⊣ Rf) (adjg : Lg ⊣ Rg) (TA : A × A ⥤ A)
    (TB : B × B ⥤ B) (TA' : A' × A' ⥤ A') (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB)
    (αg : TA ⋙ Lg ⟶ Lg.prod Lg ⋙ TA') (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)
    (hv : IsIso v)
    (hd : IsIso (CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf J K))
    (hαg : IsIso (αg.app (J, Rf.obj K)))
    (hp : IsIso (CategoryTheory.adjunctionTensorMap adjg TA TA' αg (Lg.obj J) (Rf.obj K))) :
    IsIso (sourceTensorMap adjf adjg TA TB TA' αf αg J K v hαg) := by
  have := hαg
  have := hp
  have := isIso_unitDescent adjf TA TB αf J K v hv hd
  have : IsIso (sourceUnit adjf TA TB TA' αf αg J K v hαg) := by
    rw [sourceUnit]; infer_instance
  rw [sourceTensorMap]
  infer_instance

/-- The map `targetTensorMap` at `W` is an isomorphism if `w`, the base change map of the transposed
square at `Lg J` and the projection-formula map of `Lg' ⊣ Rg'` at `(Lf' (Lg J), W)` are. -/
theorem isIso_targetTensorMap (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg') (eg : Lg ⋙ Lf' ≅ Lc)
    (ef : Lf ⋙ Lg' ≅ Lc) (TB : B × B ⥤ B) (TB' : B' × B' ⥤ B')
    (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB') (J : A) (W : B) (w : TB.obj (Lf.obj J, W) ⟶ W)
    (hw : IsIso w) (hαg' : IsIso (αg'.app (Lf.obj J, W)))
    (hθ : IsIso (map adjg adjg' ef eg (Lg.obj J)))
    (hp' : IsIso
      (CategoryTheory.adjunctionTensorMap adjg' TB TB' αg' (Lf'.obj (Lg.obj J)) W)) :
    IsIso (targetTensorMap adjg adjg' eg ef TB TB' αg' J W w hαg') := by
  have := hαg'
  have := hp'
  have := isIso_bifunctor_map_left TB (map adjg adjg' ef eg (Lg.obj J)) hθ W
  have := isIso_bifunctor_map_left TB' ((pullbackComparisonIso eg ef).hom.app J)
    (((pullbackComparisonIso eg ef).app J).isIso_hom) (Lg'.obj W)
  have := hw
  have : IsIso (targetUnit eg ef TB TB' αg' J W w hαg') := by
    rw [targetUnit]; infer_instance
  rw [targetTensorMap]
  infer_instance

variable (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  (TA : A × A ⥤ A) (TB : B × B ⥤ B) (TA' : A' × A' ⥤ A') (TB' : B' × B' ⥤ B')
  (αf : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (αf' : TA' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ TB')
  (αg : TA ⋙ Lg ⟶ Lg.prod Lg ⋙ TA') (αg' : TB ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TB')
  (J : A) (K : B) (v : TB.obj (Lf.obj J, K) ⟶ K)

/-- The map `sourceTensorMap` followed by `Rg` of the base change map at `K` is the
projection-formula map of `Lf ⊣ Rf` at `(Rg (Lg J), K)`, followed by `Rf` of `targetTensorMap` at
`K` and the isomorphism `Rg' ⋙ Rf ≅ Rf' ⋙ Rg`. -/
theorem pushforward_map_eq_adjunctionTensorMapRight (hv : IsIso v)
    (hd : IsIso (CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf J K))
    (hαf : IsIso (αf.app (J, Rf.obj K))) (hαg : IsIso (αg.app (J, Rf.obj K)))
    (hαg'₁ : IsIso (αg'.app (Lf.obj J, Lf.obj (Rf.obj K))))
    (hαg'₂ : IsIso (αg'.app (Lf.obj J, K)))
    (hp : IsIso (CategoryTheory.adjunctionTensorMap adjg TA TA' αg (Lg.obj J) (Rf.obj K)))
    (hp'₁ : IsIso (CategoryTheory.adjunctionTensorMap adjg' TB TB' αg'
      (Lf'.obj (Lg.obj J)) (Lf.obj (Rf.obj K))))
    (hp'₂ : IsIso
      (CategoryTheory.adjunctionTensorMap adjg' TB TB' αg' (Lf'.obj (Lg.obj J)) K))
    (hθ : IsIso (map adjg adjg' ef eg (Lg.obj J)))
    (hsq₁ : DCAG.AffineProjectionFormula.TensorComparisonCompatible ef eg
      TA TB TA' TB' αg αg' αf αf' (Rg.obj (Lg.obj J)) (Rf.obj K))
    (hsq₂ : DCAG.AffineProjectionFormula.TensorComparisonCompatible ef eg
      TA TB TA' TB' αg αg' αf αf' J (Rf.obj K)) :
    sourceTensorMap adjf adjg TA TB TA' αf αg J K v hαg ≫ Rg.map (map adjf adjf' eg ef K) =
      CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf
          (Rg.obj (Lg.obj J)) K ≫
        Rf.map (targetTensorMap adjg adjg' eg ef TB TB' αg' J K v hαg'₂) ≫
          (rightCompositeIso adjf adjf' adjg adjg' eg ef).hom.app (Lg'.obj K) := by
  let s := sourceTensorMap adjf adjg TA TB TA' αf αg J K v hαg
  let t := targetTensorMap adjg adjg' eg ef TB TB' αg' J K v hαg'₂
  let t₁ := targetTensorMap adjg adjg' eg ef TB TB' αg' J (Lf.obj (Rf.obj K))
    (pulledBackUnit adjf TA TB αf J K v hαf) hαg'₁
  have h₁ : IsIso s := isIso_sourceTensorMap adjf adjg TA TB TA' αf αg J K v hv hd hαg hp
  have h₂ : IsIso t₁ := isIso_targetTensorMap adjg adjg' eg ef TB TB' αg' J (Lf.obj (Rf.obj K)) _
    (isIso_pulledBackUnit adjf TA TB αf J K v hv hd hαf) hαg'₁ hθ hp'₁
  have h₃ : IsIso t := isIso_targetTensorMap adjg adjg' eg ef TB TB' αg' J K v hv hαg'₂ hθ hp'₂
  have hcompat : (pullbackPushforwardSquare adjg adjg' eg ef).app (Rf.obj K) =
      Lf.map (inv s) ≫ αf.app (Rg.obj (Lg.obj J), Rf.obj K) ≫ t₁ := by
    rw [CategoryTheory.Functor.map_inv, IsIso.eq_inv_comp]
    exact (αf_app_comp_targetTensorMap adjf adjg adjg' eg ef TA TB TA' TB' αf αf' αg αg' J K v
      hαf hαg hαg'₁ hsq₁ hsq₂).symm
  have hcounit : (Lg' ⋙ Rg').map (adjf.counit.app K) ≫ inv t =
      inv t₁ ≫ TB.map (𝟙 (Lf.obj (Rg.obj (Lg.obj J))) ×ₘ adjf.counit.app K) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact targetTensorMap_comp_map_counit adjf adjg adjg' eg ef TA TB TB' αf αg' J K v
      hαf hαg'₁ hαg'₂
  rw [pushforward_map_eq adjf adjf' adjg adjg' eg ef K, projectionTwoSquare,
    mateEquiv_app_eq_adjunctionTensorMapSnd_of_app adjf
      (pullbackPushforwardSquare adjg adjg' eg ef) TA TB αf (Rg.obj (Lg.obj J)) K (asIso s).symm
      (asIso t₁).symm (asIso t).symm hcompat hcounit]
  simp only [Iso.symm_hom, asIso_inv, Iso.symm_inv, asIso_hom, Category.assoc]
  exact IsIso.hom_inv_id_assoc s _

/-- The image under `Rg` of the base change map at `K` is an isomorphism if the projection-formula
map of `Lf ⊣ Rf` at `(Rg (Lg J), K)` is one. -/
theorem isIso_pushforward_map_of_isIso_adjunctionTensorMapRight (hv : IsIso v)
    (hd : IsIso (CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf J K))
    (hαf : IsIso (αf.app (J, Rf.obj K))) (hαg : IsIso (αg.app (J, Rf.obj K)))
    (hαg'₁ : IsIso (αg'.app (Lf.obj J, Lf.obj (Rf.obj K))))
    (hαg'₂ : IsIso (αg'.app (Lf.obj J, K)))
    (hp : IsIso (CategoryTheory.adjunctionTensorMap adjg TA TA' αg (Lg.obj J) (Rf.obj K)))
    (hp'₁ : IsIso (CategoryTheory.adjunctionTensorMap adjg' TB TB' αg'
      (Lf'.obj (Lg.obj J)) (Lf.obj (Rf.obj K))))
    (hp'₂ : IsIso
      (CategoryTheory.adjunctionTensorMap adjg' TB TB' αg' (Lf'.obj (Lg.obj J)) K))
    (hθ : IsIso (map adjg adjg' ef eg (Lg.obj J)))
    (hsq₁ : DCAG.AffineProjectionFormula.TensorComparisonCompatible ef eg
      TA TB TA' TB' αg αg' αf αf' (Rg.obj (Lg.obj J)) (Rf.obj K))
    (hsq₂ : DCAG.AffineProjectionFormula.TensorComparisonCompatible ef eg
      TA TB TA' TB' αg αg' αf αf' J (Rf.obj K))
    (h : IsIso (CategoryTheory.adjunctionTensorMapSnd adjf TA TB αf
      (Rg.obj (Lg.obj J)) K)) :
    IsIso (Rg.map (map adjf adjf' eg ef K)) := by
  have h₁ := isIso_sourceTensorMap adjf adjg TA TB TA' αf αg J K v hv hd hαg hp
  have h₃ := isIso_targetTensorMap adjg adjg' eg ef TB TB' αg' J K v hv hαg'₂ hθ hp'₂
  have := h
  have : IsIso (sourceTensorMap adjf adjg TA TB TA' αf αg J K v hαg ≫
      Rg.map (map adjf adjf' eg ef K)) := by
    rw [pushforward_map_eq_adjunctionTensorMapRight adjf adjf' adjg adjg' eg ef
      TA TB TA' TB' αf αf' αg αg' J K v hv hd hαf hαg hαg'₁ hαg'₂ hp hp'₁ hp'₂ hθ hsq₁ hsq₂]
    infer_instance
  exact IsIso.of_isIso_comp_left (sourceTensorMap adjf adjg TA TB TA' αf αg J K v hαg)
    (Rg.map (map adjf adjf' eg ef K))

end Conclusion

end DCAG.CategoryTheory.BaseChange

end
