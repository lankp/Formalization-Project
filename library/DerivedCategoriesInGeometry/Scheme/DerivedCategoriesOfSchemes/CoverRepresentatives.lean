/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/CoverRepresentatives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangePasting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoverStep

/-!
# Pulling a base-change datum back along a square of morphisms

Let `K` be an object of `D(𝒪_X)`, `K'` one of `D(𝒪_{X'})` and `φ : L(g')^*K ⟶ K'`.  A commutative
square

```
Z' --g_Z--> Z
|           |
j'          j
v           v
X' --g'---> X
```

pulls the datum `(K, K', φ)` back to the datum `(Lj^*K, L(j')^*K', φ_j)` on `Z`, where `φ_j` is
`L(g_Z)^*Lj^*K ≅ L(g_Z ≫ j)^*K = L(j' ≫ g')^*K ≅ L(j')^*L(g')^*K` followed by `L(j')^*φ`.  Pulling
back along two stacked squares agrees with pulling back along the outer rectangle, up to the
composition isomorphisms of Stacks 0D5S.

## Main definitions

* `DCAG.Cohomology.BaseChangeCover.pullDatum`: the pulled-back datum `φ_j`.

## Main results

* `DCAG.Cohomology.BaseChangeCover.pullDatum_comp`: pulling back along two stacked squares is
  pulling back along the outer rectangle.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.Cohomology.BaseChangeCover

/-- Cancelling three epimorphisms in front of two composites given by a factorization. -/
theorem paste_datum {C : Type*} [Category* C] {P Q R₁ S₁ T₁ V₁ W₁ : C}
    (m₁ : P ⟶ Q) (DR : R₁ ⟶ Q) (d1 : S₁ ⟶ P) (d2 : T₁ ⟶ S₁) (ci : R₁ ⟶ T₁)
    [IsIso d1] [IsIso d2] [IsIso ci] (hp : DR = ci ≫ d2 ≫ d1 ≫ m₁)
    (pR : Q ⟶ V₁) (Lφr : R₁ ⟶ V₁) (hR : DR ≫ pR = Lφr)
    (p1 : P ⟶ W₁) (Lp2 : S₁ ⟶ W₁) (h1 : d1 ≫ p1 = Lp2)
    (LLφ : T₁ ⟶ W₁) (h2 : d2 ≫ Lp2 = LLφ)
    (ch : W₁ ⟶ V₁) (hn : ci ≫ LLφ ≫ ch = Lφr) :
    m₁ ≫ pR = p1 ≫ ch := by
  rw [← cancel_epi d1, ← cancel_epi d2, ← cancel_epi ci]
  rw [hp, Category.assoc, Category.assoc, Category.assoc] at hR
  rw [hR, ← hn, ← h2, ← h1]
  simp only [Category.assoc]

open _root_.AlgebraicGeometry DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedBaseChange
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

universe u

attribute [local instance] HasDerivedCategory.standard

section Datum

variable {Z' Z X' X : RingedSpace.{u, u}} (gZ : Z' ⟶ Z) (j' : Z' ⟶ X') (j : Z ⟶ X)
  (g' : X' ⟶ X) (w : gZ ≫ j = j' ≫ g')

/-- **The datum pulled back along a commutative square.** -/
def pullDatum (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')))
    (φ : (derivedPullback g').obj K ⟶ K') :
    (derivedPullback gZ).obj ((derivedPullback j).obj K) ⟶ (derivedPullback j').obj K' :=
  (derivedPullbackCompIsoCanonical gZ j).hom.app K ≫
    (derivedPullbackCompIsoLeft gZ j' j g' w).inv.app K ≫ (derivedPullback j').map φ

/-- `pullDatum`, unfolded. -/
theorem pullDatum_eq (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')))
    (φ : (derivedPullback g').obj K ⟶ K') :
    pullDatum gZ j' j g' w K K' φ = (derivedPullbackCompIsoCanonical gZ j).hom.app K ≫
      ((derivedPullbackCompIsoLeft gZ j' j g' w).inv.app K ≫ (derivedPullback j').map φ) :=
  rfl

/-- The comparison of the two iterated derived pullbacks around the square, followed by the
pulled-back datum, is the derived pullback of the datum. -/
theorem derivedPullbackSquare_app_comp_pullDatum
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')))
    (φ : (derivedPullback g').obj K ⟶ K') :
    (derivedPullbackSquare gZ j' j g' w).app K ≫ pullDatum gZ j' j g' w K K' φ =
      (derivedPullback j').map φ := by
  change ((derivedPullbackCompIsoLeft gZ j' j g' w).hom.app K ≫
    (derivedPullbackCompIsoCanonical gZ j).inv.app K) ≫
      ((derivedPullbackCompIsoCanonical gZ j).hom.app K ≫
        (derivedPullbackCompIsoLeft gZ j' j g' w).inv.app K ≫ (derivedPullback j').map φ) = _
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]

/-- The comparison of the two iterated derived pullbacks around a commutative square is an
isomorphism at every object. -/
instance isIso_derivedPullbackSquare_app
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    IsIso ((derivedPullbackSquare gZ j' j g' w).app K) := by
  change IsIso ((derivedPullbackCompIsoLeft gZ j' j g' w).hom.app K ≫
    (derivedPullbackCompIsoCanonical gZ j).inv.app K)
  infer_instance

end Datum

section Paste

variable {W' W Z' Z X' X : RingedSpace.{u, u}} (gW : W' ⟶ W) (e' : W' ⟶ Z') (e : W ⟶ Z)
  (gZ : Z' ⟶ Z) (j' : Z' ⟶ X') (j : Z ⟶ X) (g' : X' ⟶ X)
  (w₁ : gW ≫ e = e' ≫ gZ) (w₂ : gZ ≫ j = j' ≫ g')

/-- **Pulling back along two stacked squares is pulling back along the rectangle.** -/
theorem pullDatum_comp (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')))
    (φ : (derivedPullback g').obj K ⟶ K') :
    (derivedPullback gW).map ((derivedPullbackCompIsoCanonical e j).hom.app K) ≫
        pullDatum gW (e' ≫ j') (e ≫ j) g' (comp_square gW e' e gZ j' j g' w₁ w₂) K K' φ =
      pullDatum gW e' e gZ w₁ ((derivedPullback j).obj K) ((derivedPullback j').obj K')
          (pullDatum gZ j' j g' w₂ K K' φ) ≫
        (derivedPullbackCompIsoCanonical e' j').hom.app K' := by
  have hp := congrArg (fun t => NatTrans.app t K)
    (derivedPullbackSquare_paste gW e' e gZ j' j g' w₁ w₂ (comp_square gW e' e gZ j' j g' w₁ w₂))
  simp only [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.assoc] at hp
  have hn := (derivedPullbackCompIsoCanonical e' j').hom.naturality φ
  simp only [Functor.comp_map] at hn
  exact paste_datum
    (P := (derivedPullback gW).obj ((derivedPullback e).obj ((derivedPullback j).obj K)))
    ((derivedPullback gW).map ((derivedPullbackCompIsoCanonical e j).hom.app K))
    ((derivedPullbackSquare gW (e' ≫ j') (e ≫ j) g'
      (comp_square gW e' e gZ j' j g' w₁ w₂)).app K)
    ((derivedPullbackSquare gW e' e gZ w₁).app ((derivedPullback j).obj K))
    ((derivedPullback e').map ((derivedPullbackSquare gZ j' j g' w₂).app K))
    ((derivedPullbackCompIsoCanonical e' j').inv.app ((derivedPullback g').obj K)) hp
    (pullDatum gW (e' ≫ j') (e ≫ j) g' (comp_square gW e' e gZ j' j g' w₁ w₂) K K' φ)
    ((derivedPullback (e' ≫ j')).map φ)
    (derivedPullbackSquare_app_comp_pullDatum gW (e' ≫ j') (e ≫ j) g' _ K K' φ)
    (pullDatum gW e' e gZ w₁ ((derivedPullback j).obj K) ((derivedPullback j').obj K')
      (pullDatum gZ j' j g' w₂ K K' φ))
    ((derivedPullback e').map (pullDatum gZ j' j g' w₂ K K' φ))
    (derivedPullbackSquare_app_comp_pullDatum gW e' e gZ w₁ _ _ _)
    ((derivedPullback e').map ((derivedPullback j').map φ))
    (by rw [← Functor.map_comp, derivedPullbackSquare_app_comp_pullDatum gZ j' j g' w₂ K K' φ])
    ((derivedPullbackCompIsoCanonical e' j').hom.app K')
    (by rw [hn]; exact Iso.inv_hom_id_app_assoc _ _ _)

end Paste

/-- Invertibility of a composite is unchanged by composing with isomorphisms on both sides of a
commuting square. -/
theorem isIso_iff_of_comm {C : Type*} [Category* C] {P₀ P₁ Q₀ Q₂ : C}
    (x : P₀ ⟶ Q₀) (u : P₀ ⟶ P₁) (y : P₁ ⟶ Q₂) (v : Q₀ ⟶ Q₂) [IsIso u] [IsIso v]
    (h : x ≫ v = u ≫ y) : IsIso x ↔ IsIso y := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [show y = inv u ≫ x ≫ v by rw [h, IsIso.inv_hom_id_assoc]]
    infer_instance
  · rw [show x = u ≫ y ≫ inv v by rw [← reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]]
    infer_instance

/-- A naturality square glued to a commuting square. -/
theorem chase_of_naturality {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ Y₀ Y₁ : C}
    (b : X₀ ⟶ X₁) (Rφ : X₁ ⟶ X₂) (Ru' : X₂ ⟶ X₃) (Lu : X₀ ⟶ Y₀) (b₂ : Y₀ ⟶ Y₁)
    (Rg : Y₁ ⟶ X₃) (RLu : X₁ ⟶ Y₁) (hn : Lu ≫ b₂ = b ≫ RLu) (hu : RLu ≫ Rg = Rφ ≫ Ru') :
    (b ≫ Rφ) ≫ Ru' = Lu ≫ b₂ ≫ Rg := by
  rw [Category.assoc, ← hu, ← Category.assoc, ← hn, Category.assoc]

end DCAG.Cohomology.BaseChangeCover
