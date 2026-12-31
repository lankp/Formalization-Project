/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/BaseChangePasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity

/-!
# Pasting of derived base change maps

Two commutative squares of ringed spaces with a common edge form a rectangle. The derived base
change map of the rectangle is the composite of the ones of the two squares, both for vertical and
for horizontal pasting.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_comp`: the vertical pasting.
* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_comp_horizontal`: the horizontal pasting.

## References

* [Stacks Project, Tag 0ATL](https://stacks.math.columbia.edu/tag/0ATL)
* [Stacks Project, Tag 0ATM](https://stacks.math.columbia.edu/tag/0ATM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.TwoSquare
open RingedSpaceModuleAdjunction
open DCAG.DerivedPullback.Composition
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedPushforwardAssociativity
  (derivedPullbackCompIsoCanonical_assoc derivedPullbackCompIsoCanonical_assoc_app
    conjugateEquiv_derivedPullbackCompIsoCanonical_inv)

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-! ### Abstract bookkeeping -/

/-- Pasting of 2-squares, reduced to one identity of morphisms at each object.

An identity between an outer 2-square and the vertical composite of two inner ones, whiskered
with comparisons of the two composite legs, is componentwise exactly the factorization of the
outer square's component into the four factors on the right. -/
private theorem twoSquare_paste_of_app {A B C D E F : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category E] [Category F]
    {Tl : A ⥤ B} {Ll : A ⥤ C} {Rl : B ⥤ D} {Tu : C ⥤ D} {Lu : C ⥤ E} {Ru : D ⥤ F}
    {Bu : E ⥤ F} {Lo : A ⥤ E} {Ro : B ⥤ F} {Cl Pl : A ⥤ D} {Cu Pu : C ⥤ F} {Co Po : A ⥤ F}
    (ego₁ : Tl ⋙ Ro ⟶ Po) (ego₂ : Po ⟶ Co) (efo : Co ⟶ Lo ⋙ Bu) (eg₂₁ : Tl ⋙ Rl ⟶ Pl)
    (eg₂₂ : Pl ⟶ Cl) (ef₂ : Cl ⟶ Ll ⋙ Tu) (eg₁₁ : Tu ⋙ Ru ⟶ Pu) (eg₁₂ : Pu ⟶ Cu)
    (ef₁ : Cu ⟶ Lu ⋙ Bu) (cL : Ll ⋙ Lu ⟶ Lo) (cR : Ro ⟶ Rl ⋙ Ru)
    (d₀ : ∀ M, Po.obj M ⟶ Co.obj M) (hd₀ : ∀ M, ego₂.app M = d₀ M)
    (d₂ : ∀ M, Pl.obj M ⟶ Cl.obj M) (hd₂ : ∀ M, eg₂₂.app M = d₂ M)
    (d₁ : ∀ N, Pu.obj N ⟶ Cu.obj N) (hd₁ : ∀ N, eg₁₂.app N = d₁ N)
    (h : ∀ M, ego₁.app M ≫ d₀ M ≫ efo.app M = cR.app (Tl.obj M) ≫
      Ru.map (eg₂₁.app M) ≫ Ru.map (d₂ M) ≫ Ru.map (ef₂.app M) ≫
      eg₁₁.app (Ll.obj M) ≫ d₁ (Ll.obj M) ≫ ef₁.app (Ll.obj M) ≫ Bu.map (cL.app M)) :
    TwoSquare.mk Tl Lo Ro Bu ((ego₁ ≫ ego₂) ≫ efo) =
      ((TwoSquare.mk Tl Ll Rl Tu ((eg₂₁ ≫ eg₂₂) ≫ ef₂) ≫ᵥ
        TwoSquare.mk Tu Lu Ru Bu ((eg₁₁ ≫ eg₁₂) ≫ ef₁)).whiskerLeft cL).whiskerRight cR := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  have hM := h M
  rw [← hd₀ M, ← hd₂ M, ← hd₁ (Ll.obj M)] at hM
  simpa [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
    Category.assoc] using hM

/-- If `A ≫ B = C ≫ D` and `A`, `D` are isomorphisms, then `A⁻¹ ≫ C = B ≫ D⁻¹`. -/
private theorem inv_comp_eq_comp_inv {E : Type*} [Category E] {V₁ V₂ V₃ V₄ : E} {A : V₁ ⟶ V₂}
    {A' : V₂ ⟶ V₁} {B : V₂ ⟶ V₃} {C : V₁ ⟶ V₄} {D : V₄ ⟶ V₃} {D' : V₃ ⟶ V₄}
    (hA : A' ≫ A = 𝟙 V₂) (hD : D ≫ D' = 𝟙 V₄) (h : A ≫ B = C ≫ D) :
    A' ≫ C = B ≫ D' := by
  calc A' ≫ C = A' ≫ (C ≫ D) ≫ D' := by
        rw [Category.assoc, hD, Category.comp_id]
    _ = A' ≫ (A ≫ B) ≫ D' := by rw [h]
    _ = (A' ≫ A) ≫ B ≫ D' := by simp only [Category.assoc]
    _ = B ≫ D' := by rw [hA, Category.id_comp]

/-- The first of five steps of the computation for vertical pasting, for morphisms of a category. -/
private theorem paste_chase_upper {E : Type*} [Category E] {O₃ O₄ O₅ O₆ N₃ Cm : E}
    {v : O₃ ⟶ O₄} {w : O₄ ⟶ O₅} {τ₁ : O₅ ⟶ O₆} {x : O₆ ⟶ N₃} {x' : O₅ ⟶ Cm}
    {σ₁ : Cm ⟶ N₃} {z₂ : O₃ ⟶ Cm}
    (G₂ : τ₁ ≫ x = x' ≫ σ₁) (G₃ : v ≫ w ≫ x' = z₂) :
    v ≫ w ≫ τ₁ ≫ x = z₂ ≫ σ₁ := by
  rw [G₂, ← G₃]
  simp only [Category.assoc]

/-- The second step: a morphism moves past the identification for the lower square. -/
private theorem paste_chase_push {E : Type*} [Category E] {O₂ O₃ N₂ N₃ Cm : E} {τ₂ : O₂ ⟶ O₃}
    {q : O₃ ⟶ N₃} {z₁ : O₂ ⟶ N₂} {z₂ : O₃ ⟶ Cm} {σ₂ : N₂ ⟶ Cm} {σ₁ : Cm ⟶ N₃}
    (G₄ : τ₂ ≫ z₂ = z₁ ≫ σ₂) (hq : q = z₂ ≫ σ₁) :
    τ₂ ≫ q = z₁ ≫ σ₂ ≫ σ₁ := by
  rw [hq, ← Category.assoc τ₂ z₂ σ₁, G₄, Category.assoc]

/-- The third step: the two identifications compose to the one for the rectangle. -/
private theorem paste_chase_trans {E : Type*} [Category E] {O₂ N₂ N₃ Cm : E} {s : O₂ ⟶ N₃}
    {z₁ : O₂ ⟶ N₂} {σ₂ : N₂ ⟶ Cm} {σ₁ : Cm ⟶ N₃} {τ : N₂ ⟶ N₃}
    (G₅ : σ₂ ≫ σ₁ = τ) (h : s = z₁ ≫ σ₂ ≫ σ₁) :
    s = z₁ ≫ τ := by
  rw [h, ← G₅]

/-- The fourth step: the composition isomorphism for the lower square. -/
private theorem paste_chase_head {E : Type*} [Category E] {O₀ O₁ O₂ N₂ N₃ : E} {p : O₁ ⟶ O₀}
    {u : O₁ ⟶ O₂} {y : O₀ ⟶ N₂} {z₁ : O₂ ⟶ N₂} {τ : N₂ ⟶ N₃} {s : O₂ ⟶ N₃}
    (G₁ : p ≫ y = u ≫ z₁) (h : s = z₁ ≫ τ) :
    u ≫ s = p ≫ y ≫ τ := by
  rw [h, ← Category.assoc u z₁ τ, ← G₁, Category.assoc]

/-- The last step: the composition isomorphism for the left edge of the rectangle. -/
private theorem paste_chase_outer {E : Type*} [Category E]
    {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ N₂ N₃ : E} {cRinv : O₀ ⟶ O₁} {p : O₁ ⟶ O₀} {u : O₁ ⟶ O₂}
    {τ₂ : O₂ ⟶ O₃} {v : O₃ ⟶ O₄} {w : O₄ ⟶ O₅} {τ₁ : O₅ ⟶ O₆} {x : O₆ ⟶ N₃}
    {ef₁inv : O₆ ⟶ O₇} {n : O₇ ⟶ O₈} {y : O₀ ⟶ N₂} {τ : N₂ ⟶ N₃} {efoinv : N₃ ⟶ O₈}
    (G₀ : cRinv ≫ p = 𝟙 O₀) (G₆ : ef₁inv ≫ n = x ≫ efoinv)
    (mid : u ≫ τ₂ ≫ v ≫ w ≫ τ₁ ≫ x = p ≫ y ≫ τ) :
    y ≫ τ ≫ efoinv = cRinv ≫ u ≫ τ₂ ≫ v ≫ w ≫ τ₁ ≫ ef₁inv ≫ n := by
  simp only [G₆, reassoc_of% mid, reassoc_of% G₀]

/-! ### The cocycle and the transports, at a complex -/

variable {X' X Y' Y Z' Z W : RingedSpace.{u, u}}

/-- Cancelling a functor's image of an inverse against its image of the morphism, on
variables. -/
private theorem map_inv_comp_cancel {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {V₁ V₂ : C} {A : V₁ ⟶ V₂} {A' : V₂ ⟶ V₁} (hA : A' ≫ A = 𝟙 V₂) {T : E}
    (B : F.obj V₂ ⟶ T) : F.map A' ≫ F.map A ≫ B = B := by
  rw [← Category.assoc, ← F.map_comp, hA, F.map_id, Category.id_comp]

/-- The coherence of the isomorphisms `derivedPullbackCompIsoCanonical` for three composable
morphisms, with the first factor inverted. -/
private theorem compIsoCanonical_inv_map_comp_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing W))) :
    (derivedPullback f).map ((derivedPullbackCompIsoCanonical g h).inv.app M) ≫
        (derivedPullbackCompIsoCanonical f g).hom.app ((derivedPullback h).obj M) ≫
        (derivedPullbackCompIsoCanonical (f ≫ g) h).hom.app M =
      (derivedPullbackCompIsoCanonical f (g ≫ h)).hom.app M := by
  rw [derivedPullbackCompIsoCanonical_assoc_app f g h M]
  exact map_inv_comp_cancel (derivedPullback f)
    (Iso.inv_hom_id_app (derivedPullbackCompIsoCanonical g h) M) _

/-- The isomorphism of the derived pullbacks along equal morphisms is, at each object, the one given
by the equality of objects. -/
private theorem eqToIso_derivedPullback_hom_app {A C : RingedSpace.{u, u}} {a b : A ⟶ C}
    (e : a = b) (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing C))) :
    (eqToIso (congrArg (fun q : A ⟶ C ↦ derivedPullback q) e)).hom.app M =
      eqToHom (congrArg (fun q : A ⟶ C ↦ (derivedPullback q).obj M) e) := by
  subst e
  simp

/-- Changing the second argument of the isomorphism `derivedPullbackCompIsoCanonical` along an
equality of morphisms. -/
private theorem compIsoCanonical_hom_app_congr_right {A B C : RingedSpace.{u, u}} (a : A ⟶ B)
    {b b' : B ⟶ C} (e : b = b')
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing C))) :
    (derivedPullback a).map
          (eqToHom (congrArg (fun q : B ⟶ C ↦ (derivedPullback q).obj M) e)) ≫
        (derivedPullbackCompIsoCanonical a b').hom.app M =
      (derivedPullbackCompIsoCanonical a b).hom.app M ≫
        eqToHom (congrArg (fun q : A ⟶ C ↦ (derivedPullback q).obj M)
          (congrArg (fun q : B ⟶ C ↦ a ≫ q) e)) := by
  subst e
  simp

/-- Changing the first argument of the isomorphism `derivedPullbackCompIsoCanonical` along an
equality of morphisms. -/
private theorem compIsoCanonical_hom_app_congr_left {A B C : RingedSpace.{u, u}}
    {a a' : A ⟶ B} (e : a = a') (c : B ⟶ C)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing C))) :
    eqToHom (congrArg (fun q : A ⟶ B ↦ (derivedPullback q).obj ((derivedPullback c).obj M)) e) ≫
        (derivedPullbackCompIsoCanonical a' c).hom.app M =
      (derivedPullbackCompIsoCanonical a c).hom.app M ≫
        eqToHom (congrArg (fun q : A ⟶ C ↦ (derivedPullback q).obj M)
          (congrArg (fun q : A ⟶ B ↦ q ≫ c) e)) := by
  subst e
  simp

/-- Two transports of derived pullback along equalities of morphisms compose to the transport
along the composed equality. -/
private theorem eqToHom_derivedPullback_obj_trans {A C : RingedSpace.{u, u}}
    {a b c : A ⟶ C} (e₁ : a = b) (e₂ : b = c) (e : a = c)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing C))) :
    eqToHom (congrArg (fun q : A ⟶ C ↦ (derivedPullback q).obj M) e₁) ≫
        eqToHom (congrArg (fun q : A ⟶ C ↦ (derivedPullback q).obj M) e₂) =
      eqToHom (congrArg (fun q : A ⟶ C ↦ (derivedPullback q).obj M) e) := by
  subst e₁
  subst e₂
  simp

/-- The isomorphism of two iterated derived pullbacks, as a square of functors. -/
private theorem mate_pullbackSquare_eq_mk {X' X S' S : RingedSpace.{u, u}}
    {Lf : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    {Lg : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
    {Lf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing S')) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
    {Lg' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
    {Lc : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) :
    DCAG.CategoryTheory.BaseChange.pullbackComparison eg ef =
      TwoSquare.mk Lg Lf Lf' Lg' (eg.hom ≫ ef.inv) :=
  rfl

/-- The comparison down the left and along the bottom, as a composite of isomorphisms.  One
unfolding step, with the two factors left unreduced. -/
private theorem derivedPullbackCompIsoLeft_eq {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g) :
    derivedPullbackCompIsoLeft g' f' f g sq =
      derivedPullbackCompIsoCanonical f' g ≪≫
        eqToIso (congrArg (fun q : X' ⟶ S ↦ derivedPullback q) sq.symm) :=
  rfl

/-- The comparison down the left and along the bottom is the isomorphism
`derivedPullbackCompIsoCanonical` followed by the transport along the commutativity of the square.
-/
private theorem derivedPullbackCompIsoLeft_hom {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g) :
    (derivedPullbackCompIsoLeft g' f' f g sq).hom =
      (derivedPullbackCompIsoCanonical f' g).hom ≫
        (eqToIso (congrArg (fun q : X' ⟶ S ↦ derivedPullback q) sq.symm)).hom := by
  rw [derivedPullbackCompIsoLeft_eq, Iso.trans_hom]

/-- The comparison of iterated derived pullbacks around a commutative square, as a 2-square on
three explicit factors: the isomorphism `derivedPullbackCompIsoCanonical` down the left and along
the bottom, the transport along the commutativity of the square, and the inverse of the composition
isomorphism along the top and down the right. -/
private theorem derivedPullbackSquare_eq_mk {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g) :
    derivedPullbackSquare g' f' f g sq =
      TwoSquare.mk _ _ _ _ (((derivedPullbackCompIsoCanonical f' g).hom ≫
          (eqToIso (congrArg (fun q : X' ⟶ S ↦ derivedPullback q) sq.symm)).hom) ≫
        (derivedPullbackCompIsoCanonical g' f).inv) := by
  rw [← derivedPullbackCompIsoLeft_hom]
  exact mate_pullbackSquare_eq_mk _ _

/-! ### Pasting on the derived pullback side -/

variable (k : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (l : Y' ⟶ Y) (g' : Y' ⟶ Z') (g : Y ⟶ Z)
  (m : Z' ⟶ Z)

/-- The outer rectangle of two vertically composable commutative squares commutes. -/
theorem comp_square (sq₁ : k ≫ f = f' ≫ l) (sq₂ : l ≫ g = g' ≫ m) :
    k ≫ f ≫ g = (f' ≫ g') ≫ m := by
  simp only [Category.assoc, reassoc_of% sq₁, sq₂]

/-- The part of `derivedPullbackSquare_paste_app` that concerns the upper square. -/
private theorem derivedPullbackSquare_paste_upper (sq₁ : k ≫ f = f' ≫ l)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z))) :
    (derivedPullback f').map ((derivedPullbackCompIsoCanonical l g).inv.app M) ≫
        (derivedPullbackCompIsoCanonical f' l).hom.app ((derivedPullback g).obj M) ≫
        eqToHom (congrArg (fun r : X' ⟶ Y ↦
          (derivedPullback r).obj ((derivedPullback g).obj M)) sq₁.symm) ≫
        (derivedPullbackCompIsoCanonical (k ≫ f) g).hom.app M =
      (derivedPullbackCompIsoCanonical f' (l ≫ g)).hom.app M ≫
        eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M)
          (congrArg (fun r : X' ⟶ Y ↦ r ≫ g) sq₁.symm)) :=
  paste_chase_upper (compIsoCanonical_hom_app_congr_left sq₁.symm g M)
    (compIsoCanonical_inv_map_comp_assoc f' l g M)

/-- The upper half, pushed past the lower square's transport. -/
private theorem derivedPullbackSquare_paste_push (sq₁ : k ≫ f = f' ≫ l)
    (sq₂ : l ≫ g = g' ≫ m) (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    {q : (derivedPullback f').obj ((derivedPullback (l ≫ g)).obj M) ⟶
      (derivedPullback ((k ≫ f) ≫ g)).obj M}
    (hq : q = (derivedPullbackCompIsoCanonical f' (l ≫ g)).hom.app M ≫
      eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M)
        (congrArg (fun r : X' ⟶ Y ↦ r ≫ g) sq₁.symm))) :
    (derivedPullback f').map
          (eqToHom (congrArg (fun r : Y' ⟶ Z ↦ (derivedPullback r).obj M) sq₂.symm)) ≫ q =
      (derivedPullbackCompIsoCanonical f' (g' ≫ m)).hom.app M ≫
        eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M)
          (congrArg (fun r : Y' ⟶ Z ↦ f' ≫ r) sq₂.symm)) ≫
        eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M)
          (congrArg (fun r : X' ⟶ Y ↦ r ≫ g) sq₁.symm)) :=
  paste_chase_push (compIsoCanonical_hom_app_congr_right f' sq₂.symm M) hq

/-- The two transports contracted into the transport along the commutativity of the
rectangle. -/
private theorem derivedPullbackSquare_paste_trans (sq₁ : k ≫ f = f' ≫ l)
    (sq₂ : l ≫ g = g' ≫ m) (sq : k ≫ f ≫ g = (f' ≫ g') ≫ m)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    {s : (derivedPullback f').obj ((derivedPullback (g' ≫ m)).obj M) ⟶
      (derivedPullback ((k ≫ f) ≫ g)).obj M}
    (h : s = (derivedPullbackCompIsoCanonical f' (g' ≫ m)).hom.app M ≫
      eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M)
        (congrArg (fun r : Y' ⟶ Z ↦ f' ≫ r) sq₂.symm)) ≫
      eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M)
        (congrArg (fun r : X' ⟶ Y ↦ r ≫ g) sq₁.symm))) :
    s = (derivedPullbackCompIsoCanonical f' (g' ≫ m)).hom.app M ≫
      eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M) sq.symm) :=
  paste_chase_trans
    (eqToHom_derivedPullback_obj_trans (congrArg (fun r : Y' ⟶ Z ↦ f' ≫ r) sq₂.symm)
      (congrArg (fun r : X' ⟶ Y ↦ r ≫ g) sq₁.symm) sq.symm M) h

/-- The lower square's cocycle identity prepended. -/
private theorem derivedPullbackSquare_paste_mid (sq : k ≫ f ≫ g = (f' ≫ g') ≫ m)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    {s : (derivedPullback f').obj ((derivedPullback (g' ≫ m)).obj M) ⟶
      (derivedPullback ((k ≫ f) ≫ g)).obj M}
    (h : s = (derivedPullbackCompIsoCanonical f' (g' ≫ m)).hom.app M ≫
      eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M) sq.symm)) :
    (derivedPullback f').map ((derivedPullbackCompIsoCanonical g' m).hom.app M) ≫ s =
      (derivedPullbackCompIsoCanonical f' g').hom.app ((derivedPullback m).obj M) ≫
        (derivedPullbackCompIsoCanonical (f' ≫ g') m).hom.app M ≫
        eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M) sq.symm) :=
  paste_chase_head (derivedPullbackCompIsoCanonical_assoc_app f' g' m M) h

/-- At each object, the isomorphism of iterated derived pullbacks for a vertical rectangle is the
composite of the ones for the two squares. -/
private theorem derivedPullbackSquare_paste_app (sq₁ : k ≫ f = f' ≫ l) (sq₂ : l ≫ g = g' ≫ m)
    (sq : k ≫ f ≫ g = (f' ≫ g') ≫ m)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z))) :
    (derivedPullbackCompIsoCanonical (f' ≫ g') m).hom.app M ≫
        eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M) sq.symm) ≫
        (derivedPullbackCompIsoCanonical k (f ≫ g)).inv.app M =
      (derivedPullbackCompIsoCanonical f' g').inv.app ((derivedPullback m).obj M) ≫
        (derivedPullback f').map ((derivedPullbackCompIsoCanonical g' m).hom.app M) ≫
        (derivedPullback f').map
          (eqToHom (congrArg (fun r : Y' ⟶ Z ↦ (derivedPullback r).obj M) sq₂.symm)) ≫
        (derivedPullback f').map ((derivedPullbackCompIsoCanonical l g).inv.app M) ≫
        (derivedPullbackCompIsoCanonical f' l).hom.app ((derivedPullback g).obj M) ≫
        eqToHom (congrArg (fun r : X' ⟶ Y ↦
          (derivedPullback r).obj ((derivedPullback g).obj M)) sq₁.symm) ≫
        (derivedPullbackCompIsoCanonical k f).inv.app ((derivedPullback g).obj M) ≫
        (derivedPullback k).map ((derivedPullbackCompIsoCanonical f g).hom.app M) :=
  paste_chase_outer (Iso.inv_hom_id_app (derivedPullbackCompIsoCanonical f' g') _)
    (inv_comp_eq_comp_inv (Iso.inv_hom_id_app (derivedPullbackCompIsoCanonical k f) _)
      (Iso.hom_inv_id_app (derivedPullbackCompIsoCanonical k (f ≫ g)) M)
      (derivedPullbackCompIsoCanonical_assoc_app k f g M))
    (derivedPullbackSquare_paste_mid k f' f g' g m sq M
      (derivedPullbackSquare_paste_trans k f' f l g' g m sq₁ sq₂ sq M
        (derivedPullbackSquare_paste_push k f' f l g' g m sq₁ sq₂ M
          (derivedPullbackSquare_paste_upper k f' f l g sq₁ M))))

/-- For two vertically composable commutative squares of ringed spaces, the isomorphism of iterated
derived pullbacks for the rectangle is the vertical composite of the ones for the squares. -/
theorem derivedPullbackSquare_paste (sq₁ : k ≫ f = f' ≫ l) (sq₂ : l ≫ g = g' ≫ m)
    (sq : k ≫ f ≫ g = (f' ≫ g') ≫ m) :
    derivedPullbackSquare k (f' ≫ g') (f ≫ g) m sq =
      ((derivedPullbackSquare l g' g m sq₂ ≫ᵥ
          derivedPullbackSquare k f' f l sq₁).whiskerLeft
            (derivedPullbackCompIsoCanonical f g).hom).whiskerRight
        (derivedPullbackCompIsoCanonical f' g').inv := by
  rw [derivedPullbackSquare_eq_mk k (f' ≫ g') (f ≫ g) m, derivedPullbackSquare_eq_mk l g' g m,
    derivedPullbackSquare_eq_mk k f' f l]
  exact twoSquare_paste_of_app (derivedPullbackCompIsoCanonical (f' ≫ g') m).hom
    (eqToIso (congrArg (fun q : X' ⟶ Z ↦ derivedPullback q) sq.symm)).hom
    (derivedPullbackCompIsoCanonical k (f ≫ g)).inv
    (derivedPullbackCompIsoCanonical g' m).hom
    (eqToIso (congrArg (fun q : Y' ⟶ Z ↦ derivedPullback q) sq₂.symm)).hom
    (derivedPullbackCompIsoCanonical l g).inv (derivedPullbackCompIsoCanonical f' l).hom
    (eqToIso (congrArg (fun q : X' ⟶ Y ↦ derivedPullback q) sq₁.symm)).hom
    (derivedPullbackCompIsoCanonical k f).inv (derivedPullbackCompIsoCanonical f g).hom
    (derivedPullbackCompIsoCanonical f' g').inv
    (fun M ↦ eqToHom (congrArg (fun r : X' ⟶ Z ↦ (derivedPullback r).obj M) sq.symm))
    (fun M ↦ eqToIso_derivedPullback_hom_app sq.symm M)
    (fun M ↦ eqToHom (congrArg (fun r : Y' ⟶ Z ↦ (derivedPullback r).obj M) sq₂.symm))
    (fun M ↦ eqToIso_derivedPullback_hom_app sq₂.symm M)
    (fun N ↦ eqToHom (congrArg (fun r : X' ⟶ Y ↦ (derivedPullback r).obj N) sq₁.symm))
    (fun N ↦ eqToIso_derivedPullback_hom_app sq₁.symm N)
    (derivedPullbackSquare_paste_app k f' f l g' g m sq₁ sq₂ sq)

/-! ### Pasting of the derived base change morphism -/

/-- The derived base change map is the component of the derived base change 2-square. -/
private theorem derivedBaseChangeMap_eq_app {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    derivedBaseChangeMap g' f' f g sq K =
      (derivedBaseChangeSquare g' f' f g sq).app K :=
  rfl

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` corresponds under the adjunctions to the inverse of
`Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`. -/
theorem conjugateEquiv_derivedPullbackCompIsoCanonical_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (derivedAdjunction (f ≫ g))
        ((derivedAdjunction g).comp (derivedAdjunction f))
        (derivedPullbackCompIsoCanonical f g).hom =
      (derivedPushforwardCompIso f g).inv := by
  have h := conjugateEquiv_comm (derivedAdjunction (f ≫ g))
    ((derivedAdjunction g).comp (derivedAdjunction f))
    (α := (derivedPullbackCompIsoCanonical f g).hom)
    (β := (derivedPullbackCompIsoCanonical f g).inv) (Iso.inv_hom_id _)
  rw [conjugateEquiv_derivedPullbackCompIsoCanonical_inv] at h
  exact (Iso.comp_hom_eq_id _).1 h

/-- If a square of functors is the vertical composite of two squares, up to transformations of the
two composite edges, then its mate is the horizontal composite of the mates, up to the conjugate
transformations. -/
private theorem mate_twoSquare_paste {A B C D E F : Type*} [Category A] [Category B] [Category C]
    [Category D] [Category E] [Category F]
    {Tl : A ⥤ B} {Ll : A ⥤ C} {Rl : B ⥤ D} {Tu : C ⥤ D} {Lu : C ⥤ E} {Ru : D ⥤ F}
    {Bu : E ⥤ F} {Lo : A ⥤ E} {Ro : B ⥤ F} {RLl : C ⥤ A} {RRl : D ⥤ B} {RLu : E ⥤ C}
    {RRu : F ⥤ D} {RLo : E ⥤ A} {RRo : F ⥤ B} (adjLl : Ll ⊣ RLl) (adjRl : Rl ⊣ RRl)
    (adjLu : Lu ⊣ RLu) (adjRu : Ru ⊣ RRu) (adjLo : Lo ⊣ RLo) (adjRo : Ro ⊣ RRo)
    (Sl : TwoSquare Tl Ll Rl Tu) (Su : TwoSquare Tu Lu Ru Bu) (So : TwoSquare Tl Lo Ro Bu)
    (cL : Ll ⋙ Lu ⟶ Lo) (cR : Ro ⟶ Rl ⋙ Ru) (dL : RLo ⟶ RLu ⋙ RLl) (dR : RRu ⋙ RRl ⟶ RRo)
    (hSo : So = ((Sl ≫ᵥ Su).whiskerLeft cL).whiskerRight cR)
    (hdL : conjugateEquiv adjLo (adjLl.comp adjLu) cL = dL)
    (hdR : conjugateEquiv (adjRl.comp adjRu) adjRo cR = dR) :
    mateEquiv adjLo adjRo So =
      ((mateEquiv adjLu adjRu Su ≫ₕ
        mateEquiv adjLl adjRl Sl).whiskerTop dL).whiskerBottom dR := by
  subst hSo
  subst hdL
  subst hdR
  rw [mateEquiv_conjugateEquiv_vcomp adjLo (adjRl.comp adjRu) adjRo,
    conjugateEquiv_mateEquiv_vcomp adjLo (adjLl.comp adjLu) (adjRl.comp adjRu), mateEquiv_hcomp]

/-- For two vertically composable commutative squares of ringed spaces, the derived base change
transformation of the rectangle is the composite of the ones of the squares, under the isomorphisms
`Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`. -/
theorem derivedBaseChangeSquare_paste (sq₁ : k ≫ f = f' ≫ l) (sq₂ : l ≫ g = g' ≫ m)
    (sq : k ≫ f ≫ g = (f' ≫ g') ≫ m) :
    derivedBaseChangeSquare k (f' ≫ g') (f ≫ g) m sq =
      ((derivedBaseChangeSquare k f' f l sq₁ ≫ₕ
          derivedBaseChangeSquare l g' g m sq₂).whiskerTop
            (derivedPushforwardCompIso f g).inv).whiskerBottom
        (derivedPushforwardCompIso f' g').hom := by
  rw [derivedBaseChangeSquare_eq_mateEquiv k (f' ≫ g') (f ≫ g) m,
    derivedBaseChangeSquare_eq_mateEquiv k f' f l,
    derivedBaseChangeSquare_eq_mateEquiv l g' g m]
  exact mate_twoSquare_paste (derivedAdjunction g) (derivedAdjunction g') (derivedAdjunction f)
    (derivedAdjunction f') (derivedAdjunction (f ≫ g)) (derivedAdjunction (f' ≫ g'))
    (derivedPullbackSquare l g' g m sq₂) (derivedPullbackSquare k f' f l sq₁)
    (derivedPullbackSquare k (f' ≫ g') (f ≫ g) m sq)
    (derivedPullbackCompIsoCanonical f g).hom (derivedPullbackCompIsoCanonical f' g').inv
    (derivedPushforwardCompIso f g).inv (derivedPushforwardCompIso f' g').hom
    (derivedPullbackSquare_paste k f' f l g' g m sq₁ sq₂ sq)
    (conjugateEquiv_derivedPullbackCompIsoCanonical_hom f g)
    (conjugateEquiv_derivedPullbackCompIsoCanonical_inv f' g')

/-- For two vertically composable commutative squares of ringed spaces, the derived base change map
of the rectangle is the composite of the ones of the lower and of the upper square. See
[Stacks, Tag 0ATL]. -/
@[stacks 0ATL]
theorem derivedBaseChangeMap_comp (sq₁ : k ≫ f = f' ≫ l) (sq₂ : l ≫ g = g' ≫ m)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (derivedPullback m).map ((derivedPushforwardCompIso f g).inv.app K) ≫
        derivedBaseChangeMap l g' g m sq₂ ((derivedPushforward f).obj K) ≫
        (derivedPushforward g').map (derivedBaseChangeMap k f' f l sq₁ K) ≫
        (derivedPushforwardCompIso f' g').hom.app ((derivedPullback k).obj K) =
      derivedBaseChangeMap k (f' ≫ g') (f ≫ g) m (comp_square k f' f l g' g m sq₁ sq₂) K := by
  have h := congr_app
    (derivedBaseChangeSquare_paste k f' f l g' g m sq₁ sq₂
      (comp_square k f' f l g' g m sq₁ sq₂)) K
  rw [derivedBaseChangeMap_eq_app, derivedBaseChangeMap_eq_app, derivedBaseChangeMap_eq_app]
  simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc] at h
  exact h.symm

end

/-! ### Horizontal pasting -/

noncomputable section

/-! #### Abstract bookkeeping -/

/-- A 2-square is the mate of a square whose adjoint transposes agree with its own.

The adjoint transpose under `adj₂` of a component is injective, and `mateEquiv_counit`
computes the transpose of a mate, so the displayed identity pins the mate down. -/
private theorem mateEquiv_eq_of_counit {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ d, L₂.map (β.app d) ≫ adj₂.counit.app (H.obj d) =
      α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d)) :
    mateEquiv adj₁ adj₂ α = β := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  apply (adj₂.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, mateEquiv_counit, h d]

/-- The mate of a square of functors, composed with transformations of its top and bottom edge, is
the mate composed with these transformations. -/
private theorem mateEquiv_whiskerTopBottom {A B C D : Type*} [Category A] [Category B]
    [Category C] [Category D] {G G' : A ⥤ C} {H H' : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A}
    {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (w : TwoSquare G' L₁ L₂ H')
    (cT : G ⟶ G') (cB : H' ⟶ H) :
    mateEquiv adj₁ adj₂ ((w.whiskerTop cT).whiskerBottom cB) =
      ((mateEquiv adj₁ adj₂ w).whiskerRight cT).whiskerLeft cB := by
  refine mateEquiv_eq_of_counit adj₁ adj₂ _ _ fun d ↦ ?_
  have hw := mateEquiv_counit adj₁ adj₂ w d
  have hc := adj₂.counit_naturality (cB.app d)
  have hb := cB.naturality (adj₁.counit.app d)
  simp only [Functor.id_obj, Functor.comp_obj] at hb
  simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.whiskerLeft,
    TwoSquare.whiskerRight, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  rw [hc, reassoc_of% hw, hb]

/-- A square of functors is the horizontal composite of two squares, up to transformations of the
top and bottom edge, if this holds at each object. -/
private theorem twoSquare_hpaste_of_app {A B C D E F : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category E] [Category F]
    {Tr : A ⥤ B} {Lr : A ⥤ C} {Rr : B ⥤ D} {Br : C ⥤ D} {Tl : B ⥤ E} {Rl : E ⥤ F} {Bl : D ⥤ F}
    {To : A ⥤ E} {Bo : C ⥤ F} {Cr Pr : A ⥤ D} {Cl Pl : B ⥤ F} {Co Po : A ⥤ F}
    (ego₁ : To ⋙ Rl ⟶ Po) (ego₂ : Po ⟶ Co) (efo : Co ⟶ Lr ⋙ Bo)
    (egr₁ : Tr ⋙ Rr ⟶ Pr) (egr₂ : Pr ⟶ Cr) (efr : Cr ⟶ Lr ⋙ Br)
    (egl₁ : Tl ⋙ Rl ⟶ Pl) (egl₂ : Pl ⟶ Cl) (efl : Cl ⟶ Rr ⋙ Bl)
    (cT : To ⟶ Tr ⋙ Tl) (cB : Br ⋙ Bl ⟶ Bo)
    (d₀ : ∀ M, Po.obj M ⟶ Co.obj M) (hd₀ : ∀ M, ego₂.app M = d₀ M)
    (dr : ∀ M, Pr.obj M ⟶ Cr.obj M) (hdr : ∀ M, egr₂.app M = dr M)
    (dl : ∀ N, Pl.obj N ⟶ Cl.obj N) (hdl : ∀ N, egl₂.app N = dl N)
    (h : ∀ M, ego₁.app M ≫ d₀ M ≫ efo.app M =
      Rl.map (cT.app M) ≫ egl₁.app (Tr.obj M) ≫ dl (Tr.obj M) ≫ efl.app (Tr.obj M) ≫
        Bl.map (egr₁.app M) ≫ Bl.map (dr M) ≫ Bl.map (efr.app M) ≫ cB.app (Lr.obj M)) :
    TwoSquare.mk To Lr Rl Bo ((ego₁ ≫ ego₂) ≫ efo) =
      ((TwoSquare.mk Tr Lr Rr Br ((egr₁ ≫ egr₂) ≫ efr) ≫ₕ
        TwoSquare.mk Tl Rr Rl Bl ((egl₁ ≫ egl₂) ≫ efl)).whiskerTop cT).whiskerBottom cB := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  have hM := h M
  rw [← hd₀ M, ← hdr M, ← hdl (Tr.obj M)] at hM
  simpa [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    Category.assoc] using hM

/-- The computation for horizontal pasting, for morphisms of a category. -/
private theorem hpaste_chase {E : Type*} [Category E]
    {O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ N₁ N₂ N₃ : E}
    {A₁ : O₁ ⟶ O₂} {A₂ : O₂ ⟶ O₃} {A₃ : O₃ ⟶ O₄} {A₄ : O₄ ⟶ O₅} {A₅ : O₅ ⟶ O₆}
    {A₆ : O₆ ⟶ O₇} {A₇ : O₇ ⟶ O₈} {A₈ : O₈ ⟶ O₉} {B₁ : O₁ ⟶ N₁} {B₂ : N₁ ⟶ N₃} {B₃ : N₃ ⟶ O₉}
    {Z : O₃ ⟶ N₁} {Z' : O₄ ⟶ N₂} {W : O₆ ⟶ N₂} {V : O₇ ⟶ N₃} {Y : O₉ ⟶ N₃}
    {T₂ : N₁ ⟶ N₂} {T₁ : N₂ ⟶ N₃} {A₄' : O₅ ⟶ O₄}
    (H₁ : A₁ ≫ A₂ ≫ Z = B₁) (H₂ : A₃ ≫ Z' = Z ≫ T₂) (H₃ : A₄' ≫ Z' = A₅ ≫ W)
    (H₃' : A₄ ≫ A₄' = 𝟙 O₄) (H₄ : A₆ ≫ V = W ≫ T₁) (H₅ : A₇ ≫ A₈ ≫ Y = V)
    (H₆ : T₂ ≫ T₁ = B₂) (H₇ : Y ≫ B₃ = 𝟙 O₉) :
    B₁ ≫ B₂ ≫ B₃ = A₁ ≫ A₂ ≫ A₃ ≫ A₄ ≫ A₅ ≫ A₆ ≫ A₇ ≫ A₈ := by
  have key : A₃ ≫ A₄ ≫ A₅ ≫ A₆ ≫ A₇ ≫ A₈ ≫ Y = Z ≫ B₂ :=
    calc A₃ ≫ A₄ ≫ A₅ ≫ A₆ ≫ A₇ ≫ A₈ ≫ Y = A₃ ≫ A₄ ≫ A₅ ≫ A₆ ≫ V := by rw [H₅]
      _ = A₃ ≫ A₄ ≫ A₅ ≫ W ≫ T₁ := by rw [H₄]
      _ = A₃ ≫ A₄ ≫ A₄' ≫ Z' ≫ T₁ := by
            rw [← Category.assoc A₅ W T₁, ← H₃, Category.assoc]
      _ = A₃ ≫ Z' ≫ T₁ := by rw [← Category.assoc A₄ A₄' _, H₃', Category.id_comp]
      _ = Z ≫ T₂ ≫ T₁ := by rw [← Category.assoc A₃ Z' T₁, H₂, Category.assoc]
      _ = Z ≫ B₂ := by rw [H₆]
  rw [← H₁]
  simp only [Category.assoc, ← reassoc_of% key, H₇, Category.comp_id]

/-! #### Pasting on the derived pullback side -/

variable {X'' X' X Y'' Y' Y : RingedSpace.{u, u}} (g' : X'' ⟶ X') (g : X' ⟶ X)
  (f'' : X'' ⟶ Y'') (f' : X' ⟶ Y') (f : X ⟶ Y) (h' : Y'' ⟶ Y') (h : Y' ⟶ Y)

/-- The outer rectangle of two horizontally composable commutative squares commutes. -/
theorem hcomp_square (sq₁ : g ≫ f = f' ≫ h) (sq₂ : g' ≫ f' = f'' ≫ h') :
    (g' ≫ g) ≫ f = f'' ≫ h' ≫ h := by
  simp only [Category.assoc, sq₁, reassoc_of% sq₂]

/-- At each object, the isomorphism of iterated derived pullbacks for a horizontal rectangle is the
composite of the ones for the two squares. -/
private theorem derivedPullbackSquare_hpaste_app (sq₁ : g ≫ f = f' ≫ h)
    (sq₂ : g' ≫ f' = f'' ≫ h') (sq : (g' ≫ g) ≫ f = f'' ≫ h' ≫ h)
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    (derivedPullbackCompIsoCanonical f'' (h' ≫ h)).hom.app M ≫
        eqToHom (congrArg (fun r : X'' ⟶ Y ↦ (derivedPullback r).obj M) sq.symm) ≫
        (derivedPullbackCompIsoCanonical (g' ≫ g) f).inv.app M =
      (derivedPullback f'').map ((derivedPullbackCompIsoCanonical h' h).inv.app M) ≫
        (derivedPullbackCompIsoCanonical f'' h').hom.app ((derivedPullback h).obj M) ≫
        eqToHom (congrArg (fun r : X'' ⟶ Y' ↦
          (derivedPullback r).obj ((derivedPullback h).obj M)) sq₂.symm) ≫
        (derivedPullbackCompIsoCanonical g' f').inv.app ((derivedPullback h).obj M) ≫
        (derivedPullback g').map ((derivedPullbackCompIsoCanonical f' h).hom.app M) ≫
        (derivedPullback g').map
          (eqToHom (congrArg (fun r : X' ⟶ Y ↦ (derivedPullback r).obj M) sq₁.symm)) ≫
        (derivedPullback g').map ((derivedPullbackCompIsoCanonical g f).inv.app M) ≫
        (derivedPullbackCompIsoCanonical g' g).hom.app ((derivedPullback f).obj M) :=
  hpaste_chase (compIsoCanonical_inv_map_comp_assoc f'' h' h M)
    (compIsoCanonical_hom_app_congr_left sq₂.symm h M)
    (derivedPullbackCompIsoCanonical_assoc_app g' f' h M)
    (Iso.inv_hom_id_app (derivedPullbackCompIsoCanonical g' f') _)
    (compIsoCanonical_hom_app_congr_right g' sq₁.symm M)
    (compIsoCanonical_inv_map_comp_assoc g' g f M)
    (eqToHom_derivedPullback_obj_trans (congrArg (fun r : X'' ⟶ Y' ↦ r ≫ h) sq₂.symm)
      (congrArg (fun r : X' ⟶ Y ↦ g' ≫ r) sq₁.symm) sq.symm M)
    (Iso.hom_inv_id_app (derivedPullbackCompIsoCanonical (g' ≫ g) f) M)

/-- For two horizontally composable commutative squares of ringed spaces, the isomorphism of
iterated derived pullbacks for the rectangle is the horizontal composite of the ones for the
squares. -/
theorem derivedPullbackSquare_hpaste (sq₁ : g ≫ f = f' ≫ h) (sq₂ : g' ≫ f' = f'' ≫ h')
    (sq : (g' ≫ g) ≫ f = f'' ≫ h' ≫ h) :
    derivedPullbackSquare (g' ≫ g) f'' f (h' ≫ h) sq =
      ((derivedPullbackSquare g f' f h sq₁ ≫ₕ
          derivedPullbackSquare g' f'' f' h' sq₂).whiskerTop
            (derivedPullbackCompIsoCanonical h' h).inv).whiskerBottom
        (derivedPullbackCompIsoCanonical g' g).hom := by
  rw [derivedPullbackSquare_eq_mk (g' ≫ g) f'' f (h' ≫ h), derivedPullbackSquare_eq_mk g f' f h,
    derivedPullbackSquare_eq_mk g' f'' f' h']
  exact twoSquare_hpaste_of_app (derivedPullbackCompIsoCanonical f'' (h' ≫ h)).hom
    (eqToIso (congrArg (fun q : X'' ⟶ Y ↦ derivedPullback q) sq.symm)).hom
    (derivedPullbackCompIsoCanonical (g' ≫ g) f).inv
    (derivedPullbackCompIsoCanonical f' h).hom
    (eqToIso (congrArg (fun q : X' ⟶ Y ↦ derivedPullback q) sq₁.symm)).hom
    (derivedPullbackCompIsoCanonical g f).inv
    (derivedPullbackCompIsoCanonical f'' h').hom
    (eqToIso (congrArg (fun q : X'' ⟶ Y' ↦ derivedPullback q) sq₂.symm)).hom
    (derivedPullbackCompIsoCanonical g' f').inv
    (derivedPullbackCompIsoCanonical h' h).inv (derivedPullbackCompIsoCanonical g' g).hom
    (fun M ↦ eqToHom (congrArg (fun r : X'' ⟶ Y ↦ (derivedPullback r).obj M) sq.symm))
    (fun M ↦ eqToIso_derivedPullback_hom_app sq.symm M)
    (fun M ↦ eqToHom (congrArg (fun r : X' ⟶ Y ↦ (derivedPullback r).obj M) sq₁.symm))
    (fun M ↦ eqToIso_derivedPullback_hom_app sq₁.symm M)
    (fun N ↦ eqToHom (congrArg (fun r : X'' ⟶ Y' ↦ (derivedPullback r).obj N) sq₂.symm))
    (fun N ↦ eqToIso_derivedPullback_hom_app sq₂.symm N)
    (derivedPullbackSquare_hpaste_app g' g f'' f' f h' h sq₁ sq₂ sq)

/-! #### Horizontal pasting of the derived base change morphism -/

/-- If a square of functors is the horizontal composite of two squares, up to transformations of the
top and bottom edge, then its mate is the vertical composite of the mates, up to the same
transformations. -/
private theorem mate_twoSquare_hpaste {A B C D E F : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category E] [Category F]
    {G₁ : A ⥤ C} {G₂ : C ⥤ E} {H₁ : B ⥤ D} {H₂ : D ⥤ F} {Go : A ⥤ E} {Ho : B ⥤ F}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (Sr : TwoSquare G₁ L₁ L₂ H₁) (Sl : TwoSquare G₂ L₂ L₃ H₂) (So : TwoSquare Go L₁ L₃ Ho)
    (cT : Go ⟶ G₁ ⋙ G₂) (cB : H₁ ⋙ H₂ ⟶ Ho)
    (hSo : So = ((Sr ≫ₕ Sl).whiskerTop cT).whiskerBottom cB) :
    mateEquiv adj₁ adj₃ So =
      ((mateEquiv adj₁ adj₂ Sr ≫ᵥ mateEquiv adj₂ adj₃ Sl).whiskerRight cT).whiskerLeft cB := by
  subst hSo
  rw [mateEquiv_whiskerTopBottom adj₁ adj₃ (Sr ≫ₕ Sl) cT cB,
    mateEquiv_vcomp adj₁ adj₂ adj₃ Sr Sl]

/-- For two horizontally composable commutative squares of ringed spaces, the derived base change
transformation of the rectangle is the composite of the ones of the squares, under the isomorphisms
`Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. -/
theorem derivedBaseChangeSquare_hpaste (sq₁ : g ≫ f = f' ≫ h) (sq₂ : g' ≫ f' = f'' ≫ h')
    (sq : (g' ≫ g) ≫ f = f'' ≫ h' ≫ h) :
    derivedBaseChangeSquare (g' ≫ g) f'' f (h' ≫ h) sq =
      ((derivedBaseChangeSquare g f' f h sq₁ ≫ᵥ
          derivedBaseChangeSquare g' f'' f' h' sq₂).whiskerRight
            (derivedPullbackCompIsoCanonical h' h).inv).whiskerLeft
        (derivedPullbackCompIsoCanonical g' g).hom := by
  rw [derivedBaseChangeSquare_eq_mateEquiv (g' ≫ g) f'' f (h' ≫ h),
    derivedBaseChangeSquare_eq_mateEquiv g f' f h,
    derivedBaseChangeSquare_eq_mateEquiv g' f'' f' h']
  exact mate_twoSquare_hpaste (derivedAdjunction f) (derivedAdjunction f')
    (derivedAdjunction f'') (derivedPullbackSquare g f' f h sq₁)
    (derivedPullbackSquare g' f'' f' h' sq₂)
    (derivedPullbackSquare (g' ≫ g) f'' f (h' ≫ h) sq)
    (derivedPullbackCompIsoCanonical h' h).inv (derivedPullbackCompIsoCanonical g' g).hom
    (derivedPullbackSquare_hpaste g' g f'' f' f h' h sq₁ sq₂ sq)

/-- For two horizontally composable commutative squares of ringed spaces, the derived base change
map of the rectangle is the composite of the ones of the right-hand and of the left-hand square. See
[Stacks, Tag 0ATM]. -/
@[stacks 0ATM]
theorem derivedBaseChangeMap_comp_horizontal (sq₁ : g ≫ f = f' ≫ h)
    (sq₂ : g' ≫ f' = f'' ≫ h')
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (derivedPullbackCompIsoCanonical h' h).inv.app ((derivedPushforward f).obj K) ≫
        (derivedPullback h').map (derivedBaseChangeMap g f' f h sq₁ K) ≫
        derivedBaseChangeMap g' f'' f' h' sq₂ ((derivedPullback g).obj K) ≫
        (derivedPushforward f'').map ((derivedPullbackCompIsoCanonical g' g).hom.app K) =
      derivedBaseChangeMap (g' ≫ g) f'' f (h' ≫ h)
        (hcomp_square g' g f'' f' f h' h sq₁ sq₂) K := by
  have h₀ := congr_app
    (derivedBaseChangeSquare_hpaste g' g f'' f' f h' h sq₁ sq₂
      (hcomp_square g' g f'' f' f h' h sq₁ sq₂)) K
  simp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, TwoSquare.vComp,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc] at h₀
  exact h₀.symm

end

end DCAG.Cohomology.DerivedBaseChange

end
