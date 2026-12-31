/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DualityDescentDiagrams.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Commutative diagrams for the derived internal Hom

This file has commutative diagrams in an arbitrary category that relate composition, evaluation and
the tensor product of the derived internal Hom at derived objects and at complexes.

## Main results

* `DCAG.Cohomology.DualityDescent.inv_comp_eq_of_transport`,
  `DCAG.Cohomology.DualityDescent.leg_of_inv_comp`: a morphism in terms of isomorphic objects.
* `DCAG.Cohomology.DualityDescent.bifunctor_target_naturality`: a square for a bifunctor that is
  contravariant in the first variable.
* `DCAG.Cohomology.DualityDescent.comp_app_descent`: composition and evaluation.
* `DCAG.Cohomology.DualityDescent.assoc_descent`: an associativity square and isomorphisms of its
  objects.
* `DCAG.Cohomology.DualityDescent.paste_composition_unit`: composition, evaluation and the right
  unit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

namespace DCAG.Cohomology.DualityDescent

/-! ### Transport of a leg along a naturality square -/

/-- Let `A`, `A'`, `c` and `t` be isomorphisms with `w ≫ A' = A ≫ c⁻¹`. Then `A'⁻¹ ≫ q` is
determined by the composite `A⁻¹ ≫ w ≫ q ≫ t`. -/
theorem inv_comp_eq_of_transport {D : Type*} [Category D]
    {FHc FHm Hc Hm T S : D} (A : FHc ≅ Hc) (A' : FHm ≅ Hm) (c : Hm ≅ Hc)
    (w : FHc ⟶ FHm) (q : FHm ⟶ T) (t : T ≅ S) {m : Hc ⟶ S} {g : Hm ⟶ T}
    (hnat : w ≫ A'.hom = A.hom ≫ c.inv)
    (hlanded : A.inv ≫ w ≫ q ≫ t.hom = m)
    (hrhs : c.hom ≫ m ≫ t.inv = g) :
    A'.inv ≫ q = g := by
  have hAw : A.inv ≫ w = c.inv ≫ A'.inv := by
    rw [← Iso.eq_comp_inv] at hnat
    rw [hnat, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hrhs, ← hlanded, ← Category.assoc A.inv, hAw]
  simp

/-- Let `c` and `t` be isomorphisms. Then `w ≫ q'` is determined by the composite
`c⁻¹ ≫ w ≫ q' ≫ t`. -/
theorem leg_of_inv_comp {D : Type*} [Category D] {a b p q r : D}
    (c : a ≅ p) (w : a ⟶ b) (q' : b ⟶ q) (t : q ≅ r) {m : p ⟶ r} {g : a ⟶ q}
    (h1 : c.inv ≫ w ≫ q' ≫ t.hom = m) (h2 : c.hom ≫ m ≫ t.inv = g) :
    w ≫ q' = g := by
  subst h1 h2
  simp

/-! ### Pastes for a bifunctor contravariant in its first variable -/

/-- Let `F` be a bifunctor that is contravariant in the first variable. For a morphism `a` and a
commutative square `n ≫ φ' = φ ≫ m` the morphisms that `a`, `n` and `φ'` and that `φ`, `a` and `m`
induce are equal. -/
theorem bifunctor_target_naturality {D : Type*} [Category D] (F : Dᵒᵖ ⥤ D ⥤ D)
    {A A' M M' N N' : D} (a : A' ⟶ A) (m : M ⟶ M') (φ : N ⟶ M) (φ' : N' ⟶ M') (n : N ⟶ N')
    (h : n ≫ φ' = φ ≫ m) :
    ((F.map a.op).app N ≫ (F.obj (op A')).map n) ≫ (F.obj (op A')).map φ' =
      (F.obj (op A)).map φ ≫ ((F.map a.op).app M ≫ (F.obj (op A')).map m) := by
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_comp,
    ← Category.assoc, ← (F.map a.op).naturality φ, Category.assoc]

/-! ### Descent of the composition law along comparisons -/

/-- Let `F` be a bifunctor, and let `σH : QH ≅ RH`, `σG : QG ≅ RG` and `σE : QE ⟶ RE`. If a
composition `F(RH, RG) ⟶ RE` and evaluations are given on `QH`, `QG` and `QE` by morphisms that are
compatible with each other, then they are compatible on `RH`, `RG` and `RE`. -/
theorem comp_app_descent {C : Type*} [Category C] (F : C ⥤ C ⥤ C)
    {QH QG QE RH RG RE QP QJ QI THG THGP TGP THGP2 THJ : C}
    (σH : QH ⟶ RH) (σG : QG ⟶ RG) (σE : QE ⟶ RE) (hσH : IsIso σH) (hσG : IsIso σG)
    (comp : (F.obj RH).obj RG ⟶ RE) (appKM : (F.obj RE).obj QP ⟶ QI)
    (appKL : (F.obj RG).obj QP ⟶ QJ) (appLM : (F.obj RH).obj QJ ⟶ QI)
    (αR : (F.obj ((F.obj RH).obj RG)).obj QP ⟶ (F.obj RH).obj ((F.obj RG).obj QP))
    (αQ : (F.obj ((F.obj QH).obj QG)).obj QP ⟶ (F.obj QH).obj ((F.obj QG).obj QP))
    (tHG : (F.obj QH).obj QG ⟶ THG) (tHGP : (F.obj THG).obj QP ⟶ THGP)
    (tGP : (F.obj QG).obj QP ⟶ TGP) (tHGP2 : (F.obj QH).obj TGP ⟶ THGP2)
    (tHJ : (F.obj QH).obj QJ ⟶ THJ)
    (mDC : THG ⟶ QE) (mUU : THGP ⟶ QI) (qα : THGP ⟶ THGP2) (mWE : THGP2 ⟶ THJ)
    (evGP : TGP ⟶ QJ) (evHJ : THJ ⟶ QI)
    (h1 : (F.map σH).app QG ≫ (F.obj RH).map σG ≫ comp = tHG ≫ mDC ≫ σE)
    (h2a : (F.map mDC).app QP ≫ (F.map σE).app QP ≫ appKM = tHGP ≫ mUU)
    (h2b : (F.map σG).app QP ≫ appKL = tGP ≫ evGP)
    (h2c : (F.map σH).app QJ ≫ appLM = tHJ ≫ evHJ)
    (h3 : (F.obj QH).map evGP ≫ tHJ = tHGP2 ≫ mWE)
    (h4 : (F.map tHG).app QP ≫ tHGP ≫ qα = αQ ≫ (F.obj QH).map tGP ≫ tHGP2)
    (h5 : mUU = qα ≫ mWE ≫ evHJ)
    (hα : (F.map ((F.map σH).app QG ≫ (F.obj RH).map σG)).app QP ≫ αR =
      αQ ≫ (F.map σH).app ((F.obj QG).obj QP) ≫ (F.obj RH).map ((F.map σG).app QP)) :
    (F.map comp).app QP ≫ appKM = αR ≫ (F.obj RH).map appKL ≫ appLM := by
  have := hσH
  have := hσG
  rw [← cancel_epi ((F.map ((F.map σH).app QG ≫ (F.obj RH).map σG)).app QP)]
  have eL : (F.map ((F.map σH).app QG ≫ (F.obj RH).map σG)).app QP ≫
      (F.map comp).app QP ≫ appKM =
        αQ ≫ (F.obj QH).map ((F.map σG).app QP ≫ appKL) ≫ (F.map σH).app QJ ≫ appLM := by
    rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, Category.assoc, h1,
      Functor.map_comp, Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app, Category.assoc,
      Category.assoc, h2a, h5, reassoc_of% h4, h2b, h2c, Functor.map_comp, Category.assoc,
      reassoc_of% h3]
  have eR : (F.map ((F.map σH).app QG ≫ (F.obj RH).map σG)).app QP ≫ αR ≫
      (F.obj RH).map appKL ≫ appLM =
        αQ ≫ (F.obj QH).map ((F.map σG).app QP ≫ appKL) ≫ (F.map σH).app QJ ≫ appLM := by
    rw [reassoc_of% hα, ← reassoc_of% (F.obj RH).map_comp, ← NatTrans.naturality_assoc]
  rw [eL, eR]

/-! ### Descent of an associativity square -/

/-- Let `F` be a bifunctor with natural associativity morphisms, and let `a : A' ≅ A`, `b : B' ≅ B`,
`d : D' ≅ D`. If natural morphisms `t` are compatible with associativity for `A'`, `B'`, `D'`, then
they are so for `A`, `B`, `D`. -/
theorem assoc_descent {C : Type*} [Category C] (F : C ⥤ C ⥤ C)
    {A A' B B' D D' AB AB' BD BD' L L' R R' : C}
    (a : A' ⟶ A) (b : B' ⟶ B) (d : D' ⟶ D) [IsIso a] [IsIso b] [IsIso d]
    (tAB : (F.obj A).obj B ⟶ AB) (tAB' : (F.obj A').obj B' ⟶ AB') (mAB : AB' ⟶ AB)
    (hAB : (F.map a).app B' ≫ (F.obj A).map b ≫ tAB = tAB' ≫ mAB)
    (tBD : (F.obj B).obj D ⟶ BD) (tBD' : (F.obj B').obj D' ⟶ BD') (mBD : BD' ⟶ BD)
    (hBD : (F.map b).app D' ≫ (F.obj B).map d ≫ tBD = tBD' ≫ mBD)
    (tL : (F.obj AB).obj D ⟶ L) (tL' : (F.obj AB').obj D' ⟶ L') (mL : L' ⟶ L)
    (hL : (F.map mAB).app D' ≫ (F.obj AB).map d ≫ tL = tL' ≫ mL)
    (tR : (F.obj A).obj BD ⟶ R) (tR' : (F.obj A').obj BD' ⟶ R') (mR : R' ⟶ R)
    (hR : (F.map a).app BD' ≫ (F.obj A).map mBD ≫ tR = tR' ≫ mR)
    (q : L ⟶ R) (q' : L' ⟶ R') (hq : mL ≫ q = q' ≫ mR)
    (α : (F.obj ((F.obj A).obj B)).obj D ⟶ (F.obj A).obj ((F.obj B).obj D))
    (α' : (F.obj ((F.obj A').obj B')).obj D' ⟶ (F.obj A').obj ((F.obj B').obj D'))
    (hα : (F.map ((F.map a).app B' ≫ (F.obj A).map b)).app D' ≫
        (F.obj ((F.obj A).obj B)).map d ≫ α =
      α' ≫ (F.map a).app ((F.obj B').obj D') ≫ (F.obj A).map ((F.map b).app D' ≫ (F.obj B).map d))
    (h' : (F.map tAB').app D' ≫ tL' ≫ q' = α' ≫ (F.obj A').map tBD' ≫ tR') :
    (F.map tAB).app D ≫ tL ≫ q = α ≫ (F.obj A).map tBD ≫ tR := by
  rw [← cancel_epi ((F.map ((F.map a).app B' ≫ (F.obj A).map b)).app D' ≫
    (F.obj ((F.obj A).obj B)).map d)]
  have e1 : ((F.map ((F.map a).app B' ≫ (F.obj A).map b)).app D' ≫
      (F.obj ((F.obj A).obj B)).map d) ≫ (F.map tAB).app D =
        (F.map tAB').app D' ≫ (F.map mAB).app D' ≫ (F.obj AB).map d := by
    rw [Category.assoc, NatTrans.naturality (F.map tAB) d, ← Category.assoc,
      ← NatTrans.comp_app, ← Functor.map_comp, Category.assoc, hAB, Functor.map_comp,
      NatTrans.comp_app, Category.assoc]
  have e2 : α' ≫ (F.map a).app ((F.obj B').obj D') ≫
      (F.obj A).map ((F.map b).app D' ≫ (F.obj B).map d) ≫ (F.obj A).map tBD =
        α' ≫ (F.obj A').map tBD' ≫ (F.map a).app BD' ≫ (F.obj A).map mBD := by
    rw [← (F.obj A).map_comp, Category.assoc, hBD, (F.obj A).map_comp, ← Category.assoc
      ((F.map a).app _), ← NatTrans.naturality (F.map a) tBD', Category.assoc]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% hL, hq, reassoc_of% h', reassoc_of% hα, reassoc_of% e2, hR]

/-! ### The paste of a composition law with a right unit law -/

/-- Let `cmp : H ⊗ D ⟶ P` be compatible with the evaluations `appP`, `ev` and `appU`, and let
`v : M ⟶ H` be the transpose of `ρ_ M` under `appU`. Then
`(v ▷ D ≫ cmp) ▷ L ≫ appP` is `M ◁ ev` up to the associator and the right unitor. -/
theorem paste_composition_unit {C : Type*} [Category C] [MonoidalCategory C]
    {M H D L P : C} (v : M ⟶ H) (cmp : H ⊗ D ⟶ P) (ev : D ⊗ L ⟶ 𝟙_ C)
    (appP : P ⊗ L ⟶ M) (appU : H ⊗ 𝟙_ C ⟶ M)
    (hC : cmp ▷ L ≫ appP = (α_ H D L).hom ≫ (H ◁ ev) ≫ appU)
    (hUR : v ▷ 𝟙_ C ≫ appU = (ρ_ M).hom) :
    (v ▷ D ≫ cmp) ▷ L ≫ appP = (α_ M D L).hom ≫ (M ◁ ev) ≫ (ρ_ M).hom := by
  rw [comp_whiskerRight, Category.assoc, hC, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, hUR]

end DCAG.Cohomology.DualityDescent

end
