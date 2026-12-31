/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/
BaseChangePastingOnRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Pasting of base change maps

The base change map of a square of left adjoints is the mate of a comparison of its two composites.
This file shows that these comparisons and their mates paste, for two squares with a common
vertical or a common horizontal side. The functors are arbitrary; they are applied to derived
inverse and direct images.

## Main definitions

* `transportNatTrans`: the transformation of an equality of functors, given on objects.

## Main results

* `squareComparison_horizontal`: the comparisons of two squares with a common vertical side paste.
* `baseChangeMate_horizontal`: so do their mates.
* `mate_twoSquare_paste`: the mates of two squares with a common horizontal side paste.

## References

* [Stacks Project, Tag 0E46](https://stacks.math.columbia.edu/tag/0E46)
* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.TwoSquare

namespace DCAG.Cohomology.DerivedBaseChangePasting

/-- The transformation of an equality of functors, given on objects by `eqToHom`. -/
def transportNatTrans {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B} (e : F = G) :
    F ⟶ G where
  app M := eqToHom (Functor.congr_obj e M)
  naturality _ _ p := by
    subst e
    simp

/-- On an object, `transportNatTrans` is `eqToHom`. -/
@[simp]
theorem transportNatTrans_app {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B}
    (e : F = G) (M : A) :
    (transportNatTrans e).app M = eqToHom (Functor.congr_obj e M) :=
  rfl

/-- The transformations of two equalities compose to that of their composite. -/
private theorem transportNatTrans_app_trans {A B : Type*} [Category* A] [Category* B]
    {F₁ F₂ F₃ : A ⥤ B} (a : F₁ = F₂) (b : F₂ = F₃) (p : F₁ = F₃) (M : A) :
    (transportNatTrans a).app M ≫ (transportNatTrans b).app M =
      (transportNatTrans p).app M := by
  simp only [transportNatTrans_app, eqToHom_trans]

/-- The inverse of a composite of four morphisms, given the inverse of each. -/
theorem comp₄_inv {E : Type*} [Category* E] {V₀ V₁ V₂ V₃ V₄ : E}
    (p : V₀ ⟶ V₁) (p' : V₁ ⟶ V₀) {a : V₁ ⟶ V₂} {a' : V₂ ⟶ V₁} (q : V₂ ⟶ V₃) (q' : V₃ ⟶ V₂)
    {b : V₃ ⟶ V₄} {b' : V₄ ⟶ V₃} {c : V₀ ⟶ V₄} {c' : V₄ ⟶ V₀}
    (hp : p' ≫ p = 𝟙 V₁) (ha : a' ≫ a = 𝟙 V₂) (hq : q' ≫ q = 𝟙 V₃) (hb : b' ≫ b = 𝟙 V₄)
    (hc : c ≫ c' = 𝟙 V₀) (h : p ≫ a ≫ q ≫ b = c) :
    b' ≫ q' ≫ a' ≫ p' = c' := by
  rw [← Category.comp_id (b' ≫ q' ≫ a' ≫ p'), ← hc, ← h]
  simp only [Category.assoc, reassoc_of% hp, reassoc_of% ha, reassoc_of% hq, reassoc_of% hb]

/-- Two commutative squares with a common vertical side have comparisons of their composites,
given by composition isomorphisms and the equalities `esq`, `esq'`. If the composition
isomorphisms are associative (`h1`, `h2`, `h3`) and compatible with the equalities (`h4`, `h5`),
then the comparison of the outer square is the composite of the two. -/
theorem squareComparison_horizontal
    {X X' X'' Y Y' Y'' : Type*} [Category* X] [Category* X'] [Category* X'']
    [Category* Y] [Category* Y'] [Category* Y'']
    {H : X ⥤ X'} {H' : X' ⥤ X''} {Hc : X ⥤ X''}
    {F : X ⥤ Y} {F' : X' ⥤ Y'} {F'' : X'' ⥤ Y''}
    {G : Y ⥤ Y'} {G' : Y' ⥤ Y''} {Gc : Y ⥤ Y''}
    {P P₂ : X ⥤ Y'} {Q Q₂ : X' ⥤ Y''} {R R₂ W : X ⥤ Y''}
    (nH : H ⋙ H' ≅ Hc) (nG : G ⋙ G' ≅ Gc)
    (a : H ⋙ F' ≅ P) (b : F ⋙ G ≅ P₂)
    (a' : H' ⋙ F'' ≅ Q) (b' : F' ⋙ G' ≅ Q₂)
    (a₀ : Hc ⋙ F'' ≅ R) (b₀ : F ⋙ Gc ≅ R₂)
    (d : H ⋙ Q ≅ R) (e : P₂ ⋙ G' ≅ R₂) (k : P ⋙ G' ≅ W) (m : H ⋙ Q₂ ≅ W)
    (esq : P = P₂) (esq' : Q = Q₂) (eouter : R = R₂) (eWR : W = R₂) (eRW : R = W)
    (h1 : ∀ M, a'.hom.app (H.obj M) ≫ d.hom.app M =
      F''.map (nH.hom.app M) ≫ a₀.hom.app M)
    (h2 : ∀ M, nG.hom.app (F.obj M) ≫ b₀.hom.app M =
      G'.map (b.hom.app M) ≫ e.hom.app M)
    (h3 : ∀ M, b'.hom.app (H.obj M) ≫ m.hom.app M =
      G'.map (a.hom.app M) ≫ k.hom.app M)
    (h4 : ∀ M, G'.map ((transportNatTrans esq).app M) ≫ e.hom.app M =
      k.hom.app M ≫ (transportNatTrans eWR).app M)
    (h5 : ∀ M, (transportNatTrans esq').app (H.obj M) ≫ m.hom.app M =
      d.hom.app M ≫ (transportNatTrans eRW).app M)
    (M : X) :
    F''.map (nH.inv.app M) ≫
        (a'.hom.app (H.obj M) ≫ (transportNatTrans esq').app (H.obj M) ≫
          b'.inv.app (H.obj M)) ≫
        G'.map (a.hom.app M ≫ (transportNatTrans esq).app M ≫ b.inv.app M) ≫
        nG.hom.app (F.obj M) =
      a₀.hom.app M ≫ (transportNatTrans eouter).app M ≫ b₀.inv.app M := by
  apply (cancel_mono (b₀.hom.app M)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [h2 M]
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Functor.map_comp, Category.assoc, h4 M, ← reassoc_of% (h3 M)]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% (h5 M), transportNatTrans_app_trans eRW eWR eouter M, reassoc_of% (h1 M)]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- If the comparison of the outer square is the composite of those of two squares with a common
vertical side, then its mate `c₀` is the composite of their mates `c` and `c'`. The comparison of
the second square is given by its three factors `x'`, `y'`, `z'`. -/
theorem baseChangeMate_horizontal {A A' A'' B B' B'' : Type*}
    [Category* A] [Category* A'] [Category* A''] [Category* B] [Category* B'] [Category* B'']
    {F : B ⥤ A} {R : A ⥤ B} {F' : B' ⥤ A'} {R' : A' ⥤ B'} {F'' : B'' ⥤ A''} {R'' : A'' ⥤ B''}
    (adj : F ⊣ R) (adj' : F' ⊣ R') (adj'' : F'' ⊣ R'')
    {G : A ⥤ A'} {G' : A' ⥤ A''} {H : B ⥤ B'} {H' : B' ⥤ B''} {G₀ : A ⥤ A''} {H₀ : B ⥤ B''}
    (eG : G ⋙ G' ≅ G₀) (eH : H ⋙ H' ≅ H₀)
    (sa : ∀ M : B, (H ⋙ F').obj M ⟶ (F ⋙ G).obj M)
    {P₁ P₂ : B' ⥤ A''} (x' : H' ⋙ F'' ⟶ P₁) (y' : P₁ ⟶ P₂) (z' : P₂ ⟶ F' ⋙ G')
    (s₀a : ∀ M : B, (H₀ ⋙ F'').obj M ⟶ (F ⋙ G₀).obj M)
    (hs : ∀ M, F''.map (eH.inv.app M) ≫
      (x'.app (H.obj M) ≫ y'.app (H.obj M) ≫ z'.app (H.obj M)) ≫
      G'.map (sa M) ≫ eG.hom.app (F.obj M) = s₀a M)
    (K : A) (c : H.obj (R.obj K) ⟶ R'.obj (G.obj K))
    (c' : H'.obj (R'.obj (G.obj K)) ⟶ R''.obj (G'.obj (G.obj K)))
    (c₀ : H₀.obj (R.obj K) ⟶ R''.obj (G₀.obj K))
    (hc : (adj'.homEquiv _ _).symm c = sa (R.obj K) ≫ G.map (adj.counit.app K))
    (hc' : (adj''.homEquiv _ _).symm c' =
      (x'.app (R'.obj (G.obj K)) ≫ y'.app (R'.obj (G.obj K)) ≫ z'.app (R'.obj (G.obj K))) ≫
        G'.map (adj'.counit.app (G.obj K)))
    (hc₀ : (adj''.homEquiv _ _).symm c₀ = s₀a (R.obj K) ≫ G₀.map (adj.counit.app K)) :
    eH.inv.app (R.obj K) ≫ H'.map c ≫ c' ≫ R''.map (eG.hom.app K) = c₀ := by
  apply (adj''.homEquiv _ _).symm.injective
  rw [adj''.homEquiv_naturality_left_symm, adj''.homEquiv_naturality_left_symm,
    adj''.homEquiv_naturality_right_symm, hc', hc₀]
  have h₁ : F''.map (H'.map c) ≫ x'.app _ ≫ y'.app _ ≫ z'.app _ =
      (x'.app _ ≫ y'.app _ ≫ z'.app _) ≫ G'.map (F'.map c) := by
    simpa only [NatTrans.comp_app, Functor.comp_map] using (x' ≫ y' ≫ z').naturality c
  have h₂ : F'.map c ≫ adj'.counit.app (G.obj K) = sa (R.obj K) ≫ G.map (adj.counit.app K) := by
    rw [← hc, Adjunction.homEquiv_counit]
  have h₃ := eG.hom.naturality (adj.counit.app K)
  simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map, Category.assoc] at h₁ h₃ ⊢
  rw [reassoc_of% h₁, ← G'.map_comp_assoc, h₂, ← hs, G'.map_comp]
  simp only [Category.assoc, h₃]

/-- The comparisons of the composites of a commutative square and of the transposed square are
inverse to each other. -/
theorem squareComparison_comp_symm {A B : Type*} [Category* A] [Category* B]
    {F G P Q : A ⥤ B} (u : F ≅ P) (v : G ≅ Q) (e : P = Q) (e' : Q = P) (M : A) :
    (u.hom.app M ≫ (transportNatTrans e).app M ≫ v.inv.app M) ≫
        (v.hom.app M ≫ (transportNatTrans e').app M ≫ u.inv.app M) = 𝟙 (F.obj M) := by
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, transportNatTrans_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_app]

/-- Let a square be pasted from two squares with a common horizontal side, up to comparisons
`cL`, `cR` of the composites of the vertical sides. Then its mate is pasted from the two mates, up
to the conjugates `dL`, `dR` of these comparisons. -/
theorem mate_twoSquare_paste {A B C D E F : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* F]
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
      ((mateEquiv adjLu adjRu Su ≫ₕ mateEquiv adjLl adjRl Sl).whiskerTop dL).whiskerBottom dR := by
  subst hSo
  subst hdL
  subst hdR
  rw [mateEquiv_conjugateEquiv_vcomp adjLo (adjRl.comp adjRu) adjRo,
    conjugateEquiv_mateEquiv_vcomp adjLo (adjLl.comp adjLu) (adjRl.comp adjRu), mateEquiv_hcomp]

/-- The conjugate of the inverse of an isomorphism `cmp : L₁ ≅ L₂` of left adjoints is the
comparison of their right adjoints as right adjoints of `L₂`. -/
theorem conjugateEquiv_iso_inv {A B : Type*} [Category* A] [Category* B]
    {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (cmp : L₁ ≅ L₂) :
    conjugateEquiv adj₁ adj₂ cmp.inv =
      (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft cmp) adj₂).hom := by
  ext Y
  apply (adj₂.homEquiv (R₁.obj Y) Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    conjugateEquiv_counit adj₁ adj₂ cmp.inv Y, Adjunction.rightAdjointUniq_hom_app_counit]
  simp

end DCAG.Cohomology.DerivedBaseChangePasting

end
