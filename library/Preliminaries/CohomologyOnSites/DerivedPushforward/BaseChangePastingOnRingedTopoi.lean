/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/BaseChangePastingOnRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.BaseChangeCompositionOnRingedTopoi
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.DerivedCategories.Sites.Simplicial.DerivedSystem

/-!
# Pasting of derived base change maps for ringed topoi

Two commutative squares of ringed topoi sharing an edge paste to a commutative rectangle, and the
derived base change map of Stacks 07A7 for the rectangle is the composite of the derived base
change maps of the two squares, read through the composition isomorphisms for the two composite
legs.  There are two such statements, according to whether the shared edge is vertical or
horizontal:

```
         g''        g'                  k
  X'' ———→ X' ———→ X             B' ———→ B
   |f''      |f'     |f            |f'     |f
   v         v       v             v       v
  Y'' ———→ Y' ———→ Y             C' ———→ C
         h          g                  l
                                   |g'     |g
                                   v       v
                                  D' ———→ D
                                       m
```

For the horizontal pasting the two composite legs are the horizontal composites `g ∘ h` and
`g' ∘ g''`, compared with the iterated derived pullbacks by the composition formula of Stacks
0D6D; this is Stacks 0E47.  For the vertical pasting they are the vertical composites `g ∘ f` and
`g' ∘ f'`, and what compares the iterated derived pushforwards with the derived pushforward along
the composite is `derivedPushforwardCompIso`; this is Stacks 0E46.

## Implementation notes

*Where the content is.*  The derived base change morphism is the mate of the comparison of the two
iterated derived pullbacks around a square, so both pasting laws reduce to the pasting of those
comparisons, and that in turn to the cocycle identity
`DCAG.Cohomology.DerivedBaseChangeComposition.derivedPullbackCompComparison_assoc` of Stacks
0D6D, used three times, together with the compatibility of the composition isomorphism with an
equality of either of its two arguments.  `squareComparison_horizontal` carries out that argument
on abstract functors, and `derivedSquareComparison_horizontal` is a single application of it.

*Composition of morphisms of ringed topoi is strictly associative.*  So the transports that the
ringed-space analogue `DCAG.Cohomology.DerivedBaseChange.derivedPullbackSquare_paste` of Stacks
0ATL carries along an associativity isomorphism are absent here: in
`squareComparison_horizontal` the three identifications of a threefold composite with its other
bracketing are made at the level of types, by instantiating one functor variable with two
definitionally equal spellings.  Instance resolution is still syntactic, so each spelling of a
composite carries its own `HasLeftDerivedFunctor` hypothesis.

*Why everything formal is on abstract functors.*
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback` and
`derivedPushforward` are reducible abbreviations over total derived functors, and a rewriting step
performed at these types forces the elaborator and then the kernel to unfold the localization
construction.  Every rearrangement below is therefore a lemma on variables —
`squareComparison_horizontal`, `baseChangeMate_horizontal`, `twoSquare_paste_of_app`,
`mate_twoSquare_paste`, `comp₄_inv` — of which the geometric statement is one application.

*Why the transports are componentwise.*  `derivedPullbackCongr` is built by substituting the
equality of morphisms, so its components do not reduce while that equality is a variable;
`transportNatTrans` is a projection out of an explicit structure and does.
`derivedPullbackCongr_inv_app` is the single bridge between the two spellings, and
`derivedBaseChangeMap_adjoint_split` is where it is used to restate the adjoint characterization
of Stacks 07A7 in the form the pasting argument consumes.

*The derived pushforward composition isomorphism is unconditional.*  Both `Rf_* ⋙ Rg_*` and
`R(g ∘ f)_*` are right adjoint to the derived pullback along `g ∘ f` — the second by the derived
adjunction of Stacks 07A6, the first by the composite of the two derived adjunctions transported
along Stacks 0D6D — so `CategoryTheory.Adjunction.rightAdjointUniq` produces the comparison with
no hypothesis on the morphisms beyond their being morphisms of ringed topoi, and
`conjugateEquiv_iso_inv` identifies it with the adjoint of the Stacks 0D6D isomorphism.

## References

* [Stacks Project, Tag 0E46](https://stacks.math.columbia.edu/tag/0E46)
* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.TwoSquare
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.Cohomology.DerivedBaseChangeComposition
open DCAG.Cohomology.DerivedPullbackOnRingedTopoi

namespace DCAG.Cohomology.DerivedBaseChangePasting

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-! ### Abstract bookkeeping -/

/-- The transport along an equality of functors, defined componentwise. -/
def transportNatTrans {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B} (e : F = G) :
    F ⟶ G where
  app M := eqToHom (Functor.congr_obj e M)
  naturality _ _ p := by
    subst e
    simp

/-- The components of `transportNatTrans` are those of `eqToHom`. -/
@[simp]
theorem transportNatTrans_app {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B}
    (e : F = G) (M : A) :
    (transportNatTrans e).app M = eqToHom (Functor.congr_obj e M) :=
  rfl

/-- Two transports between functors compose to the transport along the composed equality. -/
theorem transportNatTrans_app_trans {A B : Type*} [Category* A] [Category* B] {F₁ F₂ F₃ : A ⥤ B}
    (a : F₁ = F₂) (b : F₂ = F₃) (p : F₁ = F₃) (M : A) :
    (transportNatTrans a).app M ≫ (transportNatTrans b).app M =
      (transportNatTrans p).app M := by
  simp only [transportNatTrans_app, eqToHom_trans]

/-- Naturality of a transformation out of a composite functor, with the composite unfolded. -/
theorem natTrans_comp_naturality {A B B' : Type*} [Category* A] [Category* B] [Category* B']
    {P : A ⥤ B} {Q : B ⥤ B'} {T : A ⥤ B'} (α : P ⋙ Q ⟶ T) {M N : A} (u : M ⟶ N) :
    Q.map (P.map u) ≫ α.app N = α.app M ≫ T.map u := by
  simpa only [Functor.comp_map] using α.naturality u

/-- Naturality of a threefold composite of natural transformations, taken componentwise. -/
theorem natTrans_comp₃_naturality {A B : Type*} [Category* A] [Category* B] {F₁ F₂ F₃ F₄ : A ⥤ B}
    (x : F₁ ⟶ F₂) (y : F₂ ⟶ F₃) (z : F₃ ⟶ F₄) {M N : A} (u : M ⟶ N) :
    F₁.map u ≫ x.app N ≫ y.app N ≫ z.app N =
      (x.app M ≫ y.app M ≫ z.app M) ≫ F₄.map u := by
  rw [x.naturality_assoc, y.naturality_assoc, z.naturality, Category.assoc, Category.assoc]

/-- Naturality of a threefold componentwise composite between two composite functors, in the form
`baseChangeMate_horizontal` consumes it. -/
theorem comp₃_app_naturality_assoc {X X' Y' Y'' : Type*}
    [Category* X] [Category* X'] [Category* Y'] [Category* Y'']
    {H' : X ⥤ X'} {F'' : X' ⥤ Y''} {F' : X ⥤ Y'} {G' : Y' ⥤ Y''} {P₁ P₂ : X ⥤ Y''}
    (x : H' ⋙ F'' ⟶ P₁) (y : P₁ ⟶ P₂) (z : P₂ ⟶ F' ⋙ G') {M N : X} (u : M ⟶ N) {T : Y''}
    (v : (F' ⋙ G').obj N ⟶ T) :
    F''.map (H'.map u) ≫ x.app N ≫ y.app N ≫ z.app N ≫ v =
      x.app M ≫ y.app M ≫ z.app M ≫ G'.map (F'.map u) ≫ v := by
  rw [reassoc_of% (natTrans_comp₃_naturality x y z u)]

/-- Inverting a fourfold composite, with the inverse of each factor supplied separately.

Stated on variables: the morphisms it is applied to are components of comparisons between
composites of derived functors, where the rearrangement is unaffordable in place. -/
theorem comp₄_inv {E : Type*} [Category* E] {V₀ V₁ V₂ V₃ V₄ : E}
    (p : V₀ ⟶ V₁) (p' : V₁ ⟶ V₀) {a : V₁ ⟶ V₂} {a' : V₂ ⟶ V₁} (q : V₂ ⟶ V₃) (q' : V₃ ⟶ V₂)
    {b : V₃ ⟶ V₄} {b' : V₄ ⟶ V₃} {c : V₀ ⟶ V₄} {c' : V₄ ⟶ V₀}
    (hp : p' ≫ p = 𝟙 V₁) (ha : a' ≫ a = 𝟙 V₂) (hq : q' ≫ q = 𝟙 V₃) (hb : b' ≫ b = 𝟙 V₄)
    (hc : c ≫ c' = 𝟙 V₀) (h : p ≫ a ≫ q ≫ b = c) :
    b' ≫ q' ≫ a' ≫ p' = c' := by
  rw [← Category.comp_id (b' ≫ q' ≫ a' ≫ p'), ← hc, ← h]
  simp only [Category.assoc, reassoc_of% hp, reassoc_of% ha, reassoc_of% hq, reassoc_of% hb]

/-! ### The two abstract pasting lemmas -/

/-- **Horizontal composition of the comparison maps attached to two squares.**

Each square comparison is built from two composition isomorphisms and a transport along the
equality expressing commutativity of the square.  The identity is then a formal consequence of
associativity for those composition isomorphisms (`h1`, `h2`, `h3`), of their compatibility with
the two commutativity equalities (`h4`, `h5`), and of transport bookkeeping.

The statement is kept at the level of abstract functors on purpose: the functors it is applied to
are reducible abbreviations for a left derived functor, so performing this computation at the
concrete types forces the elaborator and the kernel to unfold the whole localization
construction. -/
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
  exact CategoryTheory.Functor.map_id_comp _ _

/-- **Horizontal composition for adjoint mates**: if the three squares of left adjoints compose,
so do the mates of their right adjoints.

The outer two square comparisons are given by their components `sa` and `s₀a`, and the middle one
by its three factors `x'`, `y'`, `z'`, so that the naturality the argument needs is the naturality
of those factors and no comparison of a transformation with its components is required at the
concrete types. -/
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
  simp only [Category.assoc]
  rw [comp₃_app_naturality_assoc x' y' z' c, ← G'.map_comp_assoc]
  change F''.map (eH.inv.app (R.obj K)) ≫ x'.app (H.obj (R.obj K)) ≫
      y'.app (H.obj (R.obj K)) ≫ z'.app (H.obj (R.obj K)) ≫
      G'.map ((adj'.homEquiv _ _).symm c) ≫ eG.hom.app K = _
  rw [hc, ← hs (R.obj K), Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun t => F''.map (eH.inv.app (R.obj K)) ≫ x'.app (H.obj (R.obj K)) ≫
      y'.app (H.obj (R.obj K)) ≫ z'.app (H.obj (R.obj K)) ≫ G'.map (sa (R.obj K)) ≫ t)
    (natTrans_comp_naturality eG.hom (adj.counit.app K))

/-- Two mutually inverse square comparisons: a composition isomorphism, a transport along an
equality of functors and the inverse of a second composition isomorphism, against the same data
for the transposed square. -/
theorem squareComparison_comp_symm {A B : Type*} [Category* A] [Category* B]
    {F G P Q : A ⥤ B} (u : F ≅ P) (v : G ≅ Q) (e : P = Q) (e' : Q = P) (M : A) :
    (u.hom.app M ≫ (transportNatTrans e).app M ≫ v.inv.app M) ≫
        (v.hom.app M ≫ (transportNatTrans e').app M ≫ u.inv.app M) = 𝟙 (F.obj M) := by
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, transportNatTrans_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_app]

/-- **Pasting of mates, with every functor and adjunction a variable.**

If an outer 2-square is the vertical composite of two inner ones whiskered with comparisons `cL`,
`cR` of the two composite legs, then its mate is the horizontal composite of the two inner mates
whiskered with the conjugates `dL`, `dR` of those comparisons. -/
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

/-- **The conjugate of an isomorphism of left adjoints is the canonical comparison of the right
adjoints.**  For adjunctions `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` and an isomorphism
`cmp : L₁ ≅ L₂`, the conjugate of `cmp.inv` is the comparison of `R₁` and `R₂` as two right
adjoints of `L₂`. -/
theorem conjugateEquiv_iso_inv {A B : Type*} [Category* A] [Category* B]
    {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (cmp : L₁ ≅ L₂) :
    conjugateEquiv adj₁ adj₂ cmp.inv =
      (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft cmp) adj₂).hom := by
  ext Y
  apply (adj₂.homEquiv (R₁.obj Y) Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    conjugateEquiv_counit adj₁ adj₂ cmp.inv Y, Adjunction.rightAdjointUniq_hom_app_counit]
  simp

end

end DCAG.Cohomology.DerivedBaseChangePasting

end
