/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.Tactic.TFAE
public import TriangulatedCategories.Defs
public import TriangulatedCategories.Mates.Basic
import TriangulatedCategories.Basic

/-!
# The calculus of mates for functors

Let `F ⊣ G` (unit `η`, counit `ε`) and `F' ⊣ G'` (unit `η'`, counit `ε'`) be adjunctions between
categories, and `H`, `K` functors from the source of `F` to that of `F'` and from the target of `F`
to that of `F'`.  The transformations `α : F'H ⟶ KF` correspond to the transformations
`β : HG ⟶ G'K`, their *right mates*; if `H` and `K` are identities, `α` and `β` are *conjugate*.
This file has the calculus of mates ([GL26, §7.1]) for functors between categories in arbitrary
universes; for an arbitrary 2-category it is in
`library/TriangulatedCategories/Mates/Bicategory.lean` and
`library/TriangulatedCategories/Mates/AdjointEquivalenceBicategory.lean`.

## Main definitions

* `DCAG.CategoricalPreliminaries.matesHomTop`,
  `DCAG.CategoricalPreliminaries.matesHomLeft`,
  `DCAG.CategoricalPreliminaries.matesHomRight`,
  `DCAG.CategoricalPreliminaries.matesHomBottom`: the four bijections between `Hom(F'H, KF)`,
  `Hom(H, G'KF)`, `Hom(F'HG, K)` and `Hom(HG, G'K)`, the Hom-equivalences of the whiskered
  adjunctions on functor categories.
* `DCAG.CategoricalPreliminaries.CounitSquare`,
  `DCAG.CategoricalPreliminaries.UnitSquare`,
  `DCAG.CategoricalPreliminaries.HomLadder`: the squares `Kε ∘ αG = ε'K ∘ F'β` and
  `G'α ∘ η'H = βF ∘ Hη` commute; the bijections `Hom(Fc, d) ≅ Hom(c, Gd)` and
  `Hom(F'Hc, Kd) ≅ Hom(Hc, G'Kd)` are compatible through `K`, `α`, `H` and `β`
  (defined in `library/TriangulatedCategories/Defs.lean`).

## Main results

* `DCAG.CategoricalPreliminaries.mates_hom_square`,
  `DCAG.CategoricalPreliminaries.mates_hom_square_eq_mate`: the square of these four bijections
  commutes and its diagonal sends `α` to its mate ([GL26, Lemma 7.2]).
* `DCAG.CategoricalPreliminaries.mate_eq_tfae`: `α` and `β` are mates if and only if the counit
  square commutes, if and only if the unit square commutes, if and only if the ladder of Hom-sets
  commutes ([GL26, Lemma 7.4]).  The first two equivalences say that `α` and `β` have the same
  image in `Hom(F'HG, K)` and in `Hom(H, G'KF)`, and the last is the naturality of `β`.
* `DCAG.CategoricalPreliminaries.unit_isMate`,
  `DCAG.CategoricalPreliminaries.counit_isMate`: the unit of `F ⊣ G` is the right mate of the
  identity of `F`, and the identity of `G` is the right mate of the counit
  ([GL26, Remark 7.5 (1)]).
* `DCAG.CategoricalPreliminaries.mateEquiv_trans_mateEquiv`: for a square whose four sides are right
  adjoints, the conjugate for the composite adjunctions is the mate of the mate
  ([GL26, Lemma 7.6]).
* `DCAG.CategoricalPreliminaries.conjugateEquiv_comp_of_eq`: conjugation reverses composition
  ([GL26, Lemma 7.9]); it sends identities to identities by Mathlib's `conjugateEquiv_id`.
* `DCAG.CategoricalPreliminaries.isIso_conjugateEquiv_iff`,
  `DCAG.CategoricalPreliminaries.conjugateEquiv_inv_eq_inv`,
  `DCAG.CategoricalPreliminaries.isIso_mate_iff_of_isEquivalence`: `α` is an isomorphism if and only
  if its mate is, for conjugates, and when `H` and `K` are equivalences ([GL26, Lemma 7.11]).  For
  adjoint equivalences `F ⊣ G` and `F' ⊣ G'` it is `DCAG.CategoricalPreliminaries.isIso_mate_iff`
  (`library/TriangulatedCategories/Mates/Basic.lean`).

## Implementation notes

* Mathlib composes functors diagrammatically: `F'H` is `H ⋙ F'`, `KF` is `F ⋙ K`,
  `HG` is `G ⋙ H` and `G'K` is `K ⋙ G'`.  The associators and unitors of `Cat`, identities in a
  strict 2-category, are written out.
* That `α` and `β` are mates is `mate adj adj' α = β`, with `mate` from
  `library/TriangulatedCategories/Mates/Basic.lean` (Mathlib's `mateEquiv`); that they are
  conjugate is said with Mathlib's `conjugateEquiv` ([GL26, Definition 7.3]).
* Mathlib proves `conjugateEquiv_comp` from `mateEquiv_vcomp`, the compatibility of mates with the
  horizontal pasting of squares, which for the double categories of adjunctions is
  `DCAG.CategoricalPreliminaries.mateEquiv_sqHComp`
  (`library/TriangulatedCategories/Mates/Double.lean`).

## References

* E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* S. Mac Lane, *Categories for the working mathematician*, IV.7

## Tags

mate, conjugate, adjunction
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section MatesSquare

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-! ### The square of Hom-bijections -/

/-- The top bijection `Hom(F'H, KF) ≅ Hom(H, G'KF)` of **Lemma 7.2(1)**
(`lem:mates_bijection`): the Hom-equivalence of the adjunction
`(- ⋙ F') ⊣ (- ⋙ G')` induced by `adj' : F' ⊣ G'` on functor categories. -/
def matesHomTop (adj' : F' ⊣ G') : (H ⋙ F' ⟶ F ⋙ K) ≃ (H ⟶ F ⋙ K ⋙ G') :=
  (adj'.whiskerRight C).homEquiv H (F ⋙ K)

/-- The left bijection of **Lemma 7.2(1)** (`lem:mates_bijection`), in the
direction `Hom(F'HG, K) ≅ Hom(F'H, KF)`: the Hom-equivalence of the adjunction
`(G ⋙ -) ⊣ (F ⋙ -)` induced by `adj : F ⊣ G`.  In the square of `mates_hom_square` its inverse
occurs. -/
def matesHomLeft (adj : F ⊣ G) : (G ⋙ H ⋙ F' ⟶ K) ≃ (H ⋙ F' ⟶ F ⋙ K) :=
  (adj.whiskerLeft B).homEquiv (H ⋙ F') K

/-- The right bijection of **Lemma 7.2(1)** (`lem:mates_bijection`), in the
direction `Hom(HG, G'K) ≅ Hom(H, G'KF)`: the Hom-equivalence of the adjunction
`(G ⋙ -) ⊣ (F ⋙ -)` induced by `adj : F ⊣ G`.  In the square of `mates_hom_square` its inverse
occurs. -/
def matesHomRight (adj : F ⊣ G) : (G ⋙ H ⟶ K ⋙ G') ≃ (H ⟶ F ⋙ K ⋙ G') :=
  (adj.whiskerLeft E).homEquiv H (K ⋙ G')

/-- The bottom bijection `Hom(F'HG, K) ≅ Hom(HG, G'K)` of **Lemma 7.2(1)**
(`lem:mates_bijection`): the Hom-equivalence of `(- ⋙ F') ⊣ (- ⋙ G')`. -/
def matesHomBottom (adj' : F' ⊣ G') : (G ⋙ H ⋙ F' ⟶ K) ≃ (G ⋙ H ⟶ K ⋙ G') :=
  (adj'.whiskerRight D).homEquiv (G ⋙ H) K

/-- The components of the top bijection `Hom(F'H, KF) ≅ Hom(H, G'KF)` are `G'(α_c) ∘ η'_{Hc}`. -/
theorem matesHomTop_app (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) (c : C) :
    (matesHomTop adj' α).app c = adj'.unit.app (H.obj c) ≫ G'.map (α.app c) := by
  rw [matesHomTop, Adjunction.homEquiv_unit]
  simp

/-- The components of the right bijection `Hom(H, G'KF) ≅ Hom(HG, G'K)` are `G'K(ε_d) ∘ β_{Gd}`. -/
theorem matesHomRight_symm_app (adj : F ⊣ G) (β : H ⟶ F ⋙ K ⋙ G') (d : D) :
    ((matesHomRight adj).symm β).app d =
      β.app (G.obj d) ≫ G'.map (K.map (adj.counit.app d)) := by
  rw [matesHomRight, Adjunction.homEquiv_counit]
  simp

/-- **Lemma 7.2(1)–(2)** (`lem:mates_bijection`): the diagonal of the square of
Hom-bijections is the right-mate map `α ↦ (G'Kε) ∘ (G'αG) ∘ (η'HG)`. -/
@[paper GL26 "lem:mates_bijection2" "for functors"]
theorem mates_hom_square_eq_mate (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) :
    (matesHomRight adj).symm (matesHomTop adj' α) = mate adj adj' α := by
  ext d
  rw [matesHomRight, matesHomTop, Adjunction.homEquiv_counit, Adjunction.homEquiv_unit]
  simp

/-- The counterclockwise composite of the square of **Lemma 7.2(1)** (left, then
bottom) is the mate map. -/
theorem matesHomBottom_matesHomLeft_symm (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) :
    matesHomBottom adj' ((matesHomLeft adj).symm α) = mate adj adj' α := by
  ext d
  rw [matesHomBottom, matesHomLeft, Adjunction.homEquiv_counit, Adjunction.homEquiv_unit]
  simp

/-- **Lemma 7.2(1)** (`lem:mates_bijection`, item 1).  The square of Hom-bijections
```
Hom(F'H, KF)  ──≅──>  Hom(H, G'KF)
     │≅                    │≅
Hom(F'HG, K)  ──≅──>  Hom(HG, G'K)
```
commutes.  Here `F'H = H ⋙ F'`, `KF = F ⋙ K`, `HG = G ⋙ H`,
`G'K = K ⋙ G'`.  Stated for the 2-category of categories. -/
@[paper GL26 "lem:mates_bijection1" "for functors"]
theorem mates_hom_square (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    matesHomBottom adj' ((matesHomLeft adj).symm α) =
      (matesHomRight adj).symm (matesHomTop adj' α) := by
  rw [matesHomBottom_matesHomLeft_symm, mates_hom_square_eq_mate]

/-! ### Characterizations of mates -/

/-- The counit square of `α` and `β` commutes if and only if `α` and `β` have the same image in the
corner `Hom(F'HG, K)` of the square of Hom-bijections (`mates_hom_square`). -/
theorem counitSquare_iff (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    CounitSquare adj adj' α β ↔ (matesHomLeft adj).symm α = (matesHomBottom adj').symm β := by
  rw [CounitSquare, matesHomLeft, matesHomBottom, Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit]
  constructor <;> intro h <;> ext d <;> have := congr_app h d <;> simpa using this

/-- The counit square at objects: the counit square of `α` and `β` commutes iff
`K(ε_d) ∘ α_{Gd} = ε'_{Kd} ∘ F'(β_d)` for every `d`. -/
theorem counitSquare_iff_app (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    CounitSquare adj adj' α β ↔ ∀ d, α.app (G.obj d) ≫ K.map (adj.counit.app d) =
      F'.map (β.app d) ≫ adj'.counit.app (K.obj d) := by
  rw [CounitSquare]
  constructor
  · intro h d
    simpa using congr_app h d
  · intro h
    ext d
    simpa using h d

/-- The unit square of `α` and `β` commutes if and only if `α` and `β` have the same image in the
corner `Hom(H, G'KF)` of the square of Hom-bijections (`mates_hom_square`). -/
theorem unitSquare_iff (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    UnitSquare adj adj' α β ↔ matesHomTop adj' α = matesHomRight adj β := by
  rw [UnitSquare, matesHomTop, matesHomRight, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit]
  constructor <;> intro h <;> ext c <;> have := congr_app h c <;> simpa using this

/-- The unit square at objects: the unit square of `α` and `β` commutes iff
`G'(α_c) ∘ η'_{Hc} = β_{Fc} ∘ H(η_c)` for every `c`. -/
theorem unitSquare_iff_app (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    UnitSquare adj adj' α β ↔ ∀ c, adj'.unit.app (H.obj c) ≫ G'.map (α.app c) =
      H.map (adj.unit.app c) ≫ β.app (F.obj c) := by
  rw [UnitSquare]
  constructor
  · intro h c
    simpa using congr_app h c
  · intro h
    ext c
    simpa using h c

/-- `β` is the right mate of `α` if and only if the counit square `Kε ∘ αG = ε'K ∘ F'β` commutes
([GL26, Lemma 7.4], (1) ⇔ (2)). -/
theorem mate_eq_iff_counitSquare (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    mate adj adj' α = β ↔ CounitSquare adj adj' α β := by
  rw [counitSquare_iff, ← matesHomBottom_matesHomLeft_symm, Equiv.eq_symm_apply]

/-- `β` is the right mate of `α` if and only if the unit square `G'α ∘ η'H = βF ∘ Hη` commutes
([GL26, Lemma 7.4], (1) ⇔ (3)). -/
theorem mate_eq_iff_unitSquare (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    mate adj adj' α = β ↔ UnitSquare adj adj' α β := by
  rw [unitSquare_iff, ← mates_hom_square_eq_mate, Equiv.symm_apply_eq]

/-- The unit square of `α` and `β` commutes if and only if, for all objects `c` and `d`, the
bijections `Hom(Fc, d) ≅ Hom(c, Gd)` and `Hom(F'Hc, Kd) ≅ Hom(Hc, G'Kd)` are compatible through `K`
and `α` on one side and `H` and `β` on the other ([GL26, Lemma 7.4], (3) ⇔ (4)). -/
theorem unitSquare_iff_homLadder (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    UnitSquare adj adj' α β ↔ HomLadder adj adj' α β := by
  rw [unitSquare_iff_app, homLadder_iff]
  constructor
  · intro h c d f
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, G'.map_comp,
      ← Category.assoc, h c, H.map_comp, Category.assoc, Category.assoc]
    congr 1
    exact (β.naturality f).symm
  · intro h c
    have hc := h c (F.obj c) (𝟙 _)
    simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id] at hc
    simpa using hc

/-- **Lemma 7.4** (`lem:morph_adj`).  For `α : F'H ⟶ KF` and `β : HG ⟶ G'K`
(Mathlib: `H ⋙ F' ⟶ F ⋙ K` and `G ⋙ H ⟶ K ⋙ G'`) the following are equivalent:
(1) `α` and `β` are mates; (2) the counit square commutes; (3) the unit square
commutes; (4) the ladder of Hom-sets commutes for all `c`, `d`.

Conditions (1) to (3) make sense in any 2-category, condition (4) in the 2-category of categories.

Source statement: Let $\alpha\colon F^\prime H\to KF$ and $\beta\colon HG\to G^\prime K$ be
$2$-morphisms. Then the following conditions are equivalent: (1) $\alpha$ and $\beta$ are mates. (2)
The following diagram commutes: [the counit square, condition (2) above] (3) The following diagram
commutes: [the unit square, condition (3) above] Moreover, if $\mathcal{T}$ is the $2$-category of
categories, then the previous conditions are also equivalent to (4) For all objects
$c\in\mathcal{C}$ and $d\in\mathcal{D}$, the following diagram commutes: [the ladder with rows
$\mathcal{D}(Fc,d)\cong\mathcal{C}(c,Gd)$, $\mathcal{D}^\prime(KFc,Kd)$ and
$\mathcal{C}^\prime(Hc,HGd)$, $\mathcal{D}^\prime(F^\prime Hc,Kd)\cong\mathcal{C}^\prime(Hc,G^\prime
Kd)$ and vertical maps $K$, $\alpha_c^\ast$ on the left, $H$, $\beta_{d,\ast}$ on the right] where
the top and bottom isomorphisms are respectively induced by $\eta$ and $\eta^\prime$ (equivalently,
the inverse isomorphisms are respectively induced by $\epsilon$ and $\epsilon^\prime$). -/
@[paper GL26 "lem:morph_adj" "(4)"]
theorem mate_eq_tfae (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    List.TFAE [mate adj adj' α = β, CounitSquare adj adj' α β,
      UnitSquare adj adj' α β, HomLadder adj adj' α β] := by
  tfae_have 1 ↔ 2 := mate_eq_iff_counitSquare adj adj' α β
  tfae_have 1 ↔ 3 := mate_eq_iff_unitSquare adj adj' α β
  tfae_have 3 ↔ 4 := unitSquare_iff_homLadder adj adj' α β
  tfae_finish

end MatesSquare

/-! ### Units and counits as mates of identities -/

section UnitCounit

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`), first half: `(id_F, η)` are mates
under the square with top `1_C`, bottom `F`, left `1_C ⊣ 1_C` and right `F ⊣ G`.
(`𝟭 C ⋙ 𝟭 C` and `𝟭 C` are identified by the unitor.) -/
@[paper GL26 "rem:unit_counit_is_mate" "for functors, unit"]
theorem unit_isMate (adj : F ⊣ G) :
    mate Adjunction.id adj (𝟙 (𝟭 C ⋙ F)) = (𝟭 C).leftUnitor.hom ≫ adj.unit := by
  ext c
  simp

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`), second half: `(ε, id_G)` are mates
under the square with top `G`, bottom `1_D`, left `1_D ⊣ 1_D` and right `F ⊣ G`.
(`𝟭 D ⋙ 𝟭 D` and `𝟭 D` are identified by the unitor.) -/
@[paper GL26 "rem:unit_counit_is_mate" "for functors, counit"]
theorem counit_isMate (adj : F ⊣ G) :
    mate Adjunction.id adj (adj.counit ≫ (𝟭 D).leftUnitor.inv) = 𝟙 (𝟭 D ⋙ G) := by
  ext d
  simp

end UnitCounit

/-! ### Taking mates twice -/

section ConjugatesTwice

variable {X' : Type u₁} {X : Type u₂} {Z' : Type u₃} {Z : Type u₄}
  [Category.{v₁} X'] [Category.{v₂} X] [Category.{v₃} Z'] [Category.{v₄} Z]
  {q'Lower : X' ⥤ X} {p'Lower : X' ⥤ Z'} {pLower : X ⥤ Z} {qLower : Z' ⥤ Z}
  {q'Upper : X ⥤ X'} {p'Upper : Z' ⥤ X'} {pUpper : Z ⥤ X} {qUpper : Z ⥤ Z'}

/-- The conjugate with respect to composite adjunctions is the composite of the four Hom-bijections
of the adjunctions: transpose along
`p'^* ⊣ p'_*`, `q^* ⊣ q_*`, `p^* ⊣ p_*` and `q'^* ⊣ q'_*`, in this order. -/
theorem conjugateEquiv_comp_eq_matesHom (adjp : pUpper ⊣ pLower) (adjp' : p'Upper ⊣ p'Lower)
    (adjq : qUpper ⊣ qLower) (adjq' : q'Upper ⊣ q'Lower)
    (α : qUpper ⋙ p'Upper ⟶ pUpper ⋙ q'Upper) :
    conjugateEquiv (adjp.comp adjq') (adjq.comp adjp') α =
      (matesHomRight (H := pLower) (K := p'Lower) adjq').symm
        ((matesHomRight (H := 𝟭 Z) (K := q'Upper ⋙ p'Lower) adjp).symm
          (matesHomTop (H := 𝟭 Z) (F := pUpper) (K := q'Upper ⋙ p'Lower) adjq
            (matesHomTop (H := qUpper) (F := pUpper) (K := q'Upper) adjp' α))) := by
  ext x
  simp [matesHomRight_symm_app, matesHomTop_app]

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`).  For a square of
functors `q'_* : X' ⥤ X`, `p'_* : X' ⥤ Z'`, `p_* : X ⥤ Z`, `q_* : Z' ⥤ Z` with left
adjoints `u^* ⊣ u_*`, taking the right conjugate of a 2-cell `p'^* q^* ⟶ q'^* p^*`
(Mathlib: `q^* ⋙ p'^* ⟶ p^* ⋙ q'^*`) with respect to the composite adjunctions
`p'^* q^* ⊣ q_* p'_*` and `q'^* p^* ⊣ p_* q'_*` equals taking first the right mate
with respect to `p'^* ⊣ p'_*`, `p^* ⊣ p_*`, and then the right mate with respect to
`q^* ⊣ q_*`, `q'^* ⊣ q'_*`.

Here the three bijections are given as `Equiv`s and their equality is the
commutativity of the triangle.  Stated for the 2-category of categories.  Both sides are
composites of the four Hom-bijections; they differ in the order of those for `p^* ⊣ p_*` and
`q^* ⊣ q_*`, which commute (`mates_hom_square`). -/
@[paper GL26 "lem:taking_conjugates_is_taking_mates_twice" "for functors"]
theorem mateEquiv_trans_mateEquiv (adjp : pUpper ⊣ pLower) (adjp' : p'Upper ⊣ p'Lower)
    (adjq : qUpper ⊣ qLower) (adjq' : q'Upper ⊣ q'Lower) :
    (mateEquiv (G := qUpper) (H := q'Upper) adjp adjp').trans
        (mateEquiv (G := pLower) (H := p'Lower) adjq' adjq) =
      conjugateEquiv (adjp.comp adjq') (adjq.comp adjp') := by
  ext α : 1
  have h := mates_hom_square (H := 𝟭 Z) (K := q'Upper ⋙ p'Lower) adjp adjq
    (matesHomTop (H := qUpper) (F := pUpper) (K := q'Upper) adjp' α)
  rw [conjugateEquiv_comp_eq_matesHom, ← h, Equiv.trans_apply]
  rw [← mate_eq_mateEquiv, ← mate_eq_mateEquiv,
    ← mates_hom_square_eq_mate adjq' adjq, ← mates_hom_square_eq_mate adjp adjp']
  rfl

end ConjugatesTwice

/-! ### Conjugates of composites -/

section ConjugatesFunctorial

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {F F' F'' : C ⥤ D} {G G' G'' : D ⥤ C}

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula: if
`(α : F' ⟶ F, β : G ⟶ G')` and `(α' : F'' ⟶ F', β' : G' ⟶ G'')` are pairs of
conjugates, then so is `(α ∘ α', β' ∘ β)` (Mathlib: `(α' ≫ α, β ≫ β')`).
This is Mathlib's `conjugateEquiv_comp`, which Mathlib deduces from `mateEquiv_vcomp`, the
compatibility of mates with horizontal pasting; the first formula, that identities are conjugate, is
Mathlib's `conjugateEquiv_id`. -/
@[paper GL26 "lem:conjugates_are_functorial" "for functors, composition"]
theorem conjugateEquiv_comp_of_eq (adj : F ⊣ G) (adj' : F' ⊣ G') (adj'' : F'' ⊣ G'')
    {α : F' ⟶ F} {β : G ⟶ G'} {α' : F'' ⟶ F'} {β' : G' ⟶ G''}
    (h : conjugateEquiv adj adj' α = β) (h' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' := by
  rw [← h, ← h', conjugateEquiv_comp]

end ConjugatesFunctorial

/-! ### Mates and conjugates of isomorphisms -/

section MatesOfIsomorphisms

section Conjugacy

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {F F' : C ⥤ D} {G G' : D ⥤ C}

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos`) for functors: a 2-morphism
`α : F' ⟶ F` is an isomorphism if and only if its conjugate `G ⟶ G'` is.  This is the
functoriality of conjugacy: Mathlib's
`conjugateEquiv_iso` and `conjugateEquiv_of_iso`, both from `conjugateEquiv_comp` and
`conjugateEquiv_id`. -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos1" "for functors"]
theorem isIso_conjugateEquiv_iff (adj : F ⊣ G) (adj' : F' ⊣ G') (α : F' ⟶ F) :
    IsIso (conjugateEquiv adj adj' α) ↔ IsIso α :=
  ⟨fun _ ↦ conjugateEquiv_of_iso adj adj' α, fun _ ↦ inferInstance⟩

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos`) for functors, the formula
`\overline{α⁻¹} = \overline{α}⁻¹`: the conjugate of the inverse of an isomorphism is the inverse
of its conjugate (Mathlib's `conjugateEquiv_comm`, from `conjugateEquiv_comp` and
`conjugateEquiv_id`). -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos1" "for functors, inverse"]
theorem conjugateEquiv_inv_eq_inv (adj : F ⊣ G) (adj' : F' ⊣ G') (α : F' ⟶ F) [IsIso α] :
    conjugateEquiv adj' adj (inv α) = inv (conjugateEquiv adj adj' α) :=
  IsIso.eq_inv_of_hom_inv_id (conjugateEquiv_comm adj adj' (IsIso.inv_hom_id α))

end Conjugacy

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-- **Lemma 7.11(3)** (`lem:when_mate_correspondence_preserves_isos`) for functors: if `H` and
`K` are equivalences, then `α : F'H ⟶ KF` is an isomorphism if and only if its right mate
`HG ⟶ G'K` is.  `H` and `K` have left adjoint quasi-inverses; since taking mates twice is taking
conjugates (`mateEquiv_trans_mateEquiv`), for the square of right adjoints `G`, `K`, `H`, `G'`, the
right mate of `α` is the conjugate of the left mate `α₀ : F'K⁻¹ ⟶ H⁻¹F` of `α` with respect to
the two adjoint equivalences; conjugation preserves and reflects isomorphisms by (1), and so does
`α₀ ↦ α` by (2) (`isIso_mate_iff`). -/
@[paper GL26 "lem:when_mate_correspondence_preserves_isos3" "for functors"]
theorem isIso_mate_iff_of_isEquivalence (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K)
    [H.IsEquivalence] [K.IsEquivalence] : IsIso (mate adj adj' α) ↔ IsIso α := by
  -- `H` and `K` have left adjoint quasi-inverses
  let adjH : H.inv ⊣ H := H.asEquivalence.symm.toAdjunction
  let adjK : K.inv ⊣ K := K.asEquivalence.symm.toAdjunction
  -- `α` is the right mate of some `α₀` with respect to them
  obtain ⟨α₀, rfl⟩ := (mateEquiv adjH adjK).surjective α
  -- taking mates twice: the right mate of `α` is the conjugate of `α₀`
  have h : mate adj adj' (mateEquiv adjH adjK α₀) =
      conjugateEquiv (adjH.comp adj) (adj'.comp adjK) α₀ := by
    rw [mate_eq_mateEquiv]
    exact DFunLike.congr_fun (mateEquiv_trans_mateEquiv adjH adjK adj' adj) α₀
  rw [h, isIso_conjugateEquiv_iff, ← mate_eq_mateEquiv, isIso_mate_iff]

end MatesOfIsomorphisms

end DCAG.CategoricalPreliminaries
