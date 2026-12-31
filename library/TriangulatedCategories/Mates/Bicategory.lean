/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Preliminaries.Categories.Bicategory.AdjunctionHomEquiv
public import TriangulatedCategories.Defs
public import TriangulatedCategories.Mates.Calculus
public import TriangulatedCategories.TwoCategory.Triangulated
import TriangulatedCategories.Basic

/-!
# The calculus of mates in a 2-category

Let `F ⊣ G` (unit `η`, counit `ε`) and `F' ⊣ G'` (unit `η'`, counit `ε'`) be adjunctions in a
2-category `𝒯`, and `H`, `K` 1-morphisms from the source of `F` to that of `F'` and from the target
of `F` to that of `F'` ([GL26, Setup 7.1]).  The 2-morphisms `α : F'H ⟶ KF` correspond to the
2-morphisms `β : HG ⟶ G'K`: `β` is the *right mate* of `α`, and `α` the *left mate* of `β`.  If `H`
and `K` are identities, `α` and `β` are *conjugate*.  This file has the calculus of mates
([GL26, §7.1]) for an arbitrary bicategory and for the 2-category `𝒯 = Triang` of triangulated
categories (`library/TriangulatedCategories/TwoCategory/Triangulated.lean`).

Other files have adjoint equivalences and mates of isomorphisms
(`library/TriangulatedCategories/Mates/AdjointEquivalenceBicategory.lean`), the mate bijection as an
isomorphism of double categories (`library/TriangulatedCategories/Mates/Double.lean`), and the
statements for functors between categories in arbitrary universes
(`library/TriangulatedCategories/Mates/Calculus.lean`).

## Main definitions

* `DCAG.CategoricalPreliminaries.Bicategorical.CounitSquare`,
  `DCAG.CategoricalPreliminaries.Bicategorical.UnitSquare`: the squares `Kε ∘ αG = ε'K ∘ F'β` and
  `G'α ∘ η'H = βF ∘ Hη` commute (defined in `library/TriangulatedCategories/Defs.lean`).

The bijections `α ↦ β` for mates and for conjugates are Mathlib's `Bicategory.mateEquiv` and
`Bicategory.conjugateEquiv` ([GL26, Lemma 7.2 (2), Definition 7.3]), with the formulas
`Bicategory.mateEquiv_apply'` and `Bicategory.mateEquiv_symm_apply'`.

## Main results

* `DCAG.CategoricalPreliminaries.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂`:
  the square of the four bijections between `Hom(F'H, KF)`, `Hom(H, G'KF)`, `Hom(F'HG, K)` and
  `Hom(HG, G'K)` given by the two adjunctions commutes ([GL26, Lemma 7.2 (1)]); its diagonal is the
  mate bijection by Mathlib's `Bicategory.mateEquiv_apply`.
* `DCAG.CategoricalPreliminaries.Bicategorical.leftInverse_rightInverse_mateEquiv`: the formulas for
  the right and the left mate are inverse to each other ([GL26, Lemma 7.2 (2)]).
* `DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_tfae`: `α` and `β` are mates if and only
  if the counit square commutes, if and only if the unit square commutes ([GL26, Lemma 7.4]).  For
  `𝒯 = Cat` there is a fourth condition, on Hom-sets
  (`DCAG.CategoricalPreliminaries.mate_eq_tfae`).
* `DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_id_eq_unit`,
  `DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_counit_eq_id`: the unit of `F ⊣ G` is the
  right mate of the identity of `F`, and the counit is the left mate of the identity of `G`
  ([GL26, Remark 7.5 (1)]).
* `DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_trans_mateEquiv`: for a square whose four
  sides are right adjoints, the conjugate for the composite adjunctions is the mate of the mate
  ([GL26, Lemma 7.6]).
* `Bicategory.conjugateEquiv_id`,
  `DCAG.CategoricalPreliminaries.Bicategorical.conjugateEquiv_comp_of_eq`: conjugation sends
  identities to identities and reverses composition ([GL26, Lemma 7.9]).
* `DCAG.CategoricalPreliminaries.Triang.mateEquiv_τ`,
  `DCAG.CategoricalPreliminaries.Triang.conjugateEquiv_τ`: mates and conjugates in `Triang`
  are computed in `Cat`; in particular the mate of a trinatural transformation with respect to
  triadjunctions is trinatural.  `DCAG.CategoricalPreliminaries.Triang.mateEquiv_eq_tfae`,
  `DCAG.CategoricalPreliminaries.Triang.mateEquiv_trans_mateEquiv`,
  `DCAG.CategoricalPreliminaries.Triang.conjugateEquiv_comp_of_eq`: the last statements for
  `𝒯 = Triang`.

## Implementation notes

* A 2-category is rendered by a Mathlib bicategory; strict 2-categories are a special case.
  Mathlib composes 1-morphisms diagrammatically: with `l₁ = F ⊣ r₁ = G`, `l₂ = F' ⊣ r₂ = G'`,
  `g = H` and `h = K`, the 2-morphism `α : F'H ⟶ KF` is `α : g ≫ l₂ ⟶ l₁ ≫ h` and
  `β : HG ⟶ G'K` is `β : r₁ ≫ g ⟶ h ≫ r₂`.  Associators and unitors, identities in a strict
  2-category, are inserted with Mathlib's `⊗≫`.
* Mathlib's `Bicategory.mateEquiv` is defined as the composite `Hom(F'H, KF) ≅ Hom(H, G'KF)`,
  `Hom(H, G'KF) ≅ Hom(HG, G'K)` of two bijections of the square (`Adjunction.homEquiv₂`,
  `Adjunction.homEquiv₁`).
* Mathlib proves `Bicategory.conjugateEquiv_comp` from `Bicategory.mateEquiv_vcomp`, the
  compatibility of mates with the horizontal pasting of squares, which is
  `DCAG.CategoricalPreliminaries.mateEquiv_sqHComp` for the double categories of adjunctions.

## References

* E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* G. M. Kelly, R. Street, *Review of the elements of 2-categories* (1974)

## Tags

mate, conjugate, adjunction, bicategory
-/

public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Bicategory

universe w v u

namespace Bicategorical

variable {B : Type u} [Bicategory.{w, v} B]

/-! ### The square of Hom-bijections and the mate bijection -/

section MatesBijection

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.2(1)** (`lem:mates_bijection1`) in a bicategory.  For adjunctions `l₁ ⊣ r₁` (GL26's
`F ⊣ G`) and `l₂ ⊣ r₂` (`F' ⊣ G'`) and 1-morphisms `g` (`H`), `h` (`K`), the square of bijections
```
Hom(F'H, KF)  ──≅──>  Hom(H, G'KF)
     │≅                    │≅
Hom(F'HG, K)  ──≅──>  Hom(HG, G'K)
```
commutes.  The horizontal bijections are `adj₂.homEquiv₂` and the vertical ones `adj₁.homEquiv₁`;
the left-hand side is the left-bottom composite, the right-hand side the top-right composite.  Both
send `α` to `(G'Kε) ∘ (G'αG) ∘ (η'HG)`, by the functoriality of whiskering.

Source statement: Assume \Cref{setup:mates}. […] The following diagram commutes: [the square of the
bijections $\operatorname{Hom}(F^\prime H,KF)\cong\operatorname{Hom}(H,G^\prime
KF)\cong\operatorname{Hom}(HG,G^\prime K)$ and $\operatorname{Hom}(F^\prime
H,KF)\cong\operatorname{Hom}(F^\prime HG,K)\cong\operatorname{Hom}(HG,G^\prime K)$] where the
bijections are given by \cite[Proposition 4.3.7, Remark 4.3.9]{Riehl:26}. -/
@[paper GL26 "lem:mates_bijection1"]
theorem homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂ (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    adj₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ adj₁.homEquiv₁ α) =
      adj₁.homEquiv₁ (adj₂.homEquiv₂ α ≫ (α_ l₁ h r₂).hom) := by
  rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply,
    Adjunction.homEquiv₁_apply]
  bicategory

/-- **Lemma 7.2(2)** (`lem:mates_bijection2`) in a bicategory: the maps
`α ↦ (G'Kε) ∘ (G'αG) ∘ (η'HG)` and `β ↦ (ε'KF) ∘ (F'βF) ∘ (F'Hη)` are inverse to each other; they
are Mathlib's bijection `Bicategory.mateEquiv` and its inverse (`Bicategory.mateEquiv_apply'`,
`Bicategory.mateEquiv_symm_apply'`).  Here `F ⊣ G` is `l₁ ⊣ r₁`, `F' ⊣ G'` is `l₂ ⊣ r₂`, `H` is `g`
and `K` is `h`, and `⊗≫` is composition up to associators and unitors.

Source statement: Assume \Cref{setup:mates}. […] There is a canonical bijection $\{
\textrm{$2$-morphisms } \alpha\colon F^\prime H\to KF \} \cong \{ \textrm{$2$-morphisms }
\beta\colon HG\to G^\prime K \}$ given by the mutually inverse maps $\alpha \mapsto
\overline{\alpha} =(G^\prime K\epsilon) \circ (G^\prime\alpha G) \circ (\eta^\prime HG)$,
$(\epsilon^\prime KF)\circ(F^\prime\beta F)\circ(F^\prime H\eta) =\overline{\beta} \mapsfrom\beta$
-/
@[paper GL26 "lem:mates_bijection2"]
theorem leftInverse_rightInverse_mateEquiv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) :
    let mate : (g ≫ l₂ ⟶ l₁ ≫ h) → (r₁ ≫ g ⟶ h ≫ r₂) := fun α ↦
      𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫ adj₁.counit ▷ h ▷ r₂ ⊗≫ 𝟙 _
    let mate' : (r₁ ≫ g ⟶ h ≫ r₂) → (g ≫ l₂ ⟶ l₁ ≫ h) := fun β ↦
      𝟙 _ ⊗≫ adj₁.unit ▷ g ▷ l₂ ⊗≫ l₁ ◁ β ▷ l₂ ⊗≫ l₁ ◁ h ◁ adj₂.counit ⊗≫ 𝟙 _
    Function.LeftInverse mate' mate ∧ Function.RightInverse mate' mate ∧
      ⇑(mateEquiv adj₁ adj₂) = mate ∧ ⇑(mateEquiv adj₁ adj₂).symm = mate' := by
  intro mate mate'
  have h₁ : ⇑(mateEquiv adj₁ adj₂) = mate := funext fun α ↦ mateEquiv_apply' adj₁ adj₂ α
  have h₂ : ⇑(mateEquiv adj₁ adj₂).symm = mate' := funext fun β ↦ mateEquiv_symm_apply' adj₁ adj₂ β
  rw [← h₁, ← h₂]
  exact ⟨(mateEquiv adj₁ adj₂).left_inv, (mateEquiv adj₁ adj₂).right_inv, rfl, rfl⟩

end MatesBijection

/-! ### Mates, conjugates, and the conjugate of an identity

Mates and conjugates ([GL26, Definition 7.3]) are Mathlib's bijections `Bicategory.mateEquiv` and
`Bicategory.conjugateEquiv`, and that the conjugate of an identity is an identity (the first formula
of [GL26, Lemma 7.9]) is Mathlib's `Bicategory.conjugateEquiv_id`.  They carry the tags. -/

attribute [paper GL26 "def:mates" "(1)"] CategoryTheory.Bicategory.mateEquiv
attribute [paper GL26 "def:mates" "(2)"] CategoryTheory.Bicategory.conjugateEquiv
attribute [paper GL26 "lem:conjugates_are_functorial" "(identity)"]
  CategoryTheory.Bicategory.conjugateEquiv_id

/-! ### Characterizations of mates by the counit and the unit square -/

section MorphAdj

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- In a bicategory, `β` is the right mate of `α` if and only if the unit square
`G'α ∘ η'H = βF ∘ Hη` commutes ([GL26, Lemma 7.4], (1) ⇔ (3)). -/
theorem mateEquiv_eq_iff_unitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂) :
    mateEquiv adj₁ adj₂ α = β ↔ UnitSquare adj₁ adj₂ α β := by
  have e₁ : 𝟙 g ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
      adj₂.homEquiv₂ α ≫ (α_ _ _ _).hom := by
    rw [Adjunction.homEquiv₂_apply]; bicategory
  have e₂ : 𝟙 g ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
      adj₁.homEquiv₁.symm β := by
    rw [Adjunction.homEquiv₁_symm_apply]; bicategory
  rw [unitSquare_iff, e₁, e₂, mateEquiv_eq_iff, eq_comm]

/-- In a bicategory, `β` is the right mate of `α` if and only if the counit square
`Kε ∘ αG = ε'K ∘ F'β` commutes ([GL26, Lemma 7.4], (1) ⇔ (2)). -/
theorem mateEquiv_eq_iff_counitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂) :
    mateEquiv adj₁ adj₂ α = β ↔ CounitSquare adj₁ adj₂ α β := by
  have e₁ : β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 h = adj₂.homEquiv₂.symm β := by
    rw [Adjunction.homEquiv₂_symm_apply]; bicategory
  have e₂ : 𝟙 _ ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 h =
      (α_ _ _ _).hom ≫ adj₁.homEquiv₁ α := by
    rw [Adjunction.homEquiv₁_apply]; bicategory
  have e₃ : adj₂.homEquiv₂ ((α_ _ _ _).hom ≫ adj₁.homEquiv₁ α) = mateEquiv adj₁ adj₂ α := by
    rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply, mateEquiv_apply']
    bicategory
  rw [counitSquare_iff, e₁, e₂, Equiv.symm_apply_eq, e₃, eq_comm]

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in an arbitrary bicategory `𝒯`.  For
adjunctions `l₁ ⊣ r₁` (GL26's `F ⊣ G`) and `l₂ ⊣ r₂` (`F' ⊣ G'`), 1-morphisms `g` (`H`) and `h`
(`K`), and 2-morphisms `α : g ≫ l₂ ⟶ l₁ ≫ h` (`F'H ⟶ KF`) and `β : r₁ ≫ g ⟶ h ≫ r₂` (`HG ⟶ G'K`),
the following are equivalent: (1) `α` and `β` are mates (Mathlib's `mateEquiv`); (2) the counit
square commutes; (3) the unit square commutes.

Source statement: Let $\alpha\colon F^\prime H\to KF$ and $\beta\colon HG\to G^\prime K$ be
$2$-morphisms. Then the following conditions are equivalent: (1) $\alpha$ and $\beta$ are mates. (2)
The following diagram commutes: [the square $K\epsilon\circ\alpha G=\epsilon^\prime K\circ
F^\prime\beta$ of $2$-morphisms $F^\prime HG\to K$] (3) The following diagram commutes: [the square
$G^\prime\alpha\circ\eta^\prime H=\beta F\circ H\eta$ of $2$-morphisms $H\to G^\prime KF$] […]

The omitted part is condition (4), for the $2$-category of categories; it is in
`DCAG.CategoricalPreliminaries.mate_eq_tfae`. -/
@[paper GL26 "lem:morph_adj" "(1)-(3)"]
theorem mateEquiv_eq_tfae (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, CounitSquare adj₁ adj₂ α β,
      UnitSquare adj₁ adj₂ α β] := by
  tfae_have 1 ↔ 2 := mateEquiv_eq_iff_counitSquare adj₁ adj₂ α β
  tfae_have 1 ↔ 3 := mateEquiv_eq_iff_unitSquare adj₁ adj₂ α β
  tfae_finish

end MorphAdj

/-! ### Units and counits as mates of identities -/

section UnitCounit

variable {c d : B} {l : c ⟶ d} {r : d ⟶ c}

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`) in a bicategory, first half: the unit of an
adjunction `l ⊣ r` (`F ⊣ G` in the source) is the right mate of the identity of `l`, under the
square with top `1`, bottom `l`, left `1 ⊣ 1` and right `l ⊣ r`.  (`𝟙 c ≫ 𝟙 c` and `𝟙 c` are
identified by the unitor.)

Source statement: The unit of an adjunction is the right mate of the identity transformation of the
left adjoint (dually, the analogous is true for the counit by swapping `left' and `right'). More
precisely: Let $(F,G,\eta,\epsilon)$ be an adjunction. Then the two pairs
$(\operatorname{id}_F,\eta)$ and $(\epsilon,\operatorname{id}_G)$ are mates respectively under the
diagrams [the square with top $1_{\mathcal{C}}$, bottom $F$, left $1_{\mathcal{C}}\dashv
1_{\mathcal{C}}$ and right $F\dashv G$, and the square with top $G$, bottom $1_\mathcal{D}$, left
$1_\mathcal{D}\dashv 1_\mathcal{D}$ and right $F\dashv G$] -/
@[paper GL26 "rem:unit_counit_is_mate" "(unit)"]
theorem mateEquiv_id_eq_unit (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id c) adj (𝟙 (𝟙 c ≫ l)) = (λ_ (𝟙 c)).hom ≫ adj.unit := by
  have hc : (Bicategory.Adjunction.id c).counit = (ρ_ (𝟙 c)).hom := rfl
  rw [mateEquiv_apply', hc]
  bicategory

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`) in a bicategory, second half: the counit of
`l ⊣ r` is the left mate of the identity of `r`, under the square with top `r`, bottom `1`,
left `1 ⊣ 1` and right `l ⊣ r`.  (`𝟙 d ≫ 𝟙 d` and `𝟙 d` are identified by the unitor.)

Source statement: The unit of an adjunction is the right mate of the identity transformation of the
left adjoint (dually, the analogous is true for the counit by swapping `left' and `right'). More
precisely: Let $(F,G,\eta,\epsilon)$ be an adjunction. Then the two pairs
$(\operatorname{id}_F,\eta)$ and $(\epsilon,\operatorname{id}_G)$ are mates respectively under the
diagrams [the square with top $1_{\mathcal{C}}$, bottom $F$, left $1_{\mathcal{C}}\dashv
1_{\mathcal{C}}$ and right $F\dashv G$, and the square with top $G$, bottom $1_\mathcal{D}$, left
$1_\mathcal{D}\dashv 1_\mathcal{D}$ and right $F\dashv G$] -/
@[paper GL26 "rem:unit_counit_is_mate" "(counit)"]
theorem mateEquiv_counit_eq_id (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id d) adj (adj.counit ≫ (λ_ (𝟙 d)).inv) = 𝟙 (𝟙 d ≫ r) := by
  have hc : (Bicategory.Adjunction.id d).counit = (ρ_ (𝟙 d)).hom := rfl
  rw [mateEquiv_apply', hc]
  calc _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

end UnitCounit

/-! ### Taking mates twice -/

section ConjugatesTwice

variable {a b c d : B} {f₁ : a ⟶ c} {u₁ : c ⟶ a} {f₂ : b ⟶ d} {u₂ : d ⟶ b}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- For `p^* ⊣ p_*` (`l₁ ⊣ r₁`) and `q^* ⊣ q_*` (`f₁ ⊣ u₁`), the two ways from `Hom(q^*, k p^*)` to
`Hom(p_*, q_* k)`, by one adjunction and then the other, agree.  It is
`homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂` with an identity as upper side. -/
private theorem homEquiv₂_homEquiv₁ (adj₁ : l₁ ⊣ r₁) (adj₃ : f₁ ⊣ u₁) {k : b ⟶ c}
    (A : f₁ ⟶ l₁ ≫ k) :
    adj₃.homEquiv₂ (adj₁.homEquiv₁ A) =
      (ρ_ r₁).inv ≫ adj₁.homEquiv₁ (adj₃.homEquiv₂ ((λ_ f₁).hom ≫ A) ≫ (α_ l₁ k u₁).hom) := by
  rw [← homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂, Adjunction.homEquiv₁_comp,
    ← Adjunction.homEquiv₂_whiskerRight_comp]
  simp

/-- The conjugate with respect to composite adjunctions is the composite of the four Hom-bijections
of the adjunctions: transpose along `l₂ ⊣ r₂`, `f₁ ⊣ u₁`, `l₁ ⊣ r₁` and `f₂ ⊣ u₂`, in this order. -/
theorem conjugateEquiv_comp_eq (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁)
    (adj₄ : f₂ ⊣ u₂) (α : f₁ ≫ l₂ ⟶ l₁ ≫ f₂) :
    conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) α =
      adj₄.homEquiv₁ ((ρ_ r₁).inv ≫ adj₁.homEquiv₁ (adj₃.homEquiv₂ ((λ_ f₁).hom ≫
        adj₂.homEquiv₂ α ≫ (α_ l₁ f₂ r₂).hom) ≫ (α_ l₁ (f₂ ≫ r₂) u₁).hom) ≫
          (α_ f₂ r₂ u₁).hom) := by
  have h₂ : adj₂.homEquiv₂ ((α_ (𝟙 a) f₁ l₂).hom ≫ (λ_ (f₁ ≫ l₂)).hom ≫ α ≫
      (ρ_ (l₁ ≫ f₂)).inv) = ((λ_ f₁).hom ≫ adj₂.homEquiv₂ α) ≫ (ρ_ (l₁ ≫ f₂)).inv ▷ r₂ := by
    rw [Category.assoc, ← Adjunction.homEquiv₂_comp, ← Adjunction.homEquiv₂_whiskerRight_comp]
    simp
  have h₁ (X : 𝟙 a ⟶ ((l₁ ≫ f₂) ≫ r₂) ≫ u₁) :
      (((X ≫ (ρ_ (l₁ ≫ f₂)).inv ▷ r₂ ▷ u₁) ≫ (α_ ((l₁ ≫ f₂) ≫ 𝟙 d) r₂ u₁).hom) ≫
        (α_ (l₁ ≫ f₂) (𝟙 d) (r₂ ≫ u₁)).hom) ≫ (α_ l₁ f₂ (𝟙 d ≫ r₂ ≫ u₁)).hom =
      ((X ≫ (α_ l₁ f₂ r₂).hom ▷ u₁) ≫ (α_ l₁ (f₂ ≫ r₂) u₁).hom) ≫
        l₁ ◁ ((α_ f₂ r₂ u₁).hom ≫ f₂ ◁ (λ_ (r₂ ≫ u₁)).inv) := by
    simp only [Category.assoc]
    congr 1
    bicategory
  rw [Bicategory.conjugateEquiv_apply, Bicategory.mateEquiv_apply, Adjunction.comp_homEquiv₁,
    Adjunction.comp_homEquiv₂, h₂, Adjunction.homEquiv₂_comp, h₁,
    Adjunction.homEquiv₁_comp_whiskerLeft, ← Category.assoc _ (α_ f₂ r₂ u₁).hom,
    Adjunction.homEquiv₁_comp_whiskerLeft]
  simp [Adjunction.homEquiv₁_comp, Adjunction.homEquiv₂_comp]

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`) in an arbitrary bicategory `𝒯`.
For a square of 1-morphisms all of whose sides are right adjoints (`q'_* = u₂`, `p'_* = r₂`,
`p_* = r₁`, `q_* = u₁`, with left adjoints `f₂`, `l₂`, `l₁`, `f₁`), taking the conjugate with
respect to the composite adjunctions equals taking first the mate with respect to `l₁ ⊣ r₁`,
`l₂ ⊣ r₂` and then the mate with respect to `f₂ ⊣ u₂`, `f₁ ⊣ u₁`: the triangle of bijections
commutes.  Both are composites of the four Hom-bijections of the adjunctions; they differ in the
order of those for `l₁ ⊣ r₁` and `f₁ ⊣ u₁`, which commute.

Source statement: Suppose we have a $2$-category $\mathcal{T}$ and a diagram [the square
$q^\prime_\ast\colon X^\prime\to X$, $p^\prime_\ast\colon X^\prime\to Z^\prime$, $p_\ast\colon X\to
Z$, $q_\ast\colon Z^\prime\to Z$] of $1$-morphisms in $\mathcal{T}$, not necessarily commutative.
Assume $u_\ast$ as a left adjoint $u^\ast$, for $u\in\{p,p^\prime,q,q^\prime\}$. Then we have a
commutative diagram of bijections: [the triangle of the bijection "conjugates"
$\operatorname{Hom}((p^\prime)^\ast q^\ast,(q^\prime)^\ast
p^\ast)\leftrightarrow\operatorname{Hom}(p_\ast q_\ast^\prime,q_\ast p_\ast^\prime)$ and the two
bijections of both sides with $\operatorname{Hom}(q^\ast p_\ast,p_\ast^\prime (q^\prime)^\ast)$,
"mates w.r.t. $(p^\prime)^\ast\dashv p^\prime_\ast$, $p^\ast\dashv p_\ast$" and "mates w.r.t.
$q^\ast\dashv q_\ast$, $(q^\prime)^\ast\dashv q_\ast^\prime$"] -/
@[paper GL26 "lem:taking_conjugates_is_taking_mates_twice"]
theorem mateEquiv_trans_mateEquiv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁)
    (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) := by
  ext α : 1
  rw [conjugateEquiv_comp_eq, Equiv.trans_apply, Bicategory.mateEquiv_apply,
    Bicategory.mateEquiv_apply, homEquiv₂_homEquiv₁, Category.assoc]

end ConjugatesTwice

/-! ### Conjugates of composites -/

section ConjugatesFunctorial

variable {c d : B} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula, in an arbitrary bicategory: if
`(α : l' ⟶ l, β : r ⟶ r')` and `(α' : l'' ⟶ l', β' : r' ⟶ r'')` are pairs of conjugates, then so is
`(α' ≫ α, β ≫ β')`, that is, `(α ∘ α', β' ∘ β)`.  This is Mathlib's
`Bicategory.conjugateEquiv_comp`; the first formula, that `(1, 1)` are conjugates, is Mathlib's
`Bicategory.conjugateEquiv_id`.

Source statement: With the notation of \Cref{lem:mates_bijection}: For conjugates, the formulas
$\overline{\operatorname{id}}=\operatorname{id}$ and
$\overline{\alpha\circ\alpha^\prime}=\overline{\alpha^\prime}\circ\overline{\alpha}$ hold.
Explicitly, the second one means that if $\begin{gathered} (\alpha\colon F^\prime\to F, \beta\colon
G\to G^\prime),\\ (\alpha^\prime\colon F^{\prime\prime}\to F^\prime, \beta^\prime\colon G^\prime\to
G^{\prime\prime}), \end{gathered}$ are pairs of conjugates, then so is
$(\alpha\circ\alpha^\prime\colon F^{\prime\prime}\to F,\beta^\prime\circ\beta\colon G\to
G^{\prime\prime})$. -/
@[paper GL26 "lem:conjugates_are_functorial" "(composition)"]
theorem conjugateEquiv_comp_of_eq (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' := by
  rw [← hα, ← hα', Bicategory.conjugateEquiv_comp]

end ConjugatesFunctorial

end Bicategorical

/-! ### Mates in `Triang` -/

namespace Triang

section MorphAdj

variable {c d e f : TriangCat.{v, u}} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
  {l₂ : e ⟶ f} {r₂ : f ⟶ e}

/-- Mates in `Triang` are computed in `Cat`: the underlying natural transformation of the mate
of `α` with respect to triadjunctions is the mate (`DCAG.CategoricalPreliminaries.mate`) of
the underlying natural transformation with respect to the underlying adjunctions.  So the mate of a
trinatural transformation is trinatural. -/
theorem mateEquiv_τ (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    (mateEquiv adj₁ adj₂ α).τ =
      mate (Adjunction.toCat adj₁) (Adjunction.toCat adj₂) α.τ := by
  ext x
  simp [mateEquiv_apply', bicategoricalComp]

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in `𝒯 = Triang`, for triadjunctions
`l₁ ⊣ r₁`, `l₂ ⊣ r₂` and trinatural `α : g ≫ l₂ ⟶ l₁ ≫ h`, `β : r₁ ≫ g ⟶ h ≫ r₂`. -/
@[paper GL26 "lem:morph_adj" "in Triang"]
theorem mateEquiv_eq_tfae (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, Bicategorical.CounitSquare adj₁ adj₂ α β,
      Bicategorical.UnitSquare adj₁ adj₂ α β] :=
  Bicategorical.mateEquiv_eq_tfae adj₁ adj₂ α β

end MorphAdj

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`) in `𝒯 = Triang`: for a square of
triangulated functors whose sides are the right adjoints of triadjunctions, the conjugate with
respect to the composite adjunctions is the mate of the mate. -/
@[paper GL26 "lem:taking_conjugates_is_taking_mates_twice" "in Triang"]
theorem mateEquiv_trans_mateEquiv {a b c d : TriangCat.{v, u}} {f₁ : a ⟶ c} {u₁ : c ⟶ a}
    {f₂ : b ⟶ d} {u₂ : d ⟶ b} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁) (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) :=
  Bicategorical.mateEquiv_trans_mateEquiv adj₁ adj₂ adj₃ adj₄

section ConjugatesFunctorial

variable {c d : TriangCat.{v, u}} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- Conjugates in `Triang` are computed in `Cat` (Mathlib's `conjugateEquiv` of the underlying
adjunctions). -/
theorem conjugateEquiv_τ (adj : l ⊣ r) (adj' : l' ⊣ r') (α : l' ⟶ l) :
    (conjugateEquiv adj adj' α).τ =
      CategoryTheory.conjugateEquiv (Adjunction.toCat adj) (Adjunction.toCat adj') α.τ := by
  ext x
  simp [conjugateEquiv_apply', CategoryTheory.conjugateEquiv_apply_app]

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula, in `𝒯 = Triang`: the conjugate
of a composite `α' ≫ α` of trinatural transformations is the composite `β ≫ β'` of the
conjugates. -/
@[paper GL26 "lem:conjugates_are_functorial" "in Triang, composition"]
theorem conjugateEquiv_comp_of_eq (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' :=
  Bicategorical.conjugateEquiv_comp_of_eq adj adj' adj'' hα hα'

end ConjugatesFunctorial

end Triang

end DCAG.CategoricalPreliminaries
