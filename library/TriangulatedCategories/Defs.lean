/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.Attribute

/-!
# The definitions of the categorical preliminaries that the statements of [GL26] use

The vocabulary of the results of [GL26] stated in `preprints/GL26.lean` from this subject: mates of
adjunctions, the conditions that two 2-cells are mates, equivalences and representable full
faithfulness in a bicategory, essentially dense functors, trinatural and transnatural
transformations, transadjunctions, and the adjoint pseudofunctors and base-change morphisms of §7.2.
It holds definitions only; their API is in the files of their subjects, which import this one.

## Main definitions

* `DCAG.CategoricalPreliminaries.mate`: the right mate of a 2-cell with respect to two
  adjunctions of functors (Lemma 7.2 (2)).
* `DCAG.CategoricalPreliminaries.CounitSquare`, `DCAG.CategoricalPreliminaries.UnitSquare`,
  `DCAG.CategoricalPreliminaries.HomLadder`: the conditions on two natural transformations that
  characterize mates, by the counits, the units and the bijections of the adjunctions (Lemma 7.4
  (2), (3), (4)), for functors; `DCAG.CategoricalPreliminaries.Bicategorical.CounitSquare`,
  `DCAG.CategoricalPreliminaries.Bicategorical.UnitSquare`: the first two, in a bicategory.
* `DCAG.CategoricalPreliminaries.Bicategorical.IsEquivalence`,
  `DCAG.CategoricalPreliminaries.Bicategorical.RepresentablyFullyFaithful`: a 1-cell is an
  equivalence; composition with it is fully faithful on all categories of 1-cells (Lemma-Definition
  7.10).
* `DCAG.CategoricalPreliminaries.Bicategorical.unitsComparison`: the comparison
  `β = (Gε) ∘ (η'G)` of two adjunctions (Lemma C.1 (2)).
* `DCAG.CategoricalPreliminaries.FullyFaithfulOn`,
  `DCAG.CategoricalPreliminaries.IsEquivalenceOn`,
  `DCAG.CategoricalPreliminaries.FFOrEquivOn`: a functor restricts to a fully faithful
  functor, or to an equivalence, between two full subcategories.
* `DCAG.CategoricalPreliminaries.IsEssentiallyDense`: essentially dense functors (§2.1).
* `DCAG.CategoricalPreliminaries.Trinatural`,
  `DCAG.CategoricalPreliminaries.Trinatural.isoLocus`: trinatural transformations and the
  objects where they are isomorphisms (Lemma 2.3).
* `DCAG.CategoricalPreliminaries.Trans.idIso`,
  `DCAG.CategoricalPreliminaries.Trans.compIso`,
  `DCAG.CategoricalPreliminaries.Trans.IsTransnatural`,
  `DCAG.CategoricalPreliminaries.Trans.UnitTransnatural`,
  `DCAG.CategoricalPreliminaries.Trans.CounitTransnatural`,
  `DCAG.CategoricalPreliminaries.Trans.IsTransAdjunction`: categories with translation
  (Definition B.1) and transadjunctions (Lemma B.4).
* `DCAG.CategoricalPreliminaries.Trans.AreMates`, `DCAG.CategoricalPreliminaries.Trans.HomSquare`:
  two natural transformations of functors with translation are mates; the bijections of the
  adjunction commute with the translations (Lemma B.4 (1), (4)).
* `DCAG.CategoricalPreliminaries.Trans.TransCat` with
  `DCAG.CategoricalPreliminaries.Trans.instBicategory`: the 2-category of categories with an
  endofunctor, their 1-morphisms `(F, ξ)` (`DCAG.CategoricalPreliminaries.Trans.Hom`) and
  transnatural transformations (`DCAG.CategoricalPreliminaries.Trans.Hom₂`) (Lemma B.2);
  `DCAG.CategoricalPreliminaries.Trans.CatWithTranslation`: its full sub-bicategory on the
  categories whose translation is an autoequivalence (Definition B.1(1)), with
  `DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.Transadjunction` (Definition B.3) and
  `DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.IsAdjunctionInTrans`, the adjunction is
  one in the bicategory `Trans` (Lemma B.4 (5)).
* `DCAG.CategoricalPreliminaries.Trans.TwoCellData`,
  `DCAG.CategoricalPreliminaries.Trans.TwoCellData.IsOverCat`,
  `DCAG.CategoricalPreliminaries.Trans.TwoCellData.IsBicategory`: the 2-cell data of a
  2-category on objects of `Trans`, the condition that the forgetful assignment sends it to the data
  of `Cat`, and the axioms of a bicategory (the uniqueness of Lemma B.2).
* `DCAG.CategoricalPreliminaries.IsTrinatural`,
  `DCAG.CategoricalPreliminaries.IsTrinaturalTriangulated`: trinatural transformations
  (Definition B.6).
* `DCAG.CategoricalPreliminaries.Triang.TriangCat` with
  `DCAG.CategoricalPreliminaries.Triang.instBicategory`: the 2-category `Triang` of
  triangulated categories, triangulated functors
  (`DCAG.CategoricalPreliminaries.Triang.Hom`) and trinatural transformations
  (`DCAG.CategoricalPreliminaries.Triang.Hom₂`) (Definition B.8), with
  `DCAG.CategoricalPreliminaries.Triang.Triadjunction`,
  `DCAG.CategoricalPreliminaries.Triang.Triequivalence` and
  `DCAG.CategoricalPreliminaries.Triang.IsAdjunctionInTriang`, an adjunction of functors
  that underlies one in `Triang` (Definition B.9).
* `DCAG.CategoricalPreliminaries.PullPushData`: an adjoint pair of pseudofunctors `(^*, _*)`
  on a category of spaces (Remark 7.23 (1)), the abstract setting of §7.2, with the isomorphisms
  `PullPushData.lam`, `PullPushData.rho` of a commutative square (Lemma 7.12) and its base-change
  morphisms `PullPushData.theta` (`θ_□`, Lemma-Definition 7.13), `PullPushData.xi` (`ξ_□`,
  Definition 7.14) and `PullPushData.beta` (`β_□`, Lemma-Definition 7.15).
* `DCAG.CategoricalPreliminaries.PullPseudofunctor`: a contravariant pseudofunctor `^*` with
  adjunctions `f^* ⊣ f_*`; `DCAG.CategoricalPreliminaries.IsAdjointTriple`: data
  `(^*, _*, ^×)` form an adjoint triple of pseudofunctors (Remark 7.23 (3)).
* `DCAG.CategoricalPreliminaries.ObjectProperty.localizingClosure`: the smallest localizing
  subcategory containing a class of objects (§2.1).

## Implementation notes

The bicategory `Adj Cat` and the locally discrete bicategory are imported for the statement in
`preprints/GL26.lean` that an adjoint pair of pseudofunctors is a pseudofunctor to `Adj Cat` (Remark
7.23 (1)).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- `F` maps `P` into `Q`, and the induced functor `P ⥤ Q` (Mathlib's `ObjectProperty.lift`
of `P.ι ⋙ F`) is fully faithful: "`F` restricts to a fully faithful functor `P → Q`". -/
def FullyFaithfulOn (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) : Prop :=
  ∃ h : ∀ X, P X → Q (F.obj X),
    (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).Full ∧
      (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).Faithful


/-- `F` maps `P` into `Q`, and the induced functor `P ⥤ Q` is an equivalence: "`F` restricts
to an equivalence `P → Q`". -/
def IsEquivalenceOn (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) : Prop :=
  ∃ h : ∀ X, P X → Q (F.obj X),
    (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).IsEquivalence

/-- GL26's "fully faithful (resp. an equivalence)": `FullyFaithfulOn` for `equiv = false`,
`IsEquivalenceOn` for `equiv = true`.  Used to state the two readings of a "resp." statement
at once. -/
def FFOrEquivOn (equiv : Bool) (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) :
    Prop :=
  match equiv with
  | false => FullyFaithfulOn P Q F
  | true => IsEquivalenceOn P Q F

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-- The **right mate** of `α : H ⋙ F' ⟶ F ⋙ K` with respect to `adj : F ⊣ G` and
`adj' : F' ⊣ G'` (GL26 **Lemma 7.2(2)**, `lem:mates_bijection`; Definition 7.3):
`(G ⋙ H) ◁ adj'.unit`, then `G ◁ (α ▷ G')`, then `adj.counit ▷ (K ⋙ G')`, with the associators and
unitors inserted.  It is the function underlying Mathlib's `mateEquiv` (`mate_eq_mateEquiv`). -/
@[paper GL26 "lem:mates_bijection2" "for functors, the right mate"]
def mate (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    G ⋙ H ⟶ K ⋙ G' :=
  (rightUnitor _).inv ≫
  whiskerLeft (G ⋙ H) adj'.unit ≫
  (associator _ _ _).hom ≫ whiskerLeft _ (associator _ _ _).inv ≫
  whiskerLeft G (whiskerRight α G') ≫
  whiskerLeft _ (associator _ _ _).hom ≫ (associator _ _ _).inv ≫
  whiskerRight adj.counit (K ⋙ G') ≫
  (leftUnitor _).hom

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-- Condition (2) of **Lemma 7.4** (`lem:morph_adj`): the counit square
`K ε ∘ α G = ε' K ∘ F' β : F'HG ⟶ K`. -/
def CounitSquare (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') : Prop :=
  whiskerLeft G α ≫ (associator G F K).inv ≫ whiskerRight adj.counit K ≫
      K.leftUnitor.hom =
    (associator G H F').inv ≫ whiskerRight β F' ≫ (associator K G' F').hom ≫
      whiskerLeft K adj'.counit ≫ K.rightUnitor.hom

/-- Condition (3) of **Lemma 7.4** (`lem:morph_adj`): the unit square
`G' α ∘ η' H = β F ∘ H η : H ⟶ G'KF`. -/
def UnitSquare (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') : Prop :=
  H.rightUnitor.inv ≫ whiskerLeft H adj'.unit ≫ (associator H F' G').inv ≫
      whiskerRight α G' ≫ (associator F K G').hom =
    H.leftUnitor.inv ≫ whiskerRight adj.unit H ≫ (associator F G H).hom ≫
      whiskerLeft F β

/-- Condition (4) of **Lemma 7.4** (`lem:morph_adj`), for the 2-category of
categories: for all `c : C`, `d : D`, the ladder
`𝒟(Fc, d) ≅ 𝒞(c, Gd)`, `K`, `α_c^*`, `H`, `β_{d,*}`, `𝒟'(F'Hc, Kd) ≅ 𝒞'(Hc, G'Kd)`
commutes; the horizontal bijections are `Adjunction.homEquiv` (induced by the
units). -/
def HomLadder (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') : Prop :=
  ∀ (c : C) (d : D) (f : F.obj c ⟶ d),
    adj'.homEquiv (H.obj c) (K.obj d) (α.app c ≫ K.map f) =
      H.map (adj.homEquiv c d f) ≫ β.app d

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries.Bicategorical

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- Condition (2) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory: the counit square
`ε'K ∘ F'β = Kε ∘ αG : F'HG ⟶ K` (Mathlib: `(r₁ ≫ g) ≫ l₂ ⟶ h`). -/
def CounitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) : Prop :=
  β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 h = 𝟙 _ ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 h

/-- Condition (3) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory: the unit square
`G'α ∘ η'H = βF ∘ Hη : H ⟶ G'KF` (Mathlib: `g ⟶ l₁ ≫ h ≫ r₂`). -/
def UnitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) : Prop :=
  𝟙 g ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
    𝟙 g ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂)

end DCAG.CategoricalPreliminaries.Bicategorical

namespace DCAG.CategoricalPreliminaries.Bicategorical

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}

/-- A 1-morphism `f : a ⟶ b` of a bicategory is an **equivalence** (Lemma-Definition 7.10,
`def:adj_equiv`, conditions (1), (2)) if it has a quasi-inverse: some `g : b ⟶ a` with
2-isomorphisms `𝟙 a ≅ f ≫ g` and `g ≫ f ≅ 𝟙 b`. -/
def IsEquivalence (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)

/-- A 1-morphism `f : a ⟶ b` is **representably fully faithful** (footnote to
Lemma-Definition 7.10, `def:adj_equiv`) if postcomposition `𝒯(d, a) ⥤ 𝒯(d, b)` with `f` is a
fully faithful functor for every object `d`. -/
def RepresentablyFullyFaithful (f : a ⟶ b) : Prop :=
  ∀ d : B, (postcomp d f).Full ∧ (postcomp d f).Faithful

end DCAG.CategoricalPreliminaries.Bicategorical

namespace DCAG.CategoricalPreliminaries.Bicategorical

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- GL26's `β = (Gε) ∘ (η'G)` (Lemma C.1 (2), `cmp:lem:units`) for adjunctions
`adj = (η, ε) : f ⊣ g` and `adj' = (η', ε') : f ⊣ g'` in a bicategory; for `g' = g` it is the
comparison of two adjunction structures on `f ⊣ g`.  (Lemma-Definition 7.10 uses it for `g' ≠ g`.)
-/
def unitsComparison (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') : g ⟶ g' :=
  (ρ_ g).inv ≫ g ◁ adj'.unit ≫ (α_ g f g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom

end DCAG.CategoricalPreliminaries.Bicategorical

namespace DCAG.CategoricalPreliminaries

open CategoryTheory Limits Pretriangulated
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
  [Preadditive D] [Preadditive E]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E]

/-- **Essentially dense functors** ([GL26, §2.1]): `L : C ⥤ D` is essentially dense if for every
object `Y` of `D` there is an object `X` of `C` with `Y ∈ ⟨L(X)⟩₁`, where `⟨S⟩₁ = add(S)` (GL26
§2.1) is the closure of `S` under shifts, finite coproducts and direct summands, Mathlib's
`(ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0`. -/
def IsEssentiallyDense (L : C ⥤ D) : Prop :=
  ∀ Y : D, ∃ X : C, (ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0 Y

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries

open CategoryTheory Limits Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A *trinatural transformation* between triangulated functors (Definition B.6), i.e. a
2-morphism of the 2-category `Triang` of triangulated categories (Definition B.8).

Compared with a natural transformation `F ⟶ G`, we ask that the components be compatible with the
translation isomorphisms (`comm_shift`, equation (B.1) of [GL26]) and that on every distinguished
triangle the components fit into a morphism of triangles (`triangle_lift`, equation (B.3) of
[GL26]). -/
structure Trinatural (F G : C ⥤ D) [F.CommShift ℤ] [G.CommShift ℤ] extends F ⟶ G where
  /-- Compatibility with the translation isomorphisms (paper, (B.1)). -/
  comm_shift (X : C) (n : ℤ) :
    (F.commShiftIso n).hom.app X ≫ (toNatTrans.app X)⟦n⟧' =
      toNatTrans.app (X⟦n⟧) ≫ (G.commShiftIso n).hom.app X
  /-- On a distinguished triangle, the components are induced by a morphism of
  triangles (paper, (B.3)). -/
  triangle_lift (T : Triangle C) (hT : T ∈ distTriang C) :
    ∃ θ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T,
      θ.hom₁ = toNatTrans.app T.obj₁ ∧ θ.hom₂ = toNatTrans.app T.obj₂ ∧
        θ.hom₃ = toNatTrans.app T.obj₃

/-- The underlying natural transformation of a trinatural transformation. -/
add_decl_doc Trinatural.toNatTrans

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries.Trinatural

open CategoryTheory Limits Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

/-- The object property "`η` is an isomorphism at `X`". -/
def isoLocus (η : Trinatural F G) : ObjectProperty C := fun X ↦ IsIso (η.toNatTrans.app X)

end DCAG.CategoricalPreliminaries.Trinatural

namespace DCAG.CategoricalPreliminaries.Trans

open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']

/-- **Definition B.1(3)** (`def:cat_with_trans`): the compatibility isomorphism of the identity
1-morphism `(𝟭, 1_T)` of a category with translation `(C, T)`.

Source statement: The unit $1$-morphism $(\mathcal{C},T)\to(\mathcal{C},T)$ is
$1_{(\mathcal{C},T)}=(1_\mathcal{C},1_T)$.

The translations are arbitrary endofunctors here; the source's are autoequivalences. -/
@[paper GL26 "def:cat_with_trans" "(3)"]
def idIso (T : C ⥤ C) : T ⋙ 𝟭 C ≅ 𝟭 C ⋙ T :=
  NatIso.ofComponents (fun c ↦ Iso.refl (T.obj c)) (by intros; simp)

/-- **Definition B.1(4)** (`def:cat_with_trans`): the compatibility isomorphism of the composite
`(G, ζ)(F, ξ) = (GF, ζ_F · Gξ)` of two 1-morphisms of categories with translation.

Source statement: The composite of $1$-morphisms of categories with translation $(\mathcal{C},T)
\xrightarrow{(F,\xi)}(\mathcal{C}^\prime,T^\prime)
\xrightarrow{(G,\zeta)}(\mathcal{C}^{\prime\prime},T^{\prime\prime})$ is
$(G,\zeta)(F,\xi)=(GF,\zeta_F\cdot G\xi)$.

The translations are arbitrary endofunctors here; the source's are autoequivalences. -/
@[paper GL26 "def:cat_with_trans" "(4)"]
def compIso {T : C ⥤ C} {T' : C' ⥤ C'} {T'' : C'' ⥤ C''} {F : C ⥤ C'} {G : C' ⥤ C''}
    (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T'') : T ⋙ (F ⋙ G) ≅ (F ⋙ G) ⋙ T'' :=
  NatIso.ofComponents (fun c ↦ G.mapIso (ξ.app c) ≪≫ ζ.app (F.obj c)) (by
    intro X Y f
    have h₁ := ξ.hom.naturality f
    have h₂ := ζ.hom.naturality (F.map f)
    dsimp at h₁ h₂ ⊢
    rw [← G.map_comp_assoc, h₁, G.map_comp_assoc, h₂, assoc])

/-- **Definition B.1(5)** (`def:cat_with_trans`), diagram `diag:transnat`: a **transnatural
transformation** `(F, ξ) ⇒ (G, ζ)` is a natural transformation `α : F ⟶ G` with
`ζ ∘ α_T = T'α ∘ ξ`.

Source statement: Given morphisms of categories with translation $(F,\xi),(G,\zeta)\colon
(\mathcal{C},T)\rightrightarrows(\mathcal{C}^\prime,T^\prime)$, a $2$-morphism (also called a
transnatural transformation) $(F,\xi)\Rightarrow(G,\zeta)$ is a natural transformation $\eta\colon
F\Rightarrow G$ compatible with $\xi$ and $\zeta$ in the sense that [the square $\zeta\circ\eta_T =
T^\prime\eta\circ\xi$ of natural transformations $FT\to T^\prime G$] commutes.

The translations are arbitrary endofunctors here; the source's are autoequivalences. -/
@[paper GL26 "def:cat_with_trans" "(5)"]
def IsTransnatural {T : C ⥤ C} {T' : C' ⥤ C'} {F G : C ⥤ C'}
    (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T ⋙ G ≅ G ⋙ T') (α : F ⟶ G) : Prop :=
  ∀ c : C, α.app (T.obj c) ≫ ζ.hom.app c = ξ.hom.app c ≫ T'.map (α.app c)

end DCAG.CategoricalPreliminaries.Trans

namespace DCAG.CategoricalPreliminaries.Trans

open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- Condition (2) of Lemma B.4: the counit `ε : (F, ξ)(G, ζ) ⇒ 1_{(C', T')}` is
transnatural. -/
def CounitTransnatural : Prop := IsTransnatural (compIso ζ ξ) (idIso T') adj.counit

/-- Condition (3) of Lemma B.4: the unit `η : 1_{(C, T)} ⇒ (G, ζ)(F, ξ)` is transnatural. -/
def UnitTransnatural : Prop := IsTransnatural (idIso T) (compIso ξ ζ) adj.unit

/-- The unit `η` and the counit `ε` of the adjunction are 2-cells of `Trans` ([GL26, Lemma B.4
(5)]). Since 2-cells of `Trans` are composed as in `Cat` (Lemma B.2), the triangle identities in
`Trans` are those of `adj`; `Trans.isTransAdjunction_iff`
(`library/TriangulatedCategories/TwoCategory/Translation.lean`) proves that this is equivalent to
`(F, ξ) ⊣ (G, ζ)` being an adjunction in the bicategory `Trans` with unit `η` and counit `ε`. -/
def IsTransAdjunction : Prop := UnitTransnatural adj ξ ζ ∧ CounitTransnatural adj ξ ζ

end DCAG.CategoricalPreliminaries.Trans

namespace DCAG.CategoricalPreliminaries.Trans

open CategoryTheory Category Functor Bicategory
universe v u v₁ v₂ u₁ u₂

section TwoCategory

/-- An object of the 2-category `Trans` (GL26, Definition B.1(1), `def:cat_with_trans`): a category
`base` with an arbitrary endofunctor `T` as translation.  The objects of [GL26], with `T` an
autoequivalence, are `CatWithTranslation`.

The source statement is quoted at `CatWithTranslation`. -/
@[paper GL26 "def:cat_with_trans" "(1), with an arbitrary endofunctor"]
structure TransCat where
  /-- The underlying category. -/
  base : Cat.{v, u}
  /-- The translation. -/
  T : base ⥤ base

/-- **Definition B.1(2)** (`def:cat_with_trans`): a 1-morphism `(F, ξ) : (C, T) → (C', T')` of
categories with translation is a functor `F` with `ξ : T ⋙ F ≅ F ⋙ T'` (GL26's `ξ : FT ≅ T'F`).

Source statement: A $1$-morphism of categories with translation
$(\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ is a pair $(F,\xi)$, where $F\colon
\mathcal{C}\to\mathcal{C}^\prime$ is a functor and $\xi\colon FT\cong T^\prime F$ is a natural
isomorphism.

The translations are arbitrary endofunctors here (`TransCat`); the source's are autoequivalences. -/
@[ext, paper GL26 "def:cat_with_trans" "(2), arbitrary endofunctors"]
structure Hom (X Y : TransCat.{v, u}) : Type (max u v) where
  /-- The underlying functor. -/
  F : X.base ⥤ Y.base
  /-- The translation compatibility isomorphism. -/
  ξ : X.T ⋙ F ≅ F ⋙ Y.T

/-- A 2-morphism of `Trans` (GL26, Definition B.1(5)): a transnatural transformation. -/
@[ext]
structure Hom₂ {X Y : TransCat.{v, u}} (f g : Hom X Y) : Type (max u v) where
  /-- The underlying natural transformation. -/
  τ : f.F ⟶ g.F
  transnat : IsTransnatural f.ξ g.ξ τ

/-- The identity 1-morphisms `1_{(C,T)} = (1_C, 1_T)` (GL26, Definition B.1(3)) and the
composites `(G, ζ)(F, ξ) = (GF, ζ_F · Gξ)` (GL26, Definition B.1(4)). -/
@[simps id_F id_ξ comp_F comp_ξ]
instance instCategoryStruct : CategoryStruct.{max u v} TransCat.{v, u} where
  Hom := Hom
  id X := ⟨𝟭 _, idIso X.T⟩
  comp f g := ⟨f.F ⋙ g.F, compIso f.ξ g.ξ⟩

/-- 2-morphisms compose vertically as in `Cat`. -/
@[simps id_τ comp_τ]
instance instCategoryHom (X Y : TransCat.{v, u}) : Category.{max u v} (X ⟶ Y) where
  Hom f g := Hom₂ f g
  id f := ⟨𝟙 f.F, fun c ↦ by simp⟩
  comp α β := ⟨α.τ ≫ β.τ, fun c ↦ by
    simp only [NatTrans.comp_app, assoc, Functor.map_comp]
    rw [β.transnat c, reassoc_of% (α.transnat c)]⟩

/-- Build an isomorphism of 1-morphisms of `Trans` from a natural isomorphism with
transnatural `hom`. -/
def isoMk {X Y : TransCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    (he : IsTransnatural f.ξ g.ξ e.hom) : f ≅ g where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun c ↦ by
    have hc := he c
    rw [← cancel_epi (e.hom.app (X.T.obj c)), e.hom_inv_id_app_assoc, reassoc_of% hc,
      ← Y.T.map_comp, e.hom_inv_id_app, Y.T.map_id, comp_id]⟩
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

/-- The left whiskering of a 2-morphism of `Trans`, computed in `Cat`. -/
@[simps]
def Hom₂.whiskerLeft {X Y Z : TransCat.{v, u}} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    f ≫ g ⟶ f ≫ h where
  τ := Functor.whiskerLeft f.F η.τ
  transnat c := by
    change _ ≫ (compIso f.ξ _).hom.app c = (compIso f.ξ _).hom.app c ≫ _
    simp only [compIso, Functor.whiskerLeft_app, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Functor.mapIso_hom, Iso.app_hom]
    rw [← η.τ.naturality_assoc]
    dsimp only [Functor.comp_obj]
    rw [η.transnat (f.F.obj c)]
    exact (assoc _ _ _).symm

/-- The right whiskering of a 2-morphism of `Trans`, computed in `Cat`. -/
@[simps]
def Hom₂.whiskerRight {X Y Z : TransCat.{v, u}} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    f ≫ h ⟶ g ≫ h where
  τ := Functor.whiskerRight η.τ h.F
  transnat c := by
    have hn := h.ξ.hom.naturality (η.τ.app c)
    dsimp at hn
    change _ ≫ (compIso _ h.ξ).hom.app c = (compIso _ h.ξ).hom.app c ≫ _
    simp only [compIso, Functor.whiskerRight_app, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Functor.mapIso_hom, Iso.app_hom]
    rw [← h.F.map_comp_assoc, η.transnat c, h.F.map_comp, assoc, hn]
    exact (assoc _ _ _).symm

/-- **Lemma B.2** (`lem:trans_is_2-cat`), existence: the bicategory `Trans`.  1-cells and
their composition are those of Definition B.1; 2-cells are transnatural transformations,
and all 2-cell operations (identities, vertical composition, whiskerings, associators,
unitors) are computed in `Cat`.

This is the form for arbitrary endofunctors `T`; the
2-category of the statement, on the objects with `T` an autoequivalence, is the full
sub-bicategory `CatWithTranslation.instBicategory`. -/
@[paper GL26 "lem:trans_is_2-cat" "arbitrary endofunctors"]
instance instBicategory : Bicategory.{max u v, max u v} TransCat.{v, u} where
  homCategory := instCategoryHom
  whiskerLeft f _ _ η := Hom₂.whiskerLeft f η
  whiskerRight η h := Hom₂.whiskerRight η h
  associator {_ _ _ Z} f g h := isoMk (Functor.associator f.F g.F h.F) (fun c ↦ by
    change (Functor.associator f.F g.F h.F).hom.app _ ≫ (compIso f.ξ (compIso g.ξ h.ξ)).hom.app c =
      (compIso (compIso f.ξ g.ξ) h.ξ).hom.app c ≫
        Z.T.map ((Functor.associator f.F g.F h.F).hom.app c)
    simp [compIso])
  leftUnitor {_ Y} f := isoMk (Functor.leftUnitor f.F) (fun c ↦ by
    change (Functor.leftUnitor f.F).hom.app _ ≫ f.ξ.hom.app c =
      (compIso (idIso _) f.ξ).hom.app c ≫ Y.T.map ((Functor.leftUnitor f.F).hom.app c)
    simp [compIso, idIso])
  rightUnitor {_ Y} f := isoMk (Functor.rightUnitor f.F) (fun c ↦ by
    change (Functor.rightUnitor f.F).hom.app _ ≫ f.ξ.hom.app c =
      (compIso f.ξ (idIso _)).hom.app c ≫ Y.T.map ((Functor.rightUnitor f.F).hom.app c)
    simp [compIso, idIso])
  whiskerLeft_id := by intros; apply Hom₂.ext; ext; simp
  whiskerLeft_comp := by intros; apply Hom₂.ext; ext; simp
  id_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  comp_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  id_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  comp_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  whiskerRight_id := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whiskerRight_comp := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_assoc := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_exchange := by intros; apply Hom₂.ext; ext; simp
  pentagon := by intros; apply Hom₂.ext; ext; simp [isoMk]
  triangle := by intros; apply Hom₂.ext; ext; simp [isoMk]

/-- The category with translation `(C, T)` as an object of `Trans`. -/
abbrev TransCat.of (C : Type u) [Category.{v} C] (T : C ⥤ C) : TransCat.{v, u} :=
  ⟨Cat.of C, T⟩

/-- The 1-morphism `(F, ξ) : (C, T) → (C', T')` of `Trans`. -/
abbrev Hom.of {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
    (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') : TransCat.of C T ⟶ TransCat.of C' T' :=
  ⟨F, ξ⟩

end TwoCategory

section TwoCellData

variable {ι : Type*} (F : ι → TransCat.{v, u})

/-- The data of a bicategory on a family `F : ι → TransCat` of objects of `Trans` beyond its
1-cells (with their composition and identities, Definition B.1(2)–(4)) and its 2-cells
(transnatural transformations, Definition B.1(5)): identity 2-cells, vertical composition,
whiskerings, associators and unitors (with their inverses). -/
@[ext]
structure TwoCellData where
  /-- identity 2-cells -/
  id₂ : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ f f
  /-- vertical composition -/
  vcomp : ∀ {X Y : ι} {f g h : F X ⟶ F Y}, Hom₂ f g → Hom₂ g h → Hom₂ f h
  /-- left whiskering -/
  whiskerLeft : ∀ {X Y Z : ι} (f : F X ⟶ F Y) {g h : F Y ⟶ F Z},
    Hom₂ g h → Hom₂ (f ≫ g) (f ≫ h)
  /-- right whiskering -/
  whiskerRight : ∀ {X Y Z : ι} {f g : F X ⟶ F Y}, Hom₂ f g → ∀ h : F Y ⟶ F Z,
    Hom₂ (f ≫ h) (g ≫ h)
  /-- associator -/
  assocHom : ∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    Hom₂ ((f ≫ g) ≫ h) (f ≫ g ≫ h)
  /-- inverse associator -/
  assocInv : ∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    Hom₂ (f ≫ g ≫ h) ((f ≫ g) ≫ h)
  /-- left unitor -/
  leftUnitorHom : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ (𝟙 (F X) ≫ f) f
  /-- inverse left unitor -/
  leftUnitorInv : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ f (𝟙 (F X) ≫ f)
  /-- right unitor -/
  rightUnitorHom : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ (f ≫ 𝟙 (F Y)) f
  /-- inverse right unitor -/
  rightUnitorInv : ∀ {X Y : ι} (f : F X ⟶ F Y), Hom₂ f (f ≫ 𝟙 (F Y))

variable {F}

/-- The 2-cell data of `TwoCellData` is sent by the forgetful assignment to the
corresponding data of `Cat` (`Cat.bicategory`: identities, vertical composition and
whiskerings of natural transformations, and `Functor.associator`, `Functor.leftUnitor`,
`Functor.rightUnitor`). -/
def TwoCellData.IsOverCat (D : TwoCellData F) : Prop :=
  (∀ {X Y : ι} (f : F X ⟶ F Y), (D.id₂ f).τ = 𝟙 f.F) ∧
  (∀ {X Y : ι} {f g h : F X ⟶ F Y} (α : Hom₂ f g) (β : Hom₂ g h),
    (D.vcomp α β).τ = α.τ ≫ β.τ) ∧
  (∀ {X Y Z : ι} (f : F X ⟶ F Y) {g h : F Y ⟶ F Z} (β : Hom₂ g h),
    (D.whiskerLeft f β).τ = Functor.whiskerLeft f.F β.τ) ∧
  (∀ {X Y Z : ι} {f g : F X ⟶ F Y} (α : Hom₂ f g) (h : F Y ⟶ F Z),
    (D.whiskerRight α h).τ = Functor.whiskerRight α.τ h.F) ∧
  (∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    (D.assocHom f g h).τ = (Functor.associator f.F g.F h.F).hom ∧
      (D.assocInv f g h).τ = (Functor.associator f.F g.F h.F).inv) ∧
  (∀ {X Y : ι} (f : F X ⟶ F Y),
    (D.leftUnitorHom f).τ = (Functor.leftUnitor f.F).hom ∧
      (D.leftUnitorInv f).τ = (Functor.leftUnitor f.F).inv ∧
      (D.rightUnitorHom f).τ = (Functor.rightUnitor f.F).hom ∧
      (D.rightUnitorInv f).τ = (Functor.rightUnitor f.F).inv)

/-- The axioms of a bicategory (Mathlib's `CategoryTheory.Bicategory`, with the category axioms
of its categories of 1-cells and the axioms of the isomorphisms `associator`, `leftUnitor`,
`rightUnitor`) for the 2-cell data `D` on the family `F`: each field is the corresponding axiom,
stated as Mathlib states it, with `𝟙` read as `D.id₂`, `≫` on 2-cells as `D.vcomp`, `◁` and `▷`
as `D.whiskerLeft` and `D.whiskerRight`, and `α_`, `λ_`, `ρ_` as the associators and unitors of
`D`. -/
structure TwoCellData.IsBicategory (D : TwoCellData F) : Prop where
  /-- `𝟙 f ≫ η = η` -/
  id_vcomp : ∀ {X Y : ι} {f g : F X ⟶ F Y} (η : Hom₂ f g), D.vcomp (D.id₂ f) η = η
  /-- `η ≫ 𝟙 g = η` -/
  vcomp_id : ∀ {X Y : ι} {f g : F X ⟶ F Y} (η : Hom₂ f g), D.vcomp η (D.id₂ g) = η
  /-- `(η ≫ θ) ≫ κ = η ≫ θ ≫ κ` -/
  vcomp_assoc : ∀ {X Y : ι} {f g h i : F X ⟶ F Y} (η : Hom₂ f g) (θ : Hom₂ g h)
    (κ : Hom₂ h i), D.vcomp (D.vcomp η θ) κ = D.vcomp η (D.vcomp θ κ)
  /-- `f ◁ 𝟙 g = 𝟙 (f ≫ g)` -/
  whiskerLeft_id : ∀ {X Y Z : ι} (f : F X ⟶ F Y) (g : F Y ⟶ F Z),
    D.whiskerLeft f (D.id₂ g) = D.id₂ (f ≫ g)
  /-- `f ◁ (η ≫ θ) = f ◁ η ≫ f ◁ θ` -/
  whiskerLeft_comp : ∀ {X Y Z : ι} (f : F X ⟶ F Y) {g h i : F Y ⟶ F Z} (η : Hom₂ g h)
    (θ : Hom₂ h i), D.whiskerLeft f (D.vcomp η θ) = D.vcomp (D.whiskerLeft f η) (D.whiskerLeft f θ)
  /-- `𝟙 a ◁ η = (λ_ f).hom ≫ η ≫ (λ_ g).inv` -/
  id_whiskerLeft : ∀ {X Y : ι} {f g : F X ⟶ F Y} (η : Hom₂ f g),
    D.whiskerLeft (𝟙 (F X)) η = D.vcomp (D.leftUnitorHom f) (D.vcomp η (D.leftUnitorInv g))
  /-- `(f ≫ g) ◁ η = (α_ f g h).hom ≫ f ◁ g ◁ η ≫ (α_ f g h').inv` -/
  comp_whiskerLeft : ∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) {h h' : F Y ⟶ F Z}
    (η : Hom₂ h h'), D.whiskerLeft (f ≫ g) η =
      D.vcomp (D.assocHom f g h)
        (D.vcomp (D.whiskerLeft f (D.whiskerLeft g η)) (D.assocInv f g h'))
  /-- `𝟙 f ▷ g = 𝟙 (f ≫ g)` -/
  id_whiskerRight : ∀ {X Y Z : ι} (f : F X ⟶ F Y) (g : F Y ⟶ F Z),
    D.whiskerRight (D.id₂ f) g = D.id₂ (f ≫ g)
  /-- `(η ≫ θ) ▷ i = η ▷ i ≫ θ ▷ i` -/
  comp_whiskerRight : ∀ {X Y Z : ι} {f g h : F X ⟶ F Y} (η : Hom₂ f g) (θ : Hom₂ g h)
    (i : F Y ⟶ F Z),
    D.whiskerRight (D.vcomp η θ) i = D.vcomp (D.whiskerRight η i) (D.whiskerRight θ i)
  /-- `η ▷ 𝟙 b = (ρ_ f).hom ≫ η ≫ (ρ_ g).inv` -/
  whiskerRight_id : ∀ {X Y : ι} {f g : F X ⟶ F Y} (η : Hom₂ f g),
    D.whiskerRight η (𝟙 (F Y)) = D.vcomp (D.rightUnitorHom f) (D.vcomp η (D.rightUnitorInv g))
  /-- `η ▷ (g ≫ h) = (α_ f g h).inv ≫ η ▷ g ▷ h ≫ (α_ f' g h).hom` -/
  whiskerRight_comp : ∀ {W X Y Z : ι} {f f' : F W ⟶ F X} (η : Hom₂ f f') (g : F X ⟶ F Y)
    (h : F Y ⟶ F Z), D.whiskerRight η (g ≫ h) =
      D.vcomp (D.assocInv f g h)
        (D.vcomp (D.whiskerRight (D.whiskerRight η g) h) (D.assocHom f' g h))
  /-- `(f ◁ η) ▷ h = (α_ f g h).hom ≫ f ◁ (η ▷ h) ≫ (α_ f g' h).inv` -/
  whisker_assoc : ∀ {W X Y Z : ι} (f : F W ⟶ F X) {g g' : F X ⟶ F Y} (η : Hom₂ g g')
    (h : F Y ⟶ F Z), D.whiskerRight (D.whiskerLeft f η) h =
      D.vcomp (D.assocHom f g h)
        (D.vcomp (D.whiskerLeft f (D.whiskerRight η h)) (D.assocInv f g' h))
  /-- `f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ` -/
  whisker_exchange : ∀ {X Y Z : ι} {f g : F X ⟶ F Y} {h i : F Y ⟶ F Z} (η : Hom₂ f g)
    (θ : Hom₂ h i), D.vcomp (D.whiskerLeft f θ) (D.whiskerRight η i) =
      D.vcomp (D.whiskerRight η h) (D.whiskerLeft g θ)
  /-- the pentagon identity -/
  pentagon : ∀ {V W X Y Z : ι} (f : F V ⟶ F W) (g : F W ⟶ F X) (h : F X ⟶ F Y)
    (i : F Y ⟶ F Z), D.vcomp (D.whiskerRight (D.assocHom f g h) i)
      (D.vcomp (D.assocHom f (g ≫ h) i) (D.whiskerLeft f (D.assocHom g h i))) =
        D.vcomp (D.assocHom (f ≫ g) h i) (D.assocHom f g (h ≫ i))
  /-- the triangle identity -/
  triangle : ∀ {X Y Z : ι} (f : F X ⟶ F Y) (g : F Y ⟶ F Z),
    D.vcomp (D.assocHom f (𝟙 (F Y)) g) (D.whiskerLeft f (D.leftUnitorHom g)) =
      D.whiskerRight (D.rightUnitorHom f) g
  /-- `(α_ f g h).hom ≫ (α_ f g h).inv = 𝟙 _` -/
  assocHom_assocInv : ∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    D.vcomp (D.assocHom f g h) (D.assocInv f g h) = D.id₂ ((f ≫ g) ≫ h)
  /-- `(α_ f g h).inv ≫ (α_ f g h).hom = 𝟙 _` -/
  assocInv_assocHom : ∀ {W X Y Z : ι} (f : F W ⟶ F X) (g : F X ⟶ F Y) (h : F Y ⟶ F Z),
    D.vcomp (D.assocInv f g h) (D.assocHom f g h) = D.id₂ (f ≫ g ≫ h)
  /-- `(λ_ f).hom ≫ (λ_ f).inv = 𝟙 _` -/
  leftUnitorHom_leftUnitorInv : ∀ {X Y : ι} (f : F X ⟶ F Y),
    D.vcomp (D.leftUnitorHom f) (D.leftUnitorInv f) = D.id₂ (𝟙 (F X) ≫ f)
  /-- `(λ_ f).inv ≫ (λ_ f).hom = 𝟙 _` -/
  leftUnitorInv_leftUnitorHom : ∀ {X Y : ι} (f : F X ⟶ F Y),
    D.vcomp (D.leftUnitorInv f) (D.leftUnitorHom f) = D.id₂ f
  /-- `(ρ_ f).hom ≫ (ρ_ f).inv = 𝟙 _` -/
  rightUnitorHom_rightUnitorInv : ∀ {X Y : ι} (f : F X ⟶ F Y),
    D.vcomp (D.rightUnitorHom f) (D.rightUnitorInv f) = D.id₂ (f ≫ 𝟙 (F Y))
  /-- `(ρ_ f).inv ≫ (ρ_ f).hom = 𝟙 _` -/
  rightUnitorInv_rightUnitorHom : ∀ {X Y : ι} (f : F X ⟶ F Y),
    D.vcomp (D.rightUnitorInv f) (D.rightUnitorHom f) = D.id₂ f

end TwoCellData

section B4

variable {C : Type u₁} {C' : Type u₂} [Category.{v₁} C] [Category.{v₂} C']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- Condition (1) of Lemma B.4: `(ξ, ζ⁻¹)` are mates for the square with `T`, `T'` as
horizontal edges and `F ⊣ G` on both vertical sides.  `DCAG.CategoricalPreliminaries.mate`
is Mathlib's `mateEquiv` (`mate_eq_mateEquiv`). -/
def AreMates : Prop := mate adj adj ξ.hom = ζ.inv

/-- Condition (4) of Lemma B.4: the square of Hom-sets
`C'(Fc, d) ≅ C(c, Gd)`, `C'(FTc, T'd) ≅ C(Tc, GT'd)` with vertical maps `ξ_c^* ∘ T'` and
`ζ⁻¹_{d,*} ∘ T` commutes. -/
def HomSquare : Prop :=
  ∀ (c : C) (d : C') (f : F.obj c ⟶ d),
    T.map (adj.homEquiv c d f) ≫ ζ.inv.app d =
      adj.homEquiv (T.obj c) (T'.obj d) (ξ.hom.app c ≫ T'.map f)

end B4

/-- **Definition B.1(1)** (`def:cat_with_trans`): a **category with translation** is a category
equipped with an autoequivalence `T`.

Source statement: A category with translation is a category $\mathcal{C}$ equipped with an
autoequivalence $T\colon \mathcal{C}\to\mathcal{C}$. -/
@[paper GL26 "def:cat_with_trans" "(1)"]
structure CatWithTranslation where
  /-- The underlying category with its translation. -/
  toTransCat : TransCat.{v, u}
  [isEquivalence : toTransCat.T.IsEquivalence]

attribute [instance] CatWithTranslation.isEquivalence

namespace CatWithTranslation

/-- **Lemma B.2** (`lem:trans_is_2-cat`): categories with translation, their 1-morphisms and the
transnatural transformations form a 2-category `Trans`: the full sub-bicategory (Mathlib's
`InducedBicategory`) of `Trans.instBicategory` on the objects whose translation is an
autoequivalence.

Source statement: Categories with translation along with the data from \Cref{def:cat_with_trans}
assemble uniquely into a $2$-category $\mathbf{Trans}$ such that $\mathbf{Trans}\to \mathbf{Cat}$ is
a $2$-functor.

This is the $2$-category; that it is strict, and the uniqueness, are the parts "(strict)" and
"(uniqueness)" of the lemma. -/
@[paper GL26 "lem:trans_is_2-cat"]
instance instBicategory : Bicategory.{max u v, max u v} CatWithTranslation.{v, u} :=
  inferInstanceAs (Bicategory (InducedBicategory TransCat.{v, u} toTransCat))

variable {X Y : CatWithTranslation.{v, u}}

/-- **Definition B.3(1)** (`def:transadjunction`): a **transadjunction** `f ⊣ g` is an
adjunction in the 2-category `Trans` (Mathlib's `Bicategory.Adjunction` in
`CatWithTranslation.instBicategory`).  An abbreviation: the definition of the source is Mathlib's
notion in this 2-category.

Source statement: A transadjunction is an adjunction in the $2$-category $\mathbf{Trans}$. -/
@[paper GL26 "def:transadjunction" "(1)"]
abbrev Transadjunction (f : X ⟶ Y) (g : Y ⟶ X) :=
  Bicategory.Adjunction f g

/-- Condition (5) of **Lemma B.4** (`lem:equiv_transadj`): `(F, ξ) ⊣ (G, ζ)` is an adjunction in
the 2-category `Trans` whose unit and counit are the unit `η` and counit `ε` of the given
adjunction `adj : F ⊣ G` in `Cat`. -/
def IsAdjunctionInTrans (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.hom.F ⊣ g.hom.F) : Prop :=
  ∃ A : Transadjunction f g, A.unit.hom.τ = adj.unit ∧ A.counit.hom.τ = adj.counit

/-- The category with translation `(C, T)`. -/
abbrev of (C : Type u) [Category.{v} C] (T : C ⥤ C) [T.IsEquivalence] :
    CatWithTranslation.{v, u} where
  toTransCat := TransCat.of C T

section B4

variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
  [T.IsEquivalence] [T'.IsEquivalence] {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Definition B.1(2)** (`def:cat_with_trans`): the 1-morphism `(F, ξ) : (C, T) → (C', T')` of
categories with translation given by a functor `F` and an isomorphism `ξ : T ⋙ F ≅ F ⋙ T'` (GL26's
`ξ : FT ≅ T'F`); every 1-morphism of `Trans` is of this form.

Source statement: A $1$-morphism of categories with translation
$(\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ is a pair $(F,\xi)$, where
$F\colon \mathcal{C}\to\mathcal{C}^\prime$ is a functor and $\xi\colon FT\cong T^\prime F$ is a
natural isomorphism. -/
@[paper GL26 "def:cat_with_trans" "(2)"]
abbrev homOf (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') : of C T ⟶ of C' T' :=
  InducedBicategory.mkHom (Trans.Hom.of F ξ)

end B4

end CatWithTranslation

end DCAG.CategoricalPreliminaries.Trans

namespace DCAG.CategoricalPreliminaries

open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A **trinatural transformation** `(F, ξ) ⇒ (G, ζ)` (GL26, **Definition B.6**, `def:trinat_trans`,
diagram `diag:trinat`): a family of morphisms `η A : F A ⟶ G A`, not assumed natural, such that for
every distinguished triangle `A → B → C → A⟦1⟧` the ladder between its images under `F` and `G`
commutes; the last maps of the rungs are `F h ≫ ξ_A` and `G h ≫ ζ_A`, with `ξ = F.commShiftIso 1`,
`ζ = G.commShiftIso 1`.  This is the definition for functors of categories with translation out of a
triangulated category; the definition of [GL26], for triangulated functors between triangulated
categories, is `IsTrinaturalTriangulated`. -/
@[paper GL26 "def:trinat_trans" "functors of categories with translation, source triangulated"]
def IsTrinatural (F G : C ⥤ D) [F.CommShift ℤ] [G.CommShift ℤ]
    (η : ∀ A : C, F.obj A ⟶ G.obj A) : Prop :=
  ∀ T ∈ distTriang C,
    F.map T.mor₁ ≫ η T.obj₂ = η T.obj₁ ≫ G.map T.mor₁ ∧
    F.map T.mor₂ ≫ η T.obj₃ = η T.obj₂ ≫ G.map T.mor₂ ∧
    (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ (η T.obj₁)⟦(1 : ℤ)⟧' =
      η T.obj₃ ≫ G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁

/-- **Definition B.6** (`def:trinat_trans`).  Let `(F, ξ), (G, ζ) : (D, T) → (D', T')` be
triangulated functors between triangulated categories.  A **trinatural transformation**
`(F, ξ) ⇒ (G, ζ)` is, for each object `A`, a morphism `η A : F A ⟶ G A` such that for every
distinguished triangle `A → B → C → T A` the diagram `diag:trinat` commutes (`IsTrinatural`,
where `ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1`).  An abbreviation: the definition of the
source is `IsTrinatural` for functors between triangulated categories.

Source statement: Let $(F,\xi),(G,\zeta)\colon (\mathcal{D},T)\to(\mathcal{D}^\prime,T^\prime)$ be
triangulated functors between triangulated categories. A trinatural transformation
$(F,\xi)\Rightarrow (G,\zeta)$ is, for each object $A\in\mathcal{D}$, a morphism $\eta_A\colon FA\to
GA$, subject to the following property: For every distinguished triangle $A\to B\to C\xrightarrow{h}
TA$ in $\mathcal{D}$, the following diagram commutes: [the ladder with rows $FA\to FB\to
FC\xrightarrow{\xi_A\circ F(h)} T^\prime FA$ and $GA\to GB\to GC\xrightarrow{\zeta_A\circ G(h)}
T^\prime GA$ and vertical maps $\eta_A$, $\eta_B$, $\eta_C$, $T^\prime\eta_A$]

A `CommShift` structure for shifts by `ℤ` is the same as its isomorphism in degree one, `ξ`
(`Functor.CommShift.equivOfOne`). -/
@[paper GL26 "def:trinat_trans"]
abbrev IsTrinaturalTriangulated [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F G : C ⥤ D) [F.CommShift ℤ]
    [G.CommShift ℤ] [_hF : F.IsTriangulated] [_hG : G.IsTriangulated]
    (η : ∀ A : C, F.obj A ⟶ G.obj A) : Prop :=
  IsTrinatural F G η

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries.Triang

open CategoryTheory Category Functor Bicategory Limits Pretriangulated
universe v u

section TwoCategory

/-- An object of the 2-category `Triang` (GL26, Definition B.8, `def:triang`): a triangulated
category, i.e. a pretriangulated category with shift by `ℤ` satisfying the octahedral axiom. -/
structure TriangCat where
  /-- The underlying category. -/
  base : Cat.{v, u}
  [preadditive : Preadditive base]
  [hasZeroObject : HasZeroObject base]
  [hasShift : HasShift base ℤ]
  [shift_additive : ∀ n : ℤ, (shiftFunctor base n).Additive]
  [pretriangulated : Pretriangulated base]
  [isTriangulated : IsTriangulated base]

attribute [instance] TriangCat.preadditive TriangCat.hasZeroObject TriangCat.hasShift
  TriangCat.shift_additive TriangCat.pretriangulated TriangCat.isTriangulated

/-- A 1-morphism of `Triang` (GL26, Definition B.8): a triangulated functor, i.e. a functor with a
compatibility with the shifts (Mathlib's `Functor.CommShift`, GL26's `ξ` in degree 1) sending
distinguished triangles to distinguished triangles.  The compatibility is determined by `ξ`, and
every `ξ` occurs (`Functor.CommShift.equivOfOne`): the 1-morphism of a pair `(F, ξ)` is `Hom.ofOne`.
-/
@[ext]
structure Hom (X Y : TriangCat.{v, u}) : Type (max u v) where
  /-- The underlying functor. -/
  F : X.base ⥤ Y.base
  [commShift : F.CommShift ℤ]
  [isTriangulated : F.IsTriangulated]

attribute [instance] Hom.commShift Hom.isTriangulated

/-- A 2-morphism of `Triang` (GL26, Definition B.8): a trinatural transformation
(Definition B.6, `def:trinat_trans`), rendered as a natural transformation compatible with
the shifts (Mathlib's `NatTrans.CommShift`; equivalent to trinaturality by Lemma B.7,
`DCAG.CategoricalPreliminaries.isTrinatural_tfae`). -/
@[ext]
structure Hom₂ {X Y : TriangCat.{v, u}} (f g : Hom X Y) : Type (max u v) where
  /-- The underlying natural transformation. -/
  τ : f.F ⟶ g.F
  [commShift : NatTrans.CommShift τ ℤ]

attribute [instance] Hom₂.commShift

/-- The identity 1-morphisms of `Triang` are the identity functors, and its 1-morphisms compose as
functors. -/
@[simps id_F comp_F]
instance instCategoryStruct : CategoryStruct.{max u v} TriangCat.{v, u} where
  Hom := Hom
  id X := ⟨𝟭 X.base⟩
  comp f g := ⟨f.F ⋙ g.F⟩

/-- 2-morphisms compose vertically as in `Cat`. -/
@[simps id_τ comp_τ]
instance instCategoryHom (X Y : TriangCat.{v, u}) : Category.{max u v} (X ⟶ Y) where
  Hom f g := Hom₂ f g
  id f := ⟨𝟙 f.F⟩
  comp α β := ⟨α.τ ≫ β.τ⟩

instance {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (α : f ⟶ g) : NatTrans.CommShift α.τ ℤ :=
  Hom₂.commShift α

/-- Build an isomorphism of 1-morphisms of `Triang` from a natural isomorphism whose `hom`
commutes with the shifts (its `inv` then does too, `NatTrans.CommShift.of_iso_inv`). -/
def isoMk {X Y : TriangCat.{v, u}} {f g : X ⟶ Y} (e : f.F ≅ g.F)
    [NatTrans.CommShift e.hom ℤ] : f ≅ g where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

/-- **Definition B.8** (`def:triang`): the 2-category `Triang`.  1-cells are triangulated
functors and 2-cells trinatural transformations; all 2-cell operations (identities, vertical
composition, whiskerings, associators, unitors) are computed in `Cat`, and they preserve
compatibility with the shifts (Mathlib's `NatTrans.CommShift` instances).

Source statement: The category of triangulated categories $\mathbf{Triang}$ has as objects the
triangulated categories, as $1$-morphisms the triangulated functors and as $2$-morphisms the
trinatural transformations. By \Cref{lem:trans_is_2-cat,lem:transnat_is_trinat}, it follows that
$\mathbf{Triang}$ is a $2$-category, and actually a $2$-subcategory of $\mathbf{Trans}$.

A trinatural transformation is given as a natural transformation compatible with the shifts, which
is the same by Lemma B.7 (`isTrinatural_tfae`). -/
@[paper GL26 "def:triang"]
instance instBicategory : Bicategory.{max u v, max u v} TriangCat.{v, u} where
  homCategory := instCategoryHom
  whiskerLeft f _ _ η := ⟨Functor.whiskerLeft f.F η.τ⟩
  whiskerRight η h := ⟨Functor.whiskerRight η.τ h.F⟩
  associator f g h := isoMk (Functor.associator f.F g.F h.F)
  leftUnitor f := isoMk (Functor.leftUnitor f.F)
  rightUnitor f := isoMk (Functor.rightUnitor f.F)
  whiskerLeft_id := by intros; apply Hom₂.ext; ext; simp
  whiskerLeft_comp := by intros; apply Hom₂.ext; ext; simp
  id_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  comp_whiskerLeft := by intros; apply Hom₂.ext; ext; simp [isoMk]
  id_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  comp_whiskerRight := by intros; apply Hom₂.ext; ext; simp
  whiskerRight_id := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whiskerRight_comp := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_assoc := by intros; apply Hom₂.ext; ext; simp [isoMk]
  whisker_exchange := by intros; apply Hom₂.ext; ext; simp
  pentagon := by intros; apply Hom₂.ext; ext; simp [isoMk]
  triangle := by intros; apply Hom₂.ext; ext; simp [isoMk]

variable {X Y : TriangCat.{v, u}}

/-- **Definition B.9(1)** (`def:triadjunction`): a **triadjunction** `f ⊣ g` is an adjunction in
the 2-category `Triang` (Mathlib's `Bicategory.Adjunction` in `Triang.instBicategory`); `f` is
left triadjoint to `g` and `g` right triadjoint to `f`.  An abbreviation: the definition of the
source is Mathlib's notion in this 2-category.

Source statement: A triadjunction is an adjunction $F\dashv G$ in the $2$-category
$\mathbf{Triang}$. We say $F$ is left triadjoint to $G$ and that $G$ is right triadjoint to $F$.

The 1-morphisms are the pairs $(F,\xi)$ (`Hom`, `Hom.ofOne`). -/
@[paper GL26 "def:triadjunction" "(1)"]
abbrev Triadjunction (f : X ⟶ Y) (g : Y ⟶ X) :=
  Bicategory.Adjunction f g

/-- **Definition B.9(2)** (`def:triadjunction`): a **triequivalence** (triangulated equivalence)
between `X` and `Y` is an equivalence in the 2-category `Triang` (Mathlib's
`Bicategory.Equivalence` in `Triang.instBicategory`).  An abbreviation: the definition of the source
is Mathlib's notion in this 2-category.

Source statement: A triequivalence (or triangulated equivalence) is an equivalence in the
$2$-category $\mathbf{Triang}$. -/
@[paper GL26 "def:triadjunction" "(2)"]
abbrev Triequivalence (X Y : TriangCat.{v, u}) :=
  Bicategory.Equivalence X Y

/-- An adjunction `adj : F ⊣ G` in `Cat` between triangulated functors **underlies an
adjunction in `Triang`** (Definition B.9) if some `Bicategory.Adjunction f g` in `Triang` has
unit and counit those of `adj`. -/
def IsAdjunctionInTriang (f : X ⟶ Y) (g : Y ⟶ X) (adj : f.F ⊣ g.F) : Prop :=
  ∃ A : Bicategory.Adjunction f g, A.unit.τ = adj.unit ∧ A.counit.τ = adj.counit

/-- The triangulated category `C` as an object of `Triang`.  An abbreviation, so that the coherence
isomorphisms of the 2-category apply to it. -/
abbrev TriangCat.of (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] : TriangCat.{v, u} :=
  @TriangCat.mk (Cat.of C) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

end TwoCategory

end DCAG.CategoricalPreliminaries.Triang

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor
universe v u v₁ u₁

/-- **Abstract setting of GL26 §7.2.**  A category of spaces `S`; for each `X : S` a category
`obj X` (in the paper `D_qc(X)`); a contravariant pseudofunctor `pull` (`L(-)^*`) and a covariant
pseudofunctor `push` (`R(-)_*`), each given by its values, composition isomorphisms
`pullComp f g : L(f ≫ g)^* ≅ Lf^* ∘ Lg^*` (Mathlib: `pull g ⋙ pull f`), `pushComp f g :
R(f ≫ g)_* ≅ Rg_* ∘ Rf_*` (Mathlib: `push f ⋙ push g`) and unit isomorphisms, subject to the
associativity and unitality axioms of a pseudofunctor (with the associators and unitors of `Cat`
written out); adjunctions `adj f : Lf^* ⊣ Rf_*`; and the compatibility `conj_comp`, `conj_id`
that the structure isomorphisms of `pull` and `push` are conjugate (Lipman (3.6.2); in GL26 this is
supplied by Lemma 2.13, `lem:spacey_Lipman_Hashimoto`).

Mathlib's `Pseudofunctor (LocallyDiscrete S) Cat` is not used because the morphisms and
2-morphisms of Mathlib's `Cat` are wrapped in structures (`Cat.Hom`, `Cat.Hom₂`), which would
put a coercion between every statement here and the functors it is applied to.

This is **Remark 7.23 (1)** (`rem:abstract_nonsense_for_base_change1`): an adjoint pair of
pseudofunctors `(^*, _*)` on `S` in the sense of [Lipman, (3.6.7) (d)]. Mathlib's form of such a
pair is a pseudofunctor `LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat` into the bicategory of adjunctions, in
which the conjugacy of the structure isomorphisms is part of the 2-morphisms; this structure is used
instead for the reason above, and `PullPushData.equivPseudofunctor` is the bijection between the
two. The equivalent forms of this conjugacy are `PullPushData.tfae_conj`.

Source statement: "A pair $(^{\ast},\, _{\ast})$ with $^{\ast}$ and $_{\ast}$ respectively a
contravariant and covariant pseudofunctor on $\mathbf{S}$ is said to be adjoint if
[Lipman, (3.6.7) (d)] holds." -/
@[paper GL26 "rem:abstract_nonsense_for_base_change1"]
structure PullPushData (S : Type u) [Category.{v} S] where
  /-- The category attached to a space (in GL26, `D_qc(X)`). -/
  obj : S → Type u₁
  /-- The categories `obj X`. -/
  [cat : ∀ X, Category.{v₁} (obj X)]
  /-- Derived pullback `Lf^*`. -/
  pull {X Y : S} (f : X ⟶ Y) : obj Y ⥤ obj X
  /-- Derived pushforward `Rf_*`. -/
  push {X Y : S} (f : X ⟶ Y) : obj X ⥤ obj Y
  /-- `Lf^* ⊣ Rf_*`. -/
  adj {X Y : S} (f : X ⟶ Y) : pull f ⊣ push f
  /-- Unit isomorphism `L(id)^* ≅ id`. -/
  pullId (X : S) : pull (𝟙 X) ≅ 𝟭 (obj X)
  /-- Composition isomorphism `L(f ≫ g)^* ≅ Lf^* Lg^*`. -/
  pullComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f
  /-- Unit isomorphism `R(id)_* ≅ id`. -/
  pushId (X : S) : push (𝟙 X) ≅ 𝟭 (obj X)
  /-- Composition isomorphism `R(f ≫ g)_* ≅ Rg_* Rf_*`. -/
  pushComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) ≅ push f ⋙ push g
  /-- Associativity of the composition isomorphisms of `pull`. -/
  pull_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pullComp (a ≫ b) c).hom ≫ whiskerLeft (pull c) (pullComp a b).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp a (b ≫ c)).hom ≫
        whiskerRight (pullComp b c).hom (pull a) ≫
          (Functor.associator (pull c) (pull b) (pull a)).hom
  /-- Left unitality of `pull`. -/
  pull_id_comp {X Y : S} (f : X ⟶ Y) :
    (pullComp (𝟙 X) f).hom ≫ whiskerLeft (pull f) (pullId X).hom =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pull f)).inv
  /-- Right unitality of `pull`. -/
  pull_comp_id {X Y : S} (f : X ⟶ Y) :
    (pullComp f (𝟙 Y)).hom ≫ whiskerRight (pullId Y).hom (pull f) =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pull f)).inv
  /-- Associativity of the composition isomorphisms of `push` (Lipman (3.6.5.1)). -/
  push_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
        (Functor.associator (push a) (push b) (push c)).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
        whiskerLeft (push a) (pushComp b c).hom
  /-- Left unitality of `push`. -/
  push_id_comp {X Y : S} (f : X ⟶ Y) :
    (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv
  /-- Right unitality of `push`. -/
  push_comp_id {X Y : S} (f : X ⟶ Y) :
    (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv
  /-- The composition isomorphisms of `pull` and `push` are conjugate (Lipman (3.6.2), GL26
  Lemma 2.13 `lem:spacey_Lipman_Hashimoto`): `pullComp f g` is conjugate to `(pushComp f g)⁻¹`
  with respect to `L(f ≫ g)^* ⊣ R(f ≫ g)_*` and the composite adjunction. -/
  conj_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom = (pushComp f g).inv
  /-- The unit isomorphisms of `pull` and `push` are conjugate. -/
  conj_id (X : S) :
    conjugateEquiv Adjunction.id (adj (𝟙 X)) (pullId X).hom = (pushId X).inv

attribute [instance] PullPushData.cat

namespace PullPushData

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)
variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The pseudofunctoriality isomorphism `λ_□ : L(p')^* Lq^* ≅ L(q')^* Lp^*` of the commutative
square `p' ≫ q = q' ≫ p` (GL26 Lemma 7.12; Mathlib order `pull q ⋙ pull p' ≅ pull p ⋙ pull q'`). -/
def lam (sq : CommSq p' q' q p) : P.pull q ⋙ P.pull p' ≅ P.pull p ⋙ P.pull q' :=
  (P.pullComp p' q).symm ≪≫ eqToIso (by rw [sq.w]) ≪≫ P.pullComp q' p

/-- The pseudofunctoriality isomorphism `ρ_□ : Rp_* Rq'_* ≅ Rq_* Rp'_*` of the commutative square
(Mathlib order `push q' ⋙ push p ≅ push p' ⋙ push q`). -/
def rho (sq : CommSq p' q' q p) : P.push q' ⋙ P.push p ≅ P.push p' ⋙ P.push q :=
  (P.pushComp q' p).symm ≪≫ eqToIso (by rw [sq.w]) ≪≫ P.pushComp p' q

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), description (2): the `^*`-`_*` base
change morphism `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` as the right mate of `λ_□` with respect to
`Lp^* ⊣ Rp_*` and `L(p')^* ⊣ Rp'_*`. -/
def theta (sq : CommSq p' q' q p) : P.push p ⋙ P.pull q ⟶ P.pull q' ⋙ P.push p' :=
  mateEquiv (P.adj p) (P.adj p') (P.lam sq).hom

section Cross

variable {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

/-- **Definition 7.14** (`def:lower_star_upper_cross_bc`): given right adjoints `Rp_* ⊣ p^×` and
`Rp'_* ⊣ (p')^×`, the `_*`-`^×` base change morphism `ξ_□ : Rq'_*(p')^× ⟶ p^× Rq_*` is the right
conjugate of `θ_□`. -/
@[paper GL26 "def:lower_star_upper_cross_bc" "abstract setting"]
def xi (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp') :
    Cp' ⋙ P.push q' ⟶ P.push q ⋙ Cp :=
  conjugateEquiv ((P.adj q').comp cp') (cp.comp (P.adj q)) (P.theta sq)

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), description (1): for invertible
`θ_□`, the `^*`-`^×` base change morphism `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` is the right mate of
`θ_□⁻¹` with respect to `Rp_* ⊣ p^×` and `Rp'_* ⊣ (p')^×`. -/
noncomputable def beta (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] : Cp ⋙ P.pull q' ⟶ P.pull q ⋙ Cp' :=
  mateEquiv cp cp' (inv (P.theta sq))

end Cross

end PullPushData

/-- A contravariant pseudofunctor `L(-)^*` on a category of spaces `S` (values `obj X`, unit and
composition isomorphisms, associativity and unit laws, written exactly as the corresponding fields
of `PullPushData`), together with functors `Rf_*` and adjunctions `Lf^* ⊣ Rf_*`.  No structure on
`R(-)_*` is given: it is induced by conjugation (`toPullPushData`). -/
structure PullPseudofunctor (S : Type u) [Category.{v} S] where
  /-- The category attached to a space. -/
  obj : S → Type u₁
  /-- The categories `obj X`. -/
  [cat : ∀ X, Category.{v₁} (obj X)]
  /-- Derived pullback `Lf^*`. -/
  pull {X Y : S} (f : X ⟶ Y) : obj Y ⥤ obj X
  /-- Derived pushforward `Rf_*`. -/
  push {X Y : S} (f : X ⟶ Y) : obj X ⥤ obj Y
  /-- `Lf^* ⊣ Rf_*`. -/
  adj {X Y : S} (f : X ⟶ Y) : pull f ⊣ push f
  /-- Unit isomorphism `L(id)^* ≅ id`. -/
  pullId (X : S) : pull (𝟙 X) ≅ 𝟭 (obj X)
  /-- Composition isomorphism `L(f ≫ g)^* ≅ Lf^* Lg^*`. -/
  pullComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f
  /-- Associativity of the composition isomorphisms of `pull`. -/
  pull_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pullComp (a ≫ b) c).hom ≫ whiskerLeft (pull c) (pullComp a b).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp a (b ≫ c)).hom ≫
        whiskerRight (pullComp b c).hom (pull a) ≫
          (Functor.associator (pull c) (pull b) (pull a)).hom
  /-- Left unitality of `pull`. -/
  pull_id_comp {X Y : S} (f : X ⟶ Y) :
    (pullComp (𝟙 X) f).hom ≫ whiskerLeft (pull f) (pullId X).hom =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pull f)).inv
  /-- Right unitality of `pull`. -/
  pull_comp_id {X Y : S} (f : X ⟶ Y) :
    (pullComp f (𝟙 Y)).hom ≫ whiskerRight (pullId Y).hom (pull f) =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pull f)).inv

attribute [instance] PullPseudofunctor.cat

variable {S : Type u} [Category.{v} S]

/-- The data `(^*, _*, ^×)` of an adjoint triple of pseudofunctors on `S` (Remark 7.23 (2), (3)):
categories `obj X`, functors `pull f`, `push f`, `cross f`, adjunctions `pull f ⊣ push f` and
`push f ⊣ cross f`, and unit and composition isomorphisms of the three pseudofunctors, **form an
adjoint triple**: the conditions on them are exactly the axioms of `AdjointTriple`
(`AdjointTriple.isAdjointTriple`, `AdjointTriple.ofIsAdjointTriple`).  That `^×` is a pseudofunctor
is not listed, since it follows from the conditions: `AdjointTriple.cross_assoc`,
`AdjointTriple.cross_id_comp` and `AdjointTriple.cross_comp_id`. -/
structure IsAdjointTriple (obj : S → Type u₁) [∀ X, Category.{v₁} (obj X)]
    (pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X) (push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X)
    (adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), push f ⊣ cross f)
    (pullId : ∀ X : S, pull (𝟙 X) ≅ 𝟭 (obj X))
    (pullComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f)
    (pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X))
    (pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g)
    (crossId : ∀ X : S, cross (𝟙 X) ≅ 𝟭 (obj X))
    (crossComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f) :
    Prop where
  /-- Associativity of the composition isomorphisms of `^*`. -/
  pull_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pullComp (a ≫ b) c).hom ≫ whiskerLeft (pull c) (pullComp a b).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp a (b ≫ c)).hom ≫
        whiskerRight (pullComp b c).hom (pull a) ≫
          (Functor.associator (pull c) (pull b) (pull a)).hom
  /-- Left unitality of `^*`. -/
  pull_id_comp {X Y : S} (f : X ⟶ Y) :
    (pullComp (𝟙 X) f).hom ≫ whiskerLeft (pull f) (pullId X).hom =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pull f)).inv
  /-- Right unitality of `^*`. -/
  pull_comp_id {X Y : S} (f : X ⟶ Y) :
    (pullComp f (𝟙 Y)).hom ≫ whiskerRight (pullId Y).hom (pull f) =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pull f)).inv
  /-- Associativity of the composition isomorphisms of `_*`. -/
  push_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
        (Functor.associator (push a) (push b) (push c)).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
        whiskerLeft (push a) (pushComp b c).hom
  /-- Left unitality of `_*`. -/
  push_id_comp {X Y : S} (f : X ⟶ Y) :
    (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv
  /-- Right unitality of `_*`. -/
  push_comp_id {X Y : S} (f : X ⟶ Y) :
    (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv
  /-- The composition isomorphisms of `^*` and `_*` are conjugate. -/
  conj_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom = (pushComp f g).inv
  /-- The unit isomorphisms of `^*` and `_*` are conjugate. -/
  conj_id (X : S) : conjugateEquiv Adjunction.id (adj (𝟙 X)) (pullId X).hom = (pushId X).inv
  /-- The composition isomorphisms of `_*` and `^×` are conjugate. -/
  conjCross_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((adjCross f).comp (adjCross g)) (adjCross (f ≫ g)) (pushComp f g).hom =
      (crossComp f g).inv
  /-- The unit isomorphisms of `_*` and `^×` are conjugate. -/
  conjCross_id (X : S) :
    conjugateEquiv Adjunction.id (adjCross (𝟙 X)) (pushId X).hom = (crossId X).inv

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries.ObjectProperty

open CategoryTheory CategoryTheory.Limits

universe w v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- GL26's `⟨S⟩‾` (Section 2.1): the intersection of all triangulated, isomorphism-closed properties
closed under `w`-small coproducts that contain `P`.  By `le_localizingClosure`,
`localizingClosure_le` and the instances of
`library/TriangulatedCategories/Generation/CompactGeneration.lean` it is the smallest localizing
subcategory containing `P`. -/
def localizingClosure (P : CategoryTheory.ObjectProperty C) :
    CategoryTheory.ObjectProperty C := fun X ↦
  ∀ (Q : CategoryTheory.ObjectProperty C), Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
    (∀ (J : Type w), Q.IsClosedUnderColimitsOfShape (Discrete J)) → P ≤ Q → Q X

end DCAG.CategoricalPreliminaries.ObjectProperty
