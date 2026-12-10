/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Tags.Attribute
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Tactic.TFAE

/-!
# The definitions of the categorical preliminaries that the statements of [GL26] use

The vocabulary of the results of [GL26] stated in `Preprints/GL26.lean` from this subject:
mates of adjunctions, the conditions of Lemma 7.4, equivalences and representable full
faithfulness in a bicategory, essentially dense functors, trinatural and transnatural
transformations, and transadjunctions.  It holds definitions only; their API is in the files of
their subjects, which import this one.

## Main definitions

* `RelativeFM.mate`: the right mate of a 2-cell with respect to two adjunctions of functors
  (Lemma 7.2 (2)).
* `RelativeFM.CounitSquare`, `RelativeFM.UnitSquare`, `RelativeFM.HomLadder`: conditions (2), (3)
  and (4) of Lemma 7.4, for functors; `RelativeFM.Bicategorical.CounitSquare`,
  `RelativeFM.Bicategorical.UnitSquare`: conditions (2) and (3), in a bicategory.
* `RelativeFM.Bicategorical.IsEquivalence`,
  `RelativeFM.Bicategorical.RepresentablyFullyFaithful`: the conditions of Lemma-Definition 7.10.
* `RelativeFM.Bicategorical.unitsComparison`: the comparison `β = (Gε) ∘ (η'G)` of two
  adjunctions (Lemma C.1 (2)).
* `RelativeFM.IsEssentiallyDense`: essentially dense functors (§2.1).
* `RelativeFM.Trinatural`, `RelativeFM.Trinatural.isoLocus`: trinatural transformations and the
  objects where they are isomorphisms (Lemma 2.3).
* `RelativeFM.Trans.idIso`, `RelativeFM.Trans.compIso`, `RelativeFM.Trans.IsTransnatural`,
  `RelativeFM.Trans.UnitTransnatural`, `RelativeFM.Trans.CounitTransnatural`,
  `RelativeFM.Trans.IsTransAdjunction`: categories with translation (Definition B.1) and
  transadjunctions (Lemma B.4).
* `RelativeFM.IsTrinatural`, `RelativeFM.IsTrinaturalTriangulated`: trinatural transformations
  (Definition B.6).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public section

namespace RelativeFM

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

end RelativeFM

namespace RelativeFM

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

end RelativeFM

namespace RelativeFM.Bicategorical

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

end RelativeFM.Bicategorical

namespace RelativeFM.Bicategorical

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

end RelativeFM.Bicategorical

namespace RelativeFM.Bicategorical

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- The paper's `β = (Gε) ∘ (η'G)` (Lemma C.1 (2), `cmp:lem:units`) for adjunctions
`adj = (η, ε) : f ⊣ g` and `adj' = (η', ε') : f ⊣ g'` in a bicategory; for `g' = g` it is the
comparison of two adjunction structures on `f ⊣ g`.  (Lemma-Definition 7.10 uses it for
`g' ≠ g`.) -/
def unitsComparison (adj : CategoryTheory.Bicategory.Adjunction f g)
    (adj' : CategoryTheory.Bicategory.Adjunction f g') : g ⟶ g' :=
  (ρ_ g).inv ≫ g ◁ adj'.unit ≫ (α_ g f g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom

end RelativeFM.Bicategorical

namespace RelativeFM

open CategoryTheory Limits Pretriangulated
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
  [Preadditive D] [Preadditive E]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E]

/-- **Essentially dense functors** (GL26 §2.1, `main.tex` l. 577): `L : C ⥤ D` is
essentially dense if for every object `Y` of `D` there is an object `X` of `C` with
`Y ∈ ⟨L(X)⟩₁`, where `⟨S⟩₁ = add(S)` (GL26 §2.1) is the closure of `S` under shifts, finite
coproducts and direct summands, Mathlib's
`(ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0`. -/
def IsEssentiallyDense (L : C ⥤ D) : Prop :=
  ∀ Y : D, ∃ X : C, (ObjectProperty.singleton (L.obj X)).triangEnvelopeIter 0 Y

end RelativeFM

namespace RelativeFM

open CategoryTheory Limits Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A *trinatural transformation* between triangulated functors, i.e. a
2-morphism of the 2-category `Triang` of triangulated categories (Definition B.9).

Compared with a natural transformation `F ⟶ G`, we ask that the components be
compatible with the translation isomorphisms (`comm_shift`, equation (B.1) of the
paper) and that on every distinguished triangle the components fit into a
morphism of triangles (`triangle_lift`, equation (B.3) of the paper). -/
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

end RelativeFM

namespace RelativeFM.Trinatural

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
def isoLocus (η : Trinatural F G) : ObjectProperty C := fun X => IsIso (η.toNatTrans.app X)

end RelativeFM.Trinatural

namespace RelativeFM.Trans

open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']

/-- **Definition B.1(3)** (`def:cat_with_trans`): the compatibility isomorphism of the identity
1-morphism `(𝟭, 1_T)` of a category with translation `(C, T)`. -/
@[paper GL26 "def:cat_with_trans" "(3)"]
def idIso (T : C ⥤ C) : T ⋙ 𝟭 C ≅ 𝟭 C ⋙ T :=
  NatIso.ofComponents (fun c => Iso.refl (T.obj c)) (by intros; simp)

/-- **Definition B.1(4)** (`def:cat_with_trans`): the compatibility isomorphism of the composite
`(G, ζ)(F, ξ) = (GF, ζ_F · Gξ)` of two 1-morphisms of categories with translation. -/
@[paper GL26 "def:cat_with_trans" "(4)"]
def compIso {T : C ⥤ C} {T' : C' ⥤ C'} {T'' : C'' ⥤ C''} {F : C ⥤ C'} {G : C' ⥤ C''}
    (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T'') : T ⋙ (F ⋙ G) ≅ (F ⋙ G) ⋙ T'' :=
  NatIso.ofComponents (fun c => G.mapIso (ξ.app c) ≪≫ ζ.app (F.obj c)) (by
    intro X Y f
    have h₁ := ξ.hom.naturality f
    have h₂ := ζ.hom.naturality (F.map f)
    dsimp at h₁ h₂ ⊢
    rw [← G.map_comp_assoc, h₁, G.map_comp_assoc, h₂, assoc])

/-- **Definition B.1(5)** (`def:cat_with_trans`), diagram `diag:transnat`: a **transnatural
transformation** `(F, ξ) ⇒ (G, ζ)` is a natural transformation `α : F ⟶ G` with
`ζ ∘ α_T = T'α ∘ ξ`. -/
@[paper GL26 "def:cat_with_trans" "(5)"]
def IsTransnatural {T : C ⥤ C} {T' : C' ⥤ C'} {F G : C ⥤ C'}
    (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T ⋙ G ≅ G ⋙ T') (α : F ⟶ G) : Prop :=
  ∀ c : C, α.app (T.obj c) ≫ ζ.hom.app c = ξ.hom.app c ≫ T'.map (α.app c)

end RelativeFM.Trans

namespace RelativeFM.Trans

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

/-- Condition (5) of Lemma B.4, unit/counit form: `η` and `ε` are 2-cells of `Trans`.
Since 2-cells of `Trans` are composed as in `Cat` (Lemma B.2), the triangle identities in
`Trans` are those of `adj`; `Trans.isTransAdjunction_iff` (`Prelim/TransTwoCategory.lean`)
proves that this is equivalent to `(F, ξ) ⊣ (G, ζ)` being an adjunction in the bicategory
`Trans` with unit `η` and counit `ε`. -/
def IsTransAdjunction : Prop := UnitTransnatural adj ξ ζ ∧ CounitTransnatural adj ξ ζ

end RelativeFM.Trans

namespace RelativeFM

open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A **trinatural transformation** `(F, ξ) ⇒ (G, ζ)` (GL26, **Definition B.6**,
`def:trinat_trans`, diagram `diag:trinat`): a family of morphisms `η A : F A ⟶ G A`, not
assumed natural, such that for every distinguished triangle `A → B → C → A⟦1⟧` the ladder
between its images under `F` and `G` commutes; the last maps of the rungs are
`F h ≫ ξ_A` and `G h ≫ ζ_A`, with `ξ = F.commShiftIso 1`, `ζ = G.commShiftIso 1`.
This is the definition for functors of categories with translation out of a triangulated
category; the definition of the paper, for triangulated functors between triangulated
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
where `ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1`). -/
@[paper GL26 "def:trinat_trans"]
abbrev IsTrinaturalTriangulated [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F G : C ⥤ D) [F.CommShift ℤ]
    [G.CommShift ℤ] [_hF : F.IsTriangulated] [_hG : G.IsTriangulated]
    (η : ∀ A : C, F.obj A ⟶ G.obj A) : Prop :=
  IsTrinatural F G η

end RelativeFM
