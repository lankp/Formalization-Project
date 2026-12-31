/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/SingletonCoalgebraObj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebra

/-!
# Descent data for one morphism and coalgebras, on objects

Let `f : X ⟶ S`, let `sq` be a chosen pullback of `f` with itself with projections `p₁` and `p₂`,
and let `f^* ⊣ f_*` and `p₁^* ⊣ (p₁)_*` be adjunctions. A descent datum for the family with the
one member `f` has an object `A` over `X` and an isomorphism `θ : p₁^* A ⟶ p₂^* A`; a coalgebra
for the comonad `f^* f_*` has a morphism `a : A ⟶ f^* f_* A`. If the base change morphisms are
isomorphisms, then `θ` and `a` determine each other, and the axioms of a descent datum give those
of a coalgebra.

## Main definitions

* `CategoryTheory.Pseudofunctor.IsTransposeOf`: the relation between `a` and `θ`.
* `CategoryTheory.Pseudofunctor.descentCoalgebraMap`: the morphism `a` of a descent datum.
* `CategoryTheory.Pseudofunctor.descentDataIsoOfCoalgebraIso`: the isomorphism of descent data
  that an isomorphism of coalgebras gives.
* `CategoryTheory.Pseudofunctor.descentDoubleBaseChange`: the composite of two base change
  morphisms over the threefold fibre product.

## Main results

* `CategoryTheory.Pseudofunctor.counit_of_descentData`: the counit axiom.
* `CategoryTheory.Pseudofunctor.descentDataCoassoc_of_isTransposeOf` and
  `CategoryTheory.Pseudofunctor.coassoc_of_descentDataCoassoc`: coassociativity.

## Implementation notes

The threefold fibre product is a chosen pullback `sq'` of `p₁` with itself, so that its base
change morphism is also a `CategoryTheory.Pseudofunctor.descentBaseChange`. The file is the part
on objects of the `TODO` in Mathlib's
`Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra`.
-/

@[expose] public section

universe t v' v u' u

namespace CategoryTheory

open Opposite Bicategory Limits Pseudofunctor.LocallyDiscreteOpToCat

namespace Pseudofunctor

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {X S : C} {f : X ⟶ S} (sq : ChosenPullback f f) {ι : Type t}

/-- A descent datum `D` for a constant family `f` is isomorphic to that of `M` if there are
isomorphisms of `f^* M` with its objects that are compatible with the transition morphisms over one
chosen pullback of `f` with itself. -/
noncomputable def descentDataIsoOfCompatible
    {M : F.obj (.mk (op S))} {D : F.DescentData (fun _ : ι ↦ f)}
    (e : ∀ i, (F.map f.op.toLoc).toFunctor.obj M ≅ D.obj i)
    (he : ∀ i₁ i₂, (F.map sq.p₁.op.toLoc).toFunctor.map (e i₁).hom ≫
        D.hom (i₁ := i₁) (i₂ := i₂) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ =
      descentSquareApp sq M ≫ (F.map sq.p₂.op.toLoc).toFunctor.map (e i₂).hom) :
    (F.toDescentData (fun _ : ι ↦ f)).obj M ≅ D := by
  refine DescentData.isoMk e ?_
  intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  change (F.map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
      D.hom (i₁ := i₁) (i₂ := i₂) q f₁ f₂ hf₁ hf₂ =
    descentComparison M q f₁ f₂ hf₁ hf₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (e i₂).hom
  obtain ⟨g, h₁, h₂⟩ := sq.isPullback.exists_lift f₁ f₂ (by rw [hf₁, hf₂])
  have hq : g ≫ sq.p = q := by rw [← sq.hp₁, reassoc_of% h₁, hf₁]
  simp only [descentSquareApp_eq_descentComparison] at he
  rw [← D.pullHom_hom g sq.p q hq sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ f₁ f₂ h₁ h₂,
    ← pullHom_descentComparison M g sq.p q hq sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ f₁ f₂ h₁ h₂]
  dsimp only [pullHom]
  rw [NatTrans.naturality_assoc]
  dsimp
  rw [← Functor.map_comp_assoc, he i₁ i₂, Functor.map_comp_assoc, mapComp'_inv_naturality]
  simp only [Category.assoc]

/-- A descent datum `D` for the family with the one member `f` is isomorphic to that of `M` if there
is an isomorphism of `f^* M` with its object that is compatible with the transition morphisms over
one chosen pullback. -/
noncomputable def descentDataIsoOfCompatibleOfUnique [Unique ι]
    {M : F.obj (.mk (op S))} {D : F.DescentData (fun _ : ι ↦ f)}
    (e : (F.map f.op.toLoc).toFunctor.obj M ≅ D.obj default)
    (he : (F.map sq.p₁.op.toLoc).toFunctor.map e.hom ≫
        D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ =
      descentSquareApp sq M ≫ (F.map sq.p₂.op.toLoc).toFunctor.map e.hom) :
    (F.toDescentData (fun _ : ι ↦ f)).obj M ≅ D := by
  refine descentDataIsoOfCompatible sq
    (fun j ↦ e ≪≫ eqToIso (congrArg D.obj (Subsingleton.elim default j))) ?_
  intro i₁ i₂
  obtain rfl := Subsingleton.elim i₁ (default : ι)
  obtain rfl := Subsingleton.elim i₂ (default : ι)
  simpa using he

/-- The pullback of a composite `f₁^* a ≫ γ ≫ f₂^* b`. -/
@[reassoc]
lemma pullHom_map_comp_comp_map ⦃X₁ X₂ : C⦄ {M₁ N₁ : F.obj (.mk (op X₁))}
    {N₂ M₂ : F.obj (.mk (op X₂))} ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄ (a : M₁ ⟶ N₁)
    (γ : (F.map f₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj N₂)
    (b : N₂ ⟶ M₂) ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom ((F.map f₁.op.toLoc).toFunctor.map a ≫ γ ≫
        (F.map f₂.op.toLoc).toFunctor.map b) g gf₁ gf₂ hgf₁ hgf₂ =
      (F.map gf₁.op.toLoc).toFunctor.map a ≫ pullHom γ g gf₁ gf₂ hgf₁ hgf₂ ≫
        (F.map gf₂.op.toLoc).toFunctor.map b := by
  dsimp only [pullHom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← mapComp'_hom_naturality_assoc, mapComp'_inv_naturality]

/-- The pullback of a composite is the composite of the pullbacks. -/
@[reassoc]
lemma pullHom_comp ⦃X₁ X₂ X₃ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃M₃ : F.obj (.mk (op X₃))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄ ⦃f₃ : Y ⟶ X₃⦄
    (α : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (β : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) (hgf₃ : g ≫ f₃ = gf₃) :
    pullHom (α ≫ β) g gf₁ gf₃ hgf₁ hgf₃ =
      pullHom α g gf₁ gf₂ hgf₁ hgf₂ ≫ pullHom β g gf₂ gf₃ hgf₂ hgf₃ := by
  dsimp only [pullHom]
  simp only [Functor.map_comp, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

/-- The pullback of `f₁^* x` along `g` is `(g ≫ f₁)^* x`. -/
lemma pullHom_map ⦃X₁ : C⦄ ⦃M₁ N₁ : F.obj (.mk (op X₁))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄
    (x : M₁ ⟶ N₁) ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (hgf₁ : g ≫ f₁ = gf₁) :
    pullHom ((F.map f₁.op.toLoc).toFunctor.map x) g gf₁ gf₁ hgf₁ hgf₁ =
      (F.map gf₁.op.toLoc).toFunctor.map x := by
  dsimp only [pullHom]
  simp only [← Functor.comp_map]
  exact mapComp'_naturality_2 F f₁.op.toLoc g.op.toLoc gf₁.op.toLoc _ x

/-- The canonical isomorphisms between the inverse images of `f^* M` along three morphisms satisfy
the cocycle condition. -/
@[reassoc]
lemma descentComparison_comp (M : F.obj (.mk (op S))) ⦃Y : C⦄ (q : Y ⟶ S)
    (f₁ f₂ f₃ : Y ⟶ X) (hf₁ : f₁ ≫ f = q) (hf₂ : f₂ ≫ f = q) (hf₃ : f₃ ≫ f = q) :
    descentComparison M q f₁ f₂ hf₁ hf₂ ≫ descentComparison M q f₂ f₃ hf₂ hf₃ =
      descentComparison M q f₁ f₃ hf₁ hf₃ := by
  rw [← ofObj_hom_eq_descentComparison (ι := Unit) M q () (),
    ← ofObj_hom_eq_descentComparison (ι := Unit) M q () (),
    ← ofObj_hom_eq_descentComparison (ι := Unit) M q () ()]
  exact (DescentData.ofObj (f := fun _ : Unit ↦ f) M).hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃

/-- The canonical isomorphism between an inverse image of `f^* M` and itself is the identity. -/
@[simp]
lemma descentComparison_self (M : F.obj (.mk (op S))) ⦃Y : C⦄ (q : Y ⟶ S)
    (g : Y ⟶ X) (hg : g ≫ f = q) :
    descentComparison M q g g hg hg = 𝟙 _ := by
  rw [← ofObj_hom_eq_descentComparison (ι := Unit) M q () ()]
  exact (DescentData.ofObj (f := fun _ : Unit ↦ f) M).hom_self q g hg

/-- The canonical morphism `p₂^* f^* M ⟶ p₁^* f^* M` is a right inverse of `descentSquareApp`. -/
private lemma descentSquareApp_comp_descentComparison (M : F.obj (.mk (op S))) :
    descentSquareApp sq M ≫ descentComparison M sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁ = 𝟙 _ := by
  rw [descentSquareApp_eq_descentComparison, descentComparison_comp, descentComparison_self]

/-- The canonical morphism `p₂^* f^* M ⟶ p₁^* f^* M` is a left inverse of `descentSquareApp`. -/
private lemma descentComparison_comp_descentSquareApp (M : F.obj (.mk (op S))) :
    descentComparison M sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁ ≫ descentSquareApp sq M = 𝟙 _ := by
  rw [descentSquareApp_eq_descentComparison, descentComparison_comp, descentComparison_self]

section Coalgebra

variable {Rf : F.obj (.mk (op X)) ⥤ F.obj (.mk (op S))}
  (adj : (F.map f.op.toLoc).toFunctor ⊣ Rf)
  {Rp : F.obj (.mk (op sq.pullback)) ⥤ F.obj (.mk (op X))}
  (adjp : (F.map sq.p₁.op.toLoc).toFunctor ⊣ Rp)

/-- The transpose along `p₁^* ⊣ (p₁)_*` of the composite `p₁^* A ⟶ p₁^* f^* f_* A ≅ p₂^* f^* f_* A ⟶
p₂^* A` given by `a : A ⟶ f^* f_* A` is `a` followed by the base change morphism. -/
lemma unit_comp_map_descentSquareApp_counit {A : F.obj (.mk (op X))}
    (a : A ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj A)) :
    adjp.unit.app A ≫ Rp.map ((F.map sq.p₁.op.toLoc).toFunctor.map a ≫
        descentSquareApp sq (Rf.obj A) ≫
          (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app A)) =
      a ≫ (descentBaseChange sq adj adjp).app A := by
  have hun := adjp.unit.naturality a
  dsimp at hun
  have hnat := (descentBaseChange sq adj adjp).naturality (adj.counit.app A)
  dsimp at hnat
  simp only [Functor.map_comp]
  rw [← reassoc_of% hun, ← reassoc_of% (unit_descentBaseChange sq adj adjp (Rf.obj A)),
    ← hnat, ← Functor.map_comp_assoc, adj.right_triangle_components, Functor.map_id,
    Category.id_comp]

/-- The morphism `θ : p₁^* A ⟶ p₂^* A` is the composite `p₁^* A ⟶ p₁^* f^* f_* A ≅ p₂^* f^* f_* A ⟶
p₂^* A` given by `a : A ⟶ f^* f_* A` and the counit. -/
def IsTransposeOf {A : F.obj (.mk (op X))}
    (a : A ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj A))
    (θ : (F.map sq.p₁.op.toLoc).toFunctor.obj A ⟶
      (F.map sq.p₂.op.toLoc).toFunctor.obj A) : Prop :=
  (F.map sq.p₁.op.toLoc).toFunctor.map a ≫ descentSquareApp sq (Rf.obj A) ≫
    (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app A) = θ

/-- The morphism `θ` is the one given by `a` if and only if `a` followed by the base change morphism
is the transpose of `θ`. -/
lemma isTransposeOf_iff_descentBaseChange_app_eq {A : F.obj (.mk (op X))}
    {a : A ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj A)}
    {θ : (F.map sq.p₁.op.toLoc).toFunctor.obj A ⟶
      (F.map sq.p₂.op.toLoc).toFunctor.obj A} :
    IsTransposeOf sq adj a θ ↔
      a ≫ (descentBaseChange sq adj adjp).app A = adjp.unit.app A ≫ Rp.map θ := by
  rw [IsTransposeOf, ← (adjp.homEquiv _ _).apply_eq_iff_eq, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit, unit_comp_map_descentSquareApp_counit]

include adjp in
/-- If `θ` is given by `a`, then a morphism `e : f^* M ⟶ A` of coalgebras is compatible with `θ` and
the canonical isomorphism `p₁^* f^* M ≅ p₂^* f^* M`. -/
lemma descentSquareApp_comm_of_coalgebraHom {M : F.obj (.mk (op S))} {A : F.obj (.mk (op X))}
    {θ : (F.map sq.p₁.op.toLoc).toFunctor.obj A ⟶ (F.map sq.p₂.op.toLoc).toFunctor.obj A}
    {a : A ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj A)}
    (ha : IsTransposeOf sq adj a θ)
    (e : (F.map f.op.toLoc).toFunctor.obj M ⟶ A)
    (he : (F.map f.op.toLoc).toFunctor.map (adj.unit.app M) ≫
        (F.map f.op.toLoc).toFunctor.map (Rf.map e) = e ≫ a) :
    (F.map sq.p₁.op.toLoc).toFunctor.map e ≫ θ =
      descentSquareApp sq M ≫ (F.map sq.p₂.op.toLoc).toFunctor.map e := by
  replace ha := (isTransposeOf_iff_descentBaseChange_app_eq sq adj adjp).1 ha
  have hnat := (descentBaseChange sq adj adjp).naturality e
  dsimp at hnat
  have hun := adjp.unit.naturality e
  dsimp at hun
  have hL : adjp.unit.app ((F.map f.op.toLoc).toFunctor.obj M) ≫
        Rp.map ((F.map sq.p₁.op.toLoc).toFunctor.map e) ≫ Rp.map θ =
      e ≫ a ≫ (descentBaseChange sq adj adjp).app A := by
    conv_lhs => rw [← Category.assoc, ← hun, Category.assoc, ← ha]
  have hR : adjp.unit.app ((F.map f.op.toLoc).toFunctor.obj M) ≫
        Rp.map (descentSquareApp sq M) ≫ Rp.map ((F.map sq.p₂.op.toLoc).toFunctor.map e) =
      e ≫ a ≫ (descentBaseChange sq adj adjp).app A := by
    conv_lhs => rw [← Category.assoc, ← unit_descentBaseChange sq adj adjp M, Category.assoc,
      ← hnat, ← Category.assoc, he, Category.assoc]
  rw [← (adjp.homEquiv _ _).apply_eq_iff_eq, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp, hL, hR]

include adjp in
/-- Let the transition morphism of a descent datum `D` for the family with the one member `f` be
given by `a`. An isomorphism of `f^* M` with the object of `D` that respects `a` gives an
isomorphism of descent data. -/
noncomputable def descentDataIsoOfCoalgebraIso [Unique ι]
    {D : F.DescentData (fun _ : ι ↦ f)} {M : F.obj (.mk (op S))}
    {a : D.obj default ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj (D.obj default))}
    (ha : IsTransposeOf sq adj a
      (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂))
    (e : (F.map f.op.toLoc).toFunctor.obj M ≅ D.obj default)
    (he : (F.map f.op.toLoc).toFunctor.map (adj.unit.app M) ≫
      (F.map f.op.toLoc).toFunctor.map (Rf.map e.hom) = e.hom ≫ a) :
    (F.toDescentData (fun _ : ι ↦ f)).obj M ≅ D :=
  descentDataIsoOfCompatibleOfUnique sq e
    (descentSquareApp_comm_of_coalgebraHom sq adj adjp ha e.hom he)

/-- If the transition morphism of a descent datum over the chosen pullback is given by `a`, then so
is the transition morphism `D.hom q u v` for every pair of morphisms `u` and `v` that factors
through the chosen pullback. -/
lemma hom_eq_of_isTransposeOf [Unique ι] (D : F.DescentData (fun _ : ι ↦ f))
    {a : D.obj default ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj (D.obj default))}
    (ha : IsTransposeOf sq adj a (D.hom sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂))
    ⦃Z : C⦄ (l : Z ⟶ sq.pullback) (q : Z ⟶ S) (u v : Z ⟶ X)
    (hq : l ≫ sq.p = q) (hu : l ≫ sq.p₁ = u) (hv : l ≫ sq.p₂ = v)
    (hu' : u ≫ f = q) (hv' : v ≫ f = q) :
    (F.map u.op.toLoc).toFunctor.map a ≫
        descentComparison (Rf.obj (D.obj default)) q u v hu' hv' ≫
        (F.map v.op.toLoc).toFunctor.map (adj.counit.app (D.obj default)) =
      D.hom (i₁ := default) (i₂ := default) q u v hu' hv' := by
  have h2 := congrArg (fun φ ↦ pullHom φ l u v hu hv) ha
  rwa [pullHom_map_comp_comp_map, descentSquareApp_eq_descentComparison,
    pullHom_descentComparison _ l sq.p q hq sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ u v hu hv,
    D.pullHom_hom l sq.p q hq sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ u v hu hv] at h2

/-- If the transition morphism of a descent datum for the family with the one member `f` is given by
`a`, then `a ≫ ε = 𝟙`. -/
lemma counit_of_descentData [Unique ι] (D : F.DescentData (fun _ : ι ↦ f))
    {a : D.obj default ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj (D.obj default))}
    (ha : IsTransposeOf sq adj a
      (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂)) :
    a ≫ adj.counit.app (D.obj default) = 𝟙 _ := by
  obtain ⟨Δ, hΔ₁, hΔ₂⟩ := sq.isPullback.exists_lift (𝟙 X) (𝟙 X) rfl
  have hΔ : Δ ≫ sq.p = f := by rw [← sq.hp₁, reassoc_of% hΔ₁]
  have h2 := hom_eq_of_isTransposeOf sq adj D ha Δ f (𝟙 X) (𝟙 X) hΔ hΔ₁ hΔ₂ (by simp) (by simp)
  rw [descentComparison_self, Category.id_comp, ← Functor.map_comp,
    D.hom_self f (𝟙 X) (by simp)] at h2
  have hid : ((𝟙 X).op.toLoc : LocallyDiscrete.mk (op X) ⟶ _) = 𝟙 _ := by simp
  have hiso : IsIso ((Cat.Hom.toNatIso
      (F.mapId' ((𝟙 X).op.toLoc) hid)).hom.app (D.obj default)) := inferInstance
  rw [Cat.Hom.toNatIso_hom] at hiso
  rw [← cancel_epi ((F.mapId' ((𝟙 X).op.toLoc) hid).hom.toNatTrans.app (D.obj default)),
    ← mapId'_hom_naturality, h2]
  simp

/-- Let `θ` be given by `a`, and let the base change morphism at `f^* f_* A` be an isomorphism. If
`a` is compatible with `θ` and the canonical isomorphism `p₁^* f^* f_* A ≅ p₂^* f^* f_* A`, then `a`
is coassociative. The object `Z` is `f^* f_* A` up to an equality. -/
lemma coassoc_of_descentDataCoassoc {A : F.obj (.mk (op X))}
    {θ : (F.map sq.p₁.op.toLoc).toFunctor.obj A ⟶ (F.map sq.p₂.op.toLoc).toFunctor.obj A}
    {a : A ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj A)}
    (ha : IsTransposeOf sq adj a θ)
    {Z : F.obj (.mk (op X))} (hZ : (F.map f.op.toLoc).toFunctor.obj (Rf.obj A) = Z)
    (hiso : IsIso ((descentBaseChange sq adj adjp).app Z))
    (hco : (F.map sq.p₁.op.toLoc).toFunctor.map a ≫ descentSquareApp sq (Rf.obj A) =
      θ ≫ (F.map sq.p₂.op.toLoc).toFunctor.map a) :
    a ≫ (F.map f.op.toLoc).toFunctor.map (adj.unit.app (Rf.obj A)) =
      a ≫ (F.map f.op.toLoc).toFunctor.map (Rf.map a) := by
  subst hZ
  replace ha := (isTransposeOf_iff_descentBaseChange_app_eq sq adj adjp).1 ha
  have hnat := (descentBaseChange sq adj adjp).naturality a
  dsimp at hnat
  have hun := adjp.unit.naturality a
  dsimp at hun
  have hmono : Mono ((descentBaseChange sq adj adjp).app
    ((F.map f.op.toLoc).toFunctor.obj (Rf.obj A))) := inferInstance
  rw [← cancel_mono ((descentBaseChange sq adj adjp).app
    ((F.map f.op.toLoc).toFunctor.obj (Rf.obj A))), Category.assoc, Category.assoc,
    unit_descentBaseChange sq adj adjp (Rf.obj A), hnat, reassoc_of% hun, reassoc_of% ha,
    ← Functor.map_comp, ← Functor.map_comp, hco]

/-- The morphism `A ⟶ f^* f_* A` that gives the transition morphism of a descent datum with object
`A` for the family with the one member `f`, when the base change morphism at `A` is an isomorphism.
-/
noncomputable def descentCoalgebraMap [Unique ι] (D : F.DescentData (fun _ : ι ↦ f))
    [IsIso ((descentBaseChange sq adj adjp).app (D.obj default))] :
    D.obj default ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj (D.obj default)) :=
  (adjp.unit.app (D.obj default) ≫ Rp.map
      (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂)) ≫
    inv ((descentBaseChange sq adj adjp).app (D.obj default))

/-- The morphism `descentCoalgebraMap` followed by the base change morphism is the transpose of the
transition morphism. -/
@[simp]
lemma descentCoalgebraMap_comp_descentBaseChange [Unique ι]
    (D : F.DescentData (fun _ : ι ↦ f))
    [IsIso ((descentBaseChange sq adj adjp).app (D.obj default))] :
    descentCoalgebraMap sq adj adjp D ≫ (descentBaseChange sq adj adjp).app (D.obj default) =
      adjp.unit.app (D.obj default) ≫ Rp.map
        (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂) := by
  rw [descentCoalgebraMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The transition morphism of `D` over the chosen pullback is given by `descentCoalgebraMap`. -/
lemma isTransposeOf_descentCoalgebraMap [Unique ι] (D : F.DescentData (fun _ : ι ↦ f))
    [IsIso ((descentBaseChange sq adj adjp).app (D.obj default))] :
    IsTransposeOf sq adj (descentCoalgebraMap sq adj adjp D)
      (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂) :=
  (isTransposeOf_iff_descentBaseChange_app_eq sq adj adjp).2
    (descentCoalgebraMap_comp_descentBaseChange sq adj adjp D)

/-- The transition morphism of a descent datum over the chosen pullback is given by some morphism `A
⟶ f^* f_* A`. -/
theorem exists_isTransposeOf [Unique ι] (D : F.DescentData (fun _ : ι ↦ f))
    [IsIso ((descentBaseChange sq adj adjp).app (D.obj default))] :
    ∃ a : D.obj default ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj (D.obj default)),
      IsTransposeOf sq adj a
        (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂) :=
  ⟨_, isTransposeOf_descentCoalgebraMap sq adj adjp D⟩

/-- The inverse image along `p₁` of the base change morphism, followed by the counit of `p₁^* ⊣
(p₁)_*`, is the canonical isomorphism followed by the inverse image along `p₂` of the counit of `f^*
⊣ f_*`. -/
lemma counit_descentBaseChange (A : F.obj (.mk (op X))) :
    (F.map sq.p₁.op.toLoc).toFunctor.map ((descentBaseChange sq adj adjp).app A) ≫
        adjp.counit.app ((F.map sq.p₂.op.toLoc).toFunctor.obj A) =
      descentSquareApp sq (Rf.obj A) ≫
        (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app A) :=
  mateEquiv_counit adj adjp (descentSquare sq) A

section Triple

variable (sq' : ChosenPullback sq.p₁ sq.p₁)
  {Rs : F.obj (.mk (op sq'.pullback)) ⥤ F.obj (.mk (op sq.pullback))}
  (adjs : (F.map sq'.p₁.op.toLoc).toFunctor ⊣ Rs)

/-- For chosen pullbacks `sq` of `f` with itself and `sq'` of `p₁` with itself, with projections
`s₁` and `s₂`, the composite `p₂^* f^* f_* A ≅ p₁^* f^* f_* A ⟶ p₁^* (p₁)_* p₂^* A ⟶ (s₁)_* s₂^*
p₂^* A` of base change morphisms. -/
noncomputable def descentDoubleBaseChange (A : F.obj (.mk (op X))) :
    (F.map sq.p₂.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj (Rf.obj A)) ⟶
      Rs.obj ((F.map sq'.p₂.op.toLoc).toFunctor.obj
        ((F.map sq.p₂.op.toLoc).toFunctor.obj A)) :=
  descentComparison (Rf.obj A) sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁ ≫
    (F.map sq.p₁.op.toLoc).toFunctor.map ((descentBaseChange sq adj adjp).app A) ≫
    (descentBaseChange sq' adjp adjs).app ((F.map sq.p₂.op.toLoc).toFunctor.obj A)

/-- A composite of inverse images along the two projections of the threefold fibre product is, up to
the canonical isomorphisms, the composite of two pullbacks of morphisms. -/
lemma map_comp_descentSquareApp_comp_map {A N A' : F.obj (.mk (op X))}
    (u : (F.map sq.p₁.op.toLoc).toFunctor.obj A ⟶ (F.map sq.p₁.op.toLoc).toFunctor.obj N)
    (v : (F.map sq.p₁.op.toLoc).toFunctor.obj N ⟶ (F.map sq.p₂.op.toLoc).toFunctor.obj A') :
    (F.map sq'.p₁.op.toLoc).toFunctor.map u ≫ descentSquareApp sq' N ≫
        (F.map sq'.p₂.op.toLoc).toFunctor.map v =
      (F.mapComp' sq.p₁.op.toLoc sq'.p₁.op.toLoc sq'.p.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, sq'.hp₁])).inv.toNatTrans.app A ≫
        (pullHom u sq'.p₁ sq'.p sq'.p sq'.hp₁ sq'.hp₁ ≫
          pullHom v sq'.p₂ sq'.p (sq'.p₂ ≫ sq.p₂) sq'.hp₂ rfl) ≫
        (F.mapComp' sq.p₂.op.toLoc sq'.p₂.op.toLoc (sq'.p₂ ≫ sq.p₂).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app A' := by
  dsimp only [pullHom, descentSquareApp, descentPullbackIso₁, descentPullbackIso₂]
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
  simp

/-- The transpose of `descentDoubleBaseChange` along `s₁^* ⊣ (s₁)_*`. -/
lemma map_descentDoubleBaseChange_comp_counit (A : F.obj (.mk (op X))) :
    (F.map sq'.p₁.op.toLoc).toFunctor.map (descentDoubleBaseChange sq adj adjp sq' adjs A) ≫
        adjs.counit.app ((F.map sq'.p₂.op.toLoc).toFunctor.obj
          ((F.map sq.p₂.op.toLoc).toFunctor.obj A)) =
      (F.map sq'.p₁.op.toLoc).toFunctor.map
          (descentComparison (Rf.obj A) sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁) ≫
        descentSquareApp sq' ((F.map f.op.toLoc).toFunctor.obj (Rf.obj A)) ≫
        (F.map sq'.p₂.op.toLoc).toFunctor.map
          (descentSquareApp sq (Rf.obj A) ≫
            (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app A)) := by
  rw [descentDoubleBaseChange, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    counit_descentBaseChange sq' adjp adjs ((F.map sq.p₂.op.toLoc).toFunctor.obj A),
    descentSquareApp_naturality_assoc sq'
      (M := (F.map f.op.toLoc).toFunctor.obj (Rf.obj A))
      (N := Rp.obj ((F.map sq.p₂.op.toLoc).toFunctor.obj A))
      ((descentBaseChange sq adj adjp).app A),
    ← Functor.map_comp, counit_descentBaseChange sq adj adjp A]

/-- The pullback along `s₂` of the composite `p₁^* f^* f_* A ≅ p₂^* f^* f_* A ⟶ p₂^* A`. -/
private lemma pullHom_descentSquareApp_comp_map_counit (A : F.obj (.mk (op X)))
    (hq : (sq'.p₂ ≫ sq.p₂) ≫ f = sq'.p ≫ f) :
    pullHom (descentSquareApp sq (Rf.obj A) ≫
        (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app A))
        sq'.p₂ sq'.p (sq'.p₂ ≫ sq.p₂) sq'.hp₂ rfl =
      descentComparison (Rf.obj A) (sq'.p ≫ f) sq'.p (sq'.p₂ ≫ sq.p₂) rfl hq ≫
        (F.map (sq'.p₂ ≫ sq.p₂).op.toLoc).toFunctor.map (adj.counit.app A) := by
  rw [pullHom_comp (gf₂ := sq'.p₂ ≫ sq.p₂) (hgf₂ := rfl), pullHom_map,
    descentSquareApp_eq_descentComparison,
    pullHom_descentComparison _ sq'.p₂ sq.p (sq'.p ≫ f)
      (by rw [← sq.hp₁, reassoc_of% sq'.hp₂]) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂
      sq'.p (sq'.p₂ ≫ sq.p₂) sq'.hp₂ rfl]

/-- If both base change morphisms are isomorphisms, then two morphisms `p₁^* A ⟶ p₂^* f^* f_* A` are
equal when they agree over the threefold fibre product. -/
private lemma eq_of_pullHom_comp_descentComparison_eq {A : F.obj (.mk (op X))}
    [IsIso ((descentBaseChange sq adj adjp).app A)]
    [IsIso ((descentBaseChange sq' adjp adjs).app ((F.map sq.p₂.op.toLoc).toFunctor.obj A))]
    {x y : (F.map sq.p₁.op.toLoc).toFunctor.obj A ⟶
      (F.map sq.p₂.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj (Rf.obj A))}
    (h : pullHom (x ≫ descentComparison (Rf.obj A) sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁)
          sq'.p₁ sq'.p sq'.p sq'.hp₁ sq'.hp₁ ≫
        pullHom (descentSquareApp sq (Rf.obj A) ≫
          (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app A))
          sq'.p₂ sq'.p (sq'.p₂ ≫ sq.p₂) sq'.hp₂ rfl =
      pullHom (y ≫ descentComparison (Rf.obj A) sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁)
          sq'.p₁ sq'.p sq'.p sq'.hp₁ sq'.hp₁ ≫
        pullHom (descentSquareApp sq (Rf.obj A) ≫
          (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app A))
          sq'.p₂ sq'.p (sq'.p₂ ≫ sq.p₂) sq'.hp₂ rfl) :
    x = y := by
  have : IsIso (descentComparison (Rf.obj A) sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁) :=
    ⟨descentSquareApp sq (Rf.obj A), descentComparison_comp_descentSquareApp sq _,
      descentSquareApp_comp_descentComparison sq _⟩
  have : IsIso (descentDoubleBaseChange sq adj adjp sq' adjs A) := by
    dsimp only [descentDoubleBaseChange]
    infer_instance
  rw [← cancel_mono (descentDoubleBaseChange sq adj adjp sq' adjs A)]
  apply (adjs.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  conv_lhs => rw [Functor.map_comp, Category.assoc,
    map_descentDoubleBaseChange_comp_counit, ← Functor.map_comp_assoc,
    map_comp_descentSquareApp_comp_map]
  conv_rhs => rw [Functor.map_comp, Category.assoc,
    map_descentDoubleBaseChange_comp_counit, ← Functor.map_comp_assoc,
    map_comp_descentSquareApp_comp_map]
  rw [h]

/-- Over the threefold fibre product, the composite of the first two transition morphisms of a
descent datum is the transition morphism between the outer projections. -/
private lemma pullHom_hom_comp_map_comp_descentComparison [Unique ι]
    (D : F.DescentData (fun _ : ι ↦ f))
    {a : D.obj default ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj (D.obj default))}
    (ha : IsTransposeOf sq adj a (D.hom sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂))
    (hq1 : (sq'.p₁ ≫ sq.p₂) ≫ f = sq'.p ≫ f) (hq2 : (sq'.p₂ ≫ sq.p₂) ≫ f = sq'.p ≫ f) :
    pullHom ((D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ ≫
            (F.map sq.p₂.op.toLoc).toFunctor.map a) ≫
          descentComparison (Rf.obj (D.obj default)) sq.p sq.p₂ sq.p₁ sq.hp₂ sq.hp₁)
          sq'.p₁ sq'.p sq'.p sq'.hp₁ sq'.hp₁ ≫
        pullHom (descentSquareApp sq (Rf.obj (D.obj default)) ≫
          (F.map sq.p₂.op.toLoc).toFunctor.map (adj.counit.app (D.obj default)))
          sq'.p₂ sq'.p (sq'.p₂ ≫ sq.p₂) sq'.hp₂ rfl =
      D.hom (i₁ := default) (i₂ := default) (sq'.p ≫ f) sq'.p (sq'.p₂ ≫ sq.p₂) rfl hq2 := by
  have hp1 : sq'.p₁ ≫ sq.p = sq'.p ≫ f := by rw [← sq.hp₁, reassoc_of% sq'.hp₁]
  obtain ⟨l, hl₁, hl₂⟩ := sq.isPullback.exists_lift (sq'.p₁ ≫ sq.p₂) (sq'.p₂ ≫ sq.p₂)
    (by rw [hq1, hq2])
  have hlp : l ≫ sq.p = sq'.p ≫ f := by
    rw [← sq.hp₁, reassoc_of% hl₁, ← Category.assoc, hq1]
  have T12 := hom_eq_of_isTransposeOf sq adj D ha l (sq'.p ≫ f) (sq'.p₁ ≫ sq.p₂)
    (sq'.p₂ ≫ sq.p₂) hlp hl₁ hl₂ hq1 hq2
  have hQ := pullHom_descentSquareApp_comp_map_counit sq adj sq' (D.obj default) hq2
  rw [Category.assoc, pullHom_comp (gf₂ := sq'.p₁ ≫ sq.p₂) (hgf₂ := rfl),
    D.pullHom_hom sq'.p₁ sq.p (sq'.p ≫ f) hp1 sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ sq'.p
      (sq'.p₁ ≫ sq.p₂) sq'.hp₁ rfl,
    pullHom_comp (gf₂ := sq'.p₁ ≫ sq.p₂) (hgf₂ := rfl), pullHom_map,
    pullHom_descentComparison _ sq'.p₁ sq.p (sq'.p ≫ f) hp1 sq.p₂ sq.p₁ sq.hp₂ sq.hp₁
      (sq'.p₁ ≫ sq.p₂) sq'.p rfl sq'.hp₁, hQ]
  simp only [Category.assoc]
  rw [descentComparison_comp_assoc (Rf.obj (D.obj default)) (sq'.p ≫ f) (sq'.p₁ ≫ sq.p₂) sq'.p
    (sq'.p₂ ≫ sq.p₂) hq1 rfl hq2, T12]
  exact D.hom_comp (sq'.p ≫ f) sq'.p (sq'.p₁ ≫ sq.p₂) (sq'.p₂ ≫ sq.p₂) rfl hq1 hq2

/-- Let the transition morphism of a descent datum `D` for the family with the one member `f` be
given by `a`, and let the base change morphisms of `sq` and `sq'` be isomorphisms at the object of
`D` and at its inverse image along `p₂`. Then `a` is compatible with the transition morphism and the
canonical isomorphism `p₁^* f^* f_* A ≅ p₂^* f^* f_* A`. -/
theorem descentDataCoassoc_of_isTransposeOf [Unique ι] (D : F.DescentData (fun _ : ι ↦ f))
    {a : D.obj default ⟶ (F.map f.op.toLoc).toFunctor.obj (Rf.obj (D.obj default))}
    (ha : IsTransposeOf sq adj a (D.hom sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂))
    (h₁ : IsIso ((descentBaseChange sq adj adjp).app (D.obj default)))
    (h₂ : IsIso ((descentBaseChange sq' adjp adjs).app
      ((F.map sq.p₂.op.toLoc).toFunctor.obj (D.obj default)))) :
    (F.map sq.p₁.op.toLoc).toFunctor.map a ≫ descentSquareApp sq (Rf.obj (D.obj default)) =
      D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ ≫
        (F.map sq.p₂.op.toLoc).toFunctor.map a := by
  have := h₁
  have := h₂
  have hq1 : (sq'.p₁ ≫ sq.p₂) ≫ f = sq'.p ≫ f := by
    rw [Category.assoc, sq.hp₂, ← sq.hp₁, ← Category.assoc, sq'.hp₁]
  have hq2 : (sq'.p₂ ≫ sq.p₂) ≫ f = sq'.p ≫ f := by
    rw [Category.assoc, sq.hp₂, ← sq.hp₁, ← Category.assoc, sq'.hp₂]
  have hp2 : sq'.p₂ ≫ sq.p = sq'.p ≫ f := by rw [← sq.hp₁, reassoc_of% sq'.hp₂]
  have T02 := hom_eq_of_isTransposeOf sq adj D ha sq'.p₂ (sq'.p ≫ f) sq'.p
    (sq'.p₂ ≫ sq.p₂) hp2 sq'.hp₂ rfl rfl hq2
  have hQ := pullHom_descentSquareApp_comp_map_counit sq adj sq' (D.obj default) hq2
  refine eq_of_pullHom_comp_descentComparison_eq sq adj adjp sq' adjs (Eq.trans ?_
    (pullHom_hom_comp_map_comp_descentComparison sq adj sq' D ha hq1 hq2).symm)
  rw [Category.assoc, descentSquareApp_comp_descentComparison, Category.comp_id, pullHom_map, hQ]
  exact T02

end Triple

end Coalgebra

end Pseudofunctor

end CategoryTheory
