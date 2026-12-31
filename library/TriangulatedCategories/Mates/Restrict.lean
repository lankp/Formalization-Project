/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Mates.PullPseudofunctor

/-!
# Restricting a pullback pseudofunctor to full subcategories

[GL26] states the base change formalism of §7.2 for `D_qc` of quasi-compact quasi-separated
algebraic spaces, while `Lf^*`, `Rf_*` and their pseudofunctoriality are constructed on all of
`D(𝒪)` and for all morphisms.  This file is the categorical step between the two, using Mathlib
alone.  For a pullback pseudofunctor with adjunctions `P` on a category `S` (`PullPseudofunctor`)
and a class `W` of objects of `S`, restriction data are full subcategories `prop X ⊆ P.obj X`
that `Lf^*` and `Rf_*` preserve for morphisms between objects of `W` (for `D_qc`: Stacks 08F4,
and Stacks 08FA for morphisms of quasi-compact quasi-separated spaces).  They restrict `P` to a
pullback pseudofunctor with adjunctions on `W.FullSubcategory`, whose functors are the
restrictions (`ObjectProperty.lift`) and whose unit, counit, composition and unit isomorphisms
are those of `P`.

## Main definitions

* `PullPseudofunctor.Restriction P W`: the restriction data.
* `PullPseudofunctor.Restriction.restrict`: the restricted pullback pseudofunctor.
* `PullPseudofunctor.Restriction.top`: the restriction to all objects and all of `P.obj X`,
  which shows the notion satisfiable.

## Main results

* `PullPseudofunctor.Restriction.theta_app_hom`: the base change map `θ_□` of the restriction
  ([GL26, Lemma-Definition 7.13], `def:upper_star_lower_star_bc`) is, componentwise, that of `P`.
* `PullPseudofunctor.Restriction.isIso_theta_iff`: so it is invertible if and only if `θ_□` of
  `P` is invertible at every object of `prop`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

namespace DCAG.CategoricalPreliminaries.PullPseudofunctor

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPseudofunctor.{v, u, v₁, u₁} S)

/-- **Restriction data** for a pullback pseudofunctor with adjunctions `P` on `S`, relative to a
class `W` of objects of `S`: full subcategories `prop X` of the categories `P.obj X`, preserved by
`Lf^*` and by `Rf_*` for every morphism `f` between objects of `W`. -/
structure Restriction (W : ObjectProperty S) where
  /-- The full subcategory of `P.obj X` (in GL26: `D_qc(X) ⊆ D(𝒪_X)`). -/
  prop : ∀ X : S, ObjectProperty (P.obj X)
  /-- `Lf^*` preserves the subcategories, for `f` between objects of `W`. -/
  pull_mem : ∀ {X Y : W.FullSubcategory} (f : X ⟶ Y) (E : P.obj Y.obj),
    prop Y.obj E → prop X.obj ((P.pull f.hom).obj E)
  /-- `Rf_*` preserves the subcategories, for `f` between objects of `W`. -/
  push_mem : ∀ {X Y : W.FullSubcategory} (f : X ⟶ Y) (E : P.obj X.obj),
    prop X.obj E → prop Y.obj ((P.push f.hom).obj E)

namespace Restriction

variable {P} {W : ObjectProperty S} (R : P.Restriction W)

/-- The restriction of `Lf^*` to the full subcategories.  An abbreviation, so that the shift of the
restricted functor applies. -/
abbrev pull {X Y : W.FullSubcategory} (f : X ⟶ Y) :
    (R.prop Y.obj).FullSubcategory ⥤ (R.prop X.obj).FullSubcategory :=
  (R.prop X.obj).lift ((R.prop Y.obj).ι ⋙ P.pull f.hom) fun E ↦ R.pull_mem f E.obj E.property

/-- The restriction of `Rf_*` to the full subcategories.  An abbreviation, so that the shift of the
restricted functor applies. -/
abbrev push {X Y : W.FullSubcategory} (f : X ⟶ Y) :
    (R.prop X.obj).FullSubcategory ⥤ (R.prop Y.obj).FullSubcategory :=
  (R.prop Y.obj).lift ((R.prop X.obj).ι ⋙ P.push f.hom) fun E ↦ R.push_mem f E.obj E.property

/-- The restricted pullback functor sends a morphism `φ` to its pullback in the ambient category. -/
@[simp] lemma pull_map_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    {E E' : (R.prop Y.obj).FullSubcategory} (φ : E ⟶ E') :
    ((R.pull f).map φ).hom = (P.pull f.hom).map φ.hom := rfl

/-- The restricted pushforward functor sends a morphism `φ` to its pushforward in the ambient
category. -/
@[simp] lemma push_map_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    {E E' : (R.prop X.obj).FullSubcategory} (φ : E ⟶ E') :
    ((R.push f).map φ).hom = (P.push f.hom).map φ.hom := rfl

/-- The restricted adjunction `Lf^* ⊣ Rf_*`: its unit and counit are those of `P`. -/
def adj {X Y : W.FullSubcategory} (f : X ⟶ Y) : R.pull f ⊣ R.push f :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun E ↦ ObjectProperty.homMk ((P.adj f.hom).unit.app E.obj)
          naturality := fun _ _ φ ↦
            ObjectProperty.hom_ext _ ((P.adj f.hom).unit.naturality φ.hom) }
      counit :=
        { app := fun E ↦ ObjectProperty.homMk ((P.adj f.hom).counit.app E.obj)
          naturality := fun _ _ φ ↦
            ObjectProperty.hom_ext _ ((P.adj f.hom).counit.naturality φ.hom) }
      left_triangle := by
        ext E
        simp
      right_triangle := by
        ext E
        simp }

/-- The unit of the restricted adjunction at an object is the unit of the ambient adjunction at this
object. -/
@[simp] lemma adj_unit_app_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    (E : (R.prop Y.obj).FullSubcategory) :
    ((R.adj f).unit.app E).hom = (P.adj f.hom).unit.app E.obj := rfl

/-- The counit of the restricted adjunction at an object is the counit of the ambient adjunction at
this object. -/
@[simp] lemma adj_counit_app_hom {X Y : W.FullSubcategory} (f : X ⟶ Y)
    (E : (R.prop X.obj).FullSubcategory) :
    ((R.adj f).counit.app E).hom = (P.adj f.hom).counit.app E.obj := rfl

/-- The restriction of `L(𝟙)^* ≅ 𝟭`. -/
def pullId (X : W.FullSubcategory) : R.pull (𝟙 X) ≅ 𝟭 (R.prop X.obj).FullSubcategory :=
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ ((P.pullId X.obj).app E.obj))
    (fun φ ↦ ObjectProperty.hom_ext _ ((P.pullId X.obj).hom.naturality φ.hom))

/-- The restriction of `L(f ≫ g)^* ≅ Lf^* Lg^*`. -/
def pullComp {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    R.pull (f ≫ g) ≅ R.pull g ⋙ R.pull f :=
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ ((P.pullComp f.hom g.hom).app E.obj))
    (fun φ ↦ ObjectProperty.hom_ext _ ((P.pullComp f.hom g.hom).hom.naturality φ.hom))

/-- The isomorphism from the restricted pullback along an identity to the identity functor has the
components of the ambient one. -/
@[simp] lemma pullId_hom_app_hom (X : W.FullSubcategory) (E : (R.prop X.obj).FullSubcategory) :
    ((R.pullId X).hom.app E).hom = (P.pullId X.obj).hom.app E.obj := rfl

/-- The composition isomorphism of the restricted pullbacks has the components of the ambient
one. -/
@[simp] lemma pullComp_hom_app_hom {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : (R.prop Z.obj).FullSubcategory) :
    ((R.pullComp f g).hom.app E).hom = (P.pullComp f.hom g.hom).hom.app E.obj := rfl

/-- The inverse of the composition isomorphism of the restricted pullbacks has the components of the
ambient one. -/
@[simp] lemma pullComp_inv_app_hom {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : (R.prop Z.obj).FullSubcategory) :
    ((R.pullComp f g).inv.app E).hom = (P.pullComp f.hom g.hom).inv.app E.obj := rfl

set_option linter.checkUnivs false in
/-- **The restricted pullback pseudofunctor with adjunctions** on `W.FullSubcategory`, with values
the full subcategories `prop X` of `P.obj X`.  An abbreviation, so that its functors and adjunctions
are those of the restriction `R` as they stand. -/
abbrev restrict : PullPseudofunctor.{v, u, v₁, u₁} W.FullSubcategory where
  obj X := (R.prop X.obj).FullSubcategory
  pull f := R.pull f
  push f := R.push f
  adj f := R.adj f
  pullId X := R.pullId X
  pullComp f g := R.pullComp f g
  pull_assoc a b c := by
    ext E
    have h := congr_app (P.pull_assoc a.hom b.hom c.hom) E.obj
    simpa [ObjectProperty.eqToHom_hom] using h
  pull_id_comp f := by
    ext E
    have h := congr_app (P.pull_id_comp f.hom) E.obj
    simpa [ObjectProperty.eqToHom_hom] using h
  pull_comp_id f := by
    ext E
    have h := congr_app (P.pull_comp_id f.hom) E.obj
    simpa [ObjectProperty.eqToHom_hom] using h

/-! ### Composition isomorphisms of `R(-)_*` on the restriction -/

/-- The restriction of an isomorphism `R(f ≫ g)_* ≅ Rg_* Rf_*` to the full subcategories. -/
def pushIso {X Y Z : W.FullSubcategory} {f : X ⟶ Y} {g : Y ⟶ Z}
    (c : P.push (f.hom ≫ g.hom) ≅ P.push f.hom ⋙ P.push g.hom) :
    R.push (f ≫ g) ≅ R.push f ⋙ R.push g :=
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (c.app E.obj))
    (fun φ ↦ ObjectProperty.hom_ext _ (c.hom.naturality φ.hom))

/-- The components of `pushIso` are those of `c`. -/
@[simp]
theorem pushIso_hom_app_hom {X Y Z : W.FullSubcategory} {f : X ⟶ Y} {g : Y ⟶ Z}
    (c : P.push (f.hom ≫ g.hom) ≅ P.push f.hom ⋙ P.push g.hom) (E) :
    ((R.pushIso (f := f) (g := g) c).hom.app E).hom = c.hom.app E.obj :=
  rfl

/-- If `c` is conjugate to `L(f ≫ g)^* ≅ Lf^* Lg^*`, then so are their restrictions. -/
theorem conjugateEquiv_restrict_pullComp_hom {X Y Z : W.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : P.push (f.hom ≫ g.hom) ≅ P.push f.hom ⋙ P.push g.hom)
    (h : conjugateEquiv ((P.adj g.hom).comp (P.adj f.hom)) (P.adj (f.hom ≫ g.hom))
      (P.pullComp f.hom g.hom).hom = c.inv) :
    conjugateEquiv ((R.adj g).comp (R.adj f)) (R.adj (f ≫ g)) (R.pullComp f g).hom =
      (R.pushIso c).inv := by
  ext E
  have h' := congr_app h E.obj
  rw [conjugateEquiv_apply_app] at h' ⊢
  exact h'

/-- If the isomorphisms `c` are associative, then so are their restrictions. -/
theorem pushIso_assoc {X₀ X Y Z : W.FullSubcategory} (a : X₀ ⟶ X) (b : X ⟶ Y) (d : Y ⟶ Z)
    (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P.push (f ≫ g) ≅ P.push f ⋙ P.push g)
    (h : (c (a.hom ≫ b.hom) d.hom).hom ≫ whiskerRight (c a.hom b.hom).hom (P.push d.hom) ≫
        (Functor.associator (P.push a.hom) (P.push b.hom) (P.push d.hom)).hom =
      eqToHom (by rw [Category.assoc]) ≫ (c a.hom (b.hom ≫ d.hom)).hom ≫
        whiskerLeft (P.push a.hom) (c b.hom d.hom).hom) :
    (R.pushIso (f := a ≫ b) (g := d) (c (a.hom ≫ b.hom) d.hom)).hom ≫
        whiskerRight (R.pushIso (f := a) (g := b) (c a.hom b.hom)).hom (R.push d) ≫
          (Functor.associator (R.push a) (R.push b) (R.push d)).hom =
      eqToHom (by rw [Category.assoc]) ≫
        (R.pushIso (f := a) (g := b ≫ d) (c a.hom (b.hom ≫ d.hom))).hom ≫
          whiskerLeft (R.push a) (R.pushIso (f := b) (g := d) (c b.hom d.hom)).hom := by
  ext E
  have h' := congr_app h E.obj
  simpa [ObjectProperty.eqToHom_hom, pushIso] using h'

/-! ### The base change maps of the restriction -/

section Square

variable {X' X Z' Z : W.FullSubcategory} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The commutative square of `S` under a commutative square of `W.FullSubcategory`. -/
lemma commSq_hom (sq : CommSq p' q' q p) : CommSq p'.hom q'.hom q.hom p.hom :=
  ⟨congrArg (fun k ↦ k.hom) sq.w⟩

/-- `λ_□` of the restriction is, componentwise, `λ_□` of `P`. -/
lemma lam_hom_app_hom (sq : CommSq p' q' q p) (E : (R.prop Z.obj).FullSubcategory) :
    ((R.restrict.toPullPushData.lam sq).hom.app E).hom =
      (P.toPullPushData.lam (commSq_hom sq)).hom.app E.obj := by
  simp only [PullPushData.lam_hom, NatTrans.comp_app,
    eqToHom_app, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    pullComp_inv_app_hom, pullComp_hom_app_hom]

/-- **The `^*`-`_*` base change map of the restriction is that of `P`**: for a commutative square
of `W.FullSubcategory` and `E` in the subcategory `prop X`, the component at `E` of `θ_□` (GL26
Lemma-Definition 7.13, `PullPushData.theta`) of the restricted data is the component at `E` of
`θ_□` of `P`. -/
theorem theta_app_hom (sq : CommSq p' q' q p) (E : (R.prop X.obj).FullSubcategory) :
    ((R.restrict.toPullPushData.theta sq).app E).hom =
      (P.toPullPushData.theta (commSq_hom sq)).app E.obj := by
  rw [PullPushData.theta_eq_mateEquiv, PullPushData.theta_eq_mateEquiv, ← mate_eq_mateEquiv,
    ← mate_eq_mateEquiv, mate_app, mate_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, adj_unit_app_hom, push_map_hom,
    pull_map_hom, adj_counit_app_hom, lam_hom_app_hom]
  rfl

/-- `θ_□` of the restriction is invertible if and only if `θ_□` of `P` is invertible at every
object of the subcategory. -/
theorem isIso_theta_iff (sq : CommSq p' q' q p) :
    IsIso (R.restrict.toPullPushData.theta sq) ↔
      ∀ E : P.obj X.obj, R.prop X.obj E →
        IsIso ((P.toPullPushData.theta (commSq_hom sq)).app E) := by
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h E hE
    have := h ⟨E, hE⟩
    rw [← ObjectProperty.isIso_hom_iff, theta_app_hom] at this
    exact this
  · intro h E
    rw [← ObjectProperty.isIso_hom_iff, theta_app_hom]
    exact h E.obj E.property

end Square

end Restriction

/-- The trivial restriction: all objects of `S` and all of `P.obj X`. -/
def Restriction.top (W : ObjectProperty S) : P.Restriction W where
  prop _ := ⊤
  pull_mem _ _ _ := trivial
  push_mem _ _ _ := trivial

end DCAG.CategoricalPreliminaries.PullPseudofunctor
