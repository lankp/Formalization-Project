/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Functors
import FourierMukai.CategoricalPreliminaries.Mates.PullPseudofunctor

/-!
# Derived pullback of algebraic spaces as a pseudofunctor

The derived pullbacks `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` of algebraic spaces, with AxiomMath's canonical
isomorphisms `L(f ≫ g)^* ≅ Lf^* Lg^*` and `L(𝟙)^* ≅ 𝟭` (Stacks 0D6D), form a pseudofunctor with
right adjoints `Rf_*`.

## Main definitions

* `FourierMukai.BaseChange.pullComp`: AxiomMath's canonical isomorphism
  `L(f ≫ g)^* ≅ Lf^* Lg^*`, called `d_{f,g}` in [GL26, Lemma 2.13].
* `FourierMukai.BaseChange.pullPseudofunctor`: `X ↦ D(𝒪_X)`, `f ↦ Lf^* ⊣ Rf_*`, as a
  `PullPseudofunctor`.

## Implementation notes

The associativity and the left unit law of `AlgebraicGeometry.Space.DerivedPullbackComposition` are
AxiomMath's (`iso_assoc`, `iso_id`).  The right unit law is not a field of that structure; it is
derived here from the other two (`canonical_iso_comp_id`).

## References

* [GL26] §2.2, Lemma 2.13
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
  FourierMukai.CategoricalPreliminaries

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- AxiomMath's canonical pseudofunctoriality datum of `L(-)^*` on algebraic spaces
(`AlgebraicGeometry.Space.DerivedPullbackComposition.canonical`, Stacks 0D6D). -/
abbrev canon : DerivedPullbackComposition B S hS := DerivedPullbackComposition.canonical B S hS

variable {B S hS}

/-- The identification attached to a factorisation `f ≫ g = k` is the one attached to `f ≫ g`
followed by transport along `f ≫ g = k`.  (True for every family of isomorphisms indexed by
factorisations.) -/
lemma canon_iso_eq {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) :
    (canon B S hS).iso f g k h =
      (canon B S hS).iso f g (f ≫ g) rfl ≪≫ eqToIso (congrArg (fun m => pull m) h) := by
  subst h
  ext
  simp

/-- `(pull 𝟙).map` of a component of `ι : L(𝟙)^* ≅ 𝟭` is the component at the image. -/
lemma pull_id_map_idIso (Y : AlgebraicSpaces B S hS) (N : D B S hS Y) :
    (pull (𝟙 Y)).map (((canon B S hS).idIso Y).hom.app N) =
      ((canon B S hS).idIso Y).hom.app ((pull (𝟙 Y)).obj N) := by
  have h := ((canon B S hS).idIso Y).hom.naturality (((canon B S hS).idIso Y).hom.app N)
  simp only [Functor.id_map] at h
  exact (cancel_mono (((canon B S hS).idIso Y).hom.app N)).1 h

/-- **The right unit law** of AxiomMath's canonical datum, derived from its associativity and
left unit law: the identification `L(𝟙)^* ⋙ Lf^* ≅ Lf^*` of the factorisation `f ≫ 𝟙 = f` is
`Lf^*` applied to `L(𝟙)^* ≅ 𝟭`. -/
lemma canonical_iso_comp_id {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (N : D B S hS Y) :
    ((canon B S hS).iso f (𝟙 Y) f (Category.comp_id f)).hom.app N =
      (pull f).map (((canon B S hS).idIso Y).hom.app N) := by
  set φ := (canon B S hS).iso f (𝟙 Y) f (Category.comp_id f)
  set ι := (canon B S hS).idIso Y
  -- at objects of the form `L(𝟙)^* M`
  have h₁ : ∀ M : D B S hS Y, φ.hom.app ((pull (𝟙 Y)).obj M) =
      (pull f).map (ι.hom.app ((pull (𝟙 Y)).obj M)) := by
    intro M
    have hA := congrArg Iso.hom ((canon B S hS).iso_assoc f (𝟙 Y) (𝟙 Y) (𝟙 Y) f f
      (Category.id_comp _) (Category.comp_id f) (Category.comp_id f) (Category.comp_id f) M)
    have hI := (canon B S hS).iso_id (𝟙 Y) (Category.id_comp _)
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at hA
    rw [hI] at hA
    simp only [Iso.trans_hom, isoWhiskerLeft_hom, NatTrans.comp_app, whiskerLeft_app,
      rightUnitor_hom_app] at hA
    exact (Iso.cancel_iso_hom_right _ _ (φ.app M)).1 (by simpa using hA)
  have h₂ := φ.hom.naturality (ι.hom.app N)
  simp only [Functor.comp_map] at h₂
  rw [pull_id_map_idIso, h₁, ← Functor.map_comp] at h₂
  rw [← cancel_epi ((pull f).map (ι.hom.app ((pull (𝟙 Y)).obj N)))]
  exact h₂.trans (Functor.map_comp _ _ _)

variable (B S hS)

/-- `L(f ≫ g)^* ≅ Lf^* Lg^*` (Mathlib order `pull g ⋙ pull f`): the inverse of AxiomMath's
canonical identification `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` (Stacks 0D6D). -/
def pullComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull (f ≫ g) ≅ pull g ⋙ pull f :=
  ((canon B S hS).iso f g (f ≫ g) rfl).symm

/-- **The pullback pseudofunctor of algebraic spaces**: `D(𝒪_X)`, `Lf^*`, `Rf_*`,
`Lf^* ⊣ Rf_*` (Stacks 07A6), and AxiomMath's canonical composition and unit isomorphisms of
`L(-)^*` (Stacks 0D6D) with their coherences.

A `def`, not an `abbrev`, and not `instance_reducible`: otherwise statements about its components
are elaborated with its projections reduced, and the kernel, comparing them with instances of
generic lemmas at it (e.g. `PullPseudofunctor.Restriction.theta_app_hom`), unfolds the whole
structure literal and does not terminate.  Its fields are the lemmas `pullPseudofunctor_obj`,
`pullPseudofunctor_pull`, ... below; the structures of `D(𝒪_X)` on its values are instances. -/
def pullPseudofunctor : PullPseudofunctor (AlgebraicSpaces B S hS) where
  obj X := D B S hS X
  pull f := pull f
  push f := push f
  adj f := pullPushAdj f
  pullId X := (canon B S hS).idIso X
  pullComp f g := pullComp B S hS f g
  pull_assoc a b c := by
    ext x
    have h := congrArg Iso.inv ((canon B S hS).iso_assoc a b c (b ≫ c) (a ≫ b) (a ≫ b ≫ c)
      rfl rfl (Category.assoc a b c) rfl x)
    rw [canon_iso_eq (a ≫ b) c (a ≫ b ≫ c) (Category.assoc a b c)] at h
    simp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, eqToHom_app,
      NatTrans.comp_app, Category.assoc] at h
    simp only [pullComp, Iso.symm_hom, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      associator_hom_app, eqToHom_app, Category.comp_id]
    rw [← h]
    simp
  pull_id_comp f := by
    ext x
    have h := (canon B S hS).iso_id f (Category.id_comp f)
    rw [canon_iso_eq (𝟙 _) f f (Category.id_comp f)] at h
    have hx := congr_app (congrArg Iso.hom h) x
    simp only [Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app, isoWhiskerLeft_hom,
      whiskerLeft_app, rightUnitor_hom_app] at hx
    simp only [pullComp, Iso.symm_hom, NatTrans.comp_app, whiskerLeft_app, rightUnitor_inv_app,
      eqToHom_app, Category.comp_id]
    rw [← cancel_epi (((canon B S hS).iso (𝟙 _) f (𝟙 _ ≫ f) rfl).hom.app x),
      Iso.hom_inv_id_app_assoc]
    simpa using hx.symm
  pull_comp_id f := by
    ext x
    have h := canonical_iso_comp_id f x
    rw [canon_iso_eq f (𝟙 _) f (Category.comp_id f)] at h
    simp only [Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app] at h
    simp only [pullComp, Iso.symm_hom, NatTrans.comp_app, whiskerRight_app, leftUnitor_inv_app,
      eqToHom_app, Category.comp_id]
    rw [← h]
    simp

instance (X : AlgebraicSpaces B S hS) : HasShift ((pullPseudofunctor B S hS).obj X) ℤ :=
  inferInstanceAs (HasShift (D B S hS X) ℤ)

instance (X : AlgebraicSpaces B S hS) :
    Limits.HasZeroObject ((pullPseudofunctor B S hS).obj X) :=
  inferInstanceAs (Limits.HasZeroObject (D B S hS X))

instance (X : AlgebraicSpaces B S hS) : Preadditive ((pullPseudofunctor B S hS).obj X) :=
  inferInstanceAs (Preadditive (D B S hS X))

instance (X : AlgebraicSpaces B S hS) (n : ℤ) :
    (shiftFunctor ((pullPseudofunctor B S hS).obj X) n).Additive :=
  inferInstanceAs ((shiftFunctor (D B S hS X) n).Additive)

instance (X : AlgebraicSpaces B S hS) : Pretriangulated ((pullPseudofunctor B S hS).obj X) :=
  inferInstanceAs (Pretriangulated (D B S hS X))

lemma pullPseudofunctor_obj (X : AlgebraicSpaces B S hS) :
    (pullPseudofunctor B S hS).obj X = D B S hS X := rfl

@[simp] lemma pullPseudofunctor_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullPseudofunctor B S hS).pull f = pull f := rfl

@[simp] lemma pullPseudofunctor_push {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullPseudofunctor B S hS).push f = push f := rfl

@[simp] lemma pullPseudofunctor_adj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullPseudofunctor B S hS).adj f = pullPushAdj f := rfl

@[simp] lemma pullPseudofunctor_pullId (X : AlgebraicSpaces B S hS) :
    (pullPseudofunctor B S hS).pullId X = (canon B S hS).idIso X := rfl

@[simp] lemma pullPseudofunctor_pullComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (pullPseudofunctor B S hS).pullComp f g = pullComp B S hS f g := rfl

end FourierMukai.BaseChange
