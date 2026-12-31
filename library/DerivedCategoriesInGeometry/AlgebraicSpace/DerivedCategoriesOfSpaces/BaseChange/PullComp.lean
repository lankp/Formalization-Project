/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
public import TriangulatedCategories.Mates.PullPseudofunctor

/-!
# Derived pullback of algebraic spaces as a pseudofunctor

The derived pullbacks `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` of algebraic spaces, with AxiomMath's canonical
isomorphisms `L(f ≫ g)^* ≅ Lf^* Lg^*` and `L(𝟙)^* ≅ 𝟭` (Stacks 0D6D), form a pseudofunctor with
right adjoints `Rf_*`.

## Main definitions

* `DCAG.BaseChange.pullComp`: AxiomMath's canonical isomorphism
  `L(f ≫ g)^* ≅ Lf^* Lg^*`, called `d_{f,g}` in [GL26, Lemma 2.13].
* `DCAG.BaseChange.pullPseudofunctor`: `X ↦ D(𝒪_X)`, `f ↦ Lf^* ⊣ Rf_*`, as a
  `PullPseudofunctor`.

## Main results

* `DCAG.BaseChange.canonical_iso_eq_compIso`: AxiomMath's canonical isomorphism of a
  factorisation `a ≫ b = k`, as its composition isomorphism followed by transport along the
  equality.

## Implementation notes

The associativity and the left unit law of `AlgebraicGeometry.Space.DerivedPullbackComposition` are
AxiomMath's (`iso_assoc`, `iso_id`).  The right unit law is not a field of that structure; it is
derived here from the other two (`canonical_iso_comp_id`).

## References

* [GL26] §2.2, Lemma 2.13
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.CategoricalPreliminaries

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-- AxiomMath's canonical identification of a factorisation, unfolded. -/
lemma canonical_iso_eq_compIso {X Y Z : AlgebraicSpaces B S hS} (a : X ⟶ Y) (b : Y ⟶ Z) (k : X ⟶ Z)
    (h : a ≫ b = k) :
    (DerivedPullbackComposition.canonical B S hS).iso a b k h =
      smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS a b ≪≫
      eqToIso (congrArg (fun m ↦ smallEtaleDerivedModulePullback B S hS m) h) := rfl

/-- The identification attached to a factorisation `f ≫ g = k` is the one attached to `f ≫ g`
followed by transport along `f ≫ g = k`.  (True for every family of isomorphisms indexed by
factorisations.) -/
lemma canonical_iso_eq {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) :
    (DerivedPullbackComposition.canonical B S hS).iso f g k h =
      (DerivedPullbackComposition.canonical B S hS).iso f g (f ≫ g) rfl ≪≫
        eqToIso (congrArg (fun m ↦ pull m) h) := by
  subst h
  ext
  simp

/-- `(pull 𝟙).map` of a component of `ι : L(𝟙)^* ≅ 𝟭` is the component at the image. -/
lemma pull_id_map_idIso (Y : AlgebraicSpaces B S hS) (N : D B S hS Y) :
    (pull (𝟙 Y)).map (((DerivedPullbackComposition.canonical B S hS).idIso Y).hom.app N) =
      ((DerivedPullbackComposition.canonical B S hS).idIso Y).hom.app ((pull (𝟙 Y)).obj N) := by
  have h := ((DerivedPullbackComposition.canonical B S hS).idIso Y).hom.naturality
    (((DerivedPullbackComposition.canonical B S hS).idIso Y).hom.app N)
  simp only [Functor.id_map] at h
  exact (cancel_mono (((DerivedPullbackComposition.canonical B S hS).idIso Y).hom.app N)).1 h

/-- **The right unit law** of AxiomMath's canonical datum, derived from its associativity and
left unit law: the identification `L(𝟙)^* ⋙ Lf^* ≅ Lf^*` of the factorisation `f ≫ 𝟙 = f` is
`Lf^*` applied to `L(𝟙)^* ≅ 𝟭`. -/
lemma canonical_iso_comp_id {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (N : D B S hS Y) :
    ((DerivedPullbackComposition.canonical B S hS).iso f (𝟙 Y) f (Category.comp_id f)).hom.app N =
      (pull f).map (((DerivedPullbackComposition.canonical B S hS).idIso Y).hom.app N) := by
  set φ := (DerivedPullbackComposition.canonical B S hS).iso f (𝟙 Y) f (Category.comp_id f)
  set ι := (DerivedPullbackComposition.canonical B S hS).idIso Y
  -- at objects of the form `L(𝟙)^* M`
  have h₁ : ∀ M : D B S hS Y, φ.hom.app ((pull (𝟙 Y)).obj M) =
      (pull f).map (ι.hom.app ((pull (𝟙 Y)).obj M)) := by
    intro M
    have hA := congrArg Iso.hom ((DerivedPullbackComposition.canonical B S hS).iso_assoc f (𝟙 Y)
      (𝟙 Y) (𝟙 Y) f f
      (Category.id_comp _) (Category.comp_id f) (Category.comp_id f) (Category.comp_id f) M)
    have hI := (DerivedPullbackComposition.canonical B S hS).iso_id (𝟙 Y) (Category.id_comp _)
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
  ((DerivedPullbackComposition.canonical B S hS).iso f g (f ≫ g) rfl).symm

/-- The inverse of `L(f ≫ g)^* ≅ Lf^* Lg^*` is AxiomMath's canonical identification. -/
theorem pullComp_symm {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullComp B S hS f g).symm =
      (DerivedPullbackComposition.canonical B S hS).iso f g (f ≫ g) rfl :=
  Iso.symm_symm_eq _

/-- `L(f ≫ g)^* ≅ Lf^* Lg^*` is the inverse of AxiomMath's composition isomorphism
`smallEtaleDerivedModulePullbackCompIso`. -/
theorem pullComp_hom {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullComp B S hS f g).hom = (smallEtaleDerivedModulePullbackCompIso B S hS f g).inv :=
  (congrArg Iso.inv (smallEtaleDerivedModulePullbackCompIso_eq_canonical_iso B S hS f g)).symm

/-- The associativity of the composition isomorphisms `pullComp`. -/
private lemma pullComp_assoc {W X Y Z : AlgebraicSpaces B S hS} (a : W ⟶ X) (b : X ⟶ Y)
    (c : Y ⟶ Z) :
    (pullComp B S hS (a ≫ b) c).hom ≫ whiskerLeft (pull c) (pullComp B S hS a b).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp B S hS a (b ≫ c)).hom ≫
        whiskerRight (pullComp B S hS b c).hom (pull a) ≫
          (Functor.associator (pull c) (pull b) (pull a)).hom := by
  ext x
  have h := congrArg Iso.inv ((DerivedPullbackComposition.canonical B S hS).iso_assoc a b c
    (b ≫ c) (a ≫ b) (a ≫ b ≫ c)
    rfl rfl (Category.assoc a b c) rfl x)
  rw [canonical_iso_eq (a ≫ b) c (a ≫ b ≫ c) (Category.assoc a b c)] at h
  simp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, eqToHom_app,
    NatTrans.comp_app, Category.assoc] at h
  simp only [pullComp, Iso.symm_hom, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_hom_app, eqToHom_app, Category.comp_id]
  rw [← h]
  simp

/-- The left unit law of the composition isomorphisms `pullComp`. -/
private lemma pullComp_id_comp {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullComp B S hS (𝟙 X) f).hom ≫
        whiskerLeft (pull f) ((DerivedPullbackComposition.canonical B S hS).idIso X).hom =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pull f)).inv := by
  ext x
  have h := (DerivedPullbackComposition.canonical B S hS).iso_id f (Category.id_comp f)
  rw [canonical_iso_eq (𝟙 _) f f (Category.id_comp f)] at h
  have hx := congr_app (congrArg Iso.hom h) x
  simp only [Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app, isoWhiskerLeft_hom,
    whiskerLeft_app, rightUnitor_hom_app] at hx
  simp only [pullComp, Iso.symm_hom, NatTrans.comp_app, whiskerLeft_app, rightUnitor_inv_app,
    eqToHom_app, Category.comp_id]
  rw [← cancel_epi (((DerivedPullbackComposition.canonical B S hS).iso (𝟙 _) f (𝟙 _ ≫ f)
    rfl).hom.app x),
    Iso.hom_inv_id_app_assoc]
  simpa using hx.symm

/-- The right unit law of the composition isomorphisms `pullComp`. -/
private lemma pullComp_comp_id {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullComp B S hS f (𝟙 Y)).hom ≫
        whiskerRight ((DerivedPullbackComposition.canonical B S hS).idIso Y).hom (pull f) =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pull f)).inv := by
  ext x
  have h := canonical_iso_comp_id f x
  rw [canonical_iso_eq f (𝟙 _) f (Category.comp_id f)] at h
  simp only [Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app] at h
  simp only [pullComp, Iso.symm_hom, NatTrans.comp_app, whiskerRight_app, leftUnitor_inv_app,
    eqToHom_app, Category.comp_id]
  rw [← h]
  simp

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
  pullId X := (DerivedPullbackComposition.canonical B S hS).idIso X
  pullComp f g := pullComp B S hS f g
  pull_assoc a b c := by exact pullComp_assoc B S hS a b c
  pull_id_comp f := by exact pullComp_id_comp B S hS f
  pull_comp_id f := by exact pullComp_comp_id B S hS f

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

/-- The category which the pullback pseudofunctor attaches to an algebraic space `X` is `D(𝒪_X)`. -/
lemma pullPseudofunctor_obj (X : AlgebraicSpaces B S hS) :
    (pullPseudofunctor B S hS).obj X = D B S hS X := rfl

/-- The pullback functor which the pullback pseudofunctor attaches to a morphism `f` is `Lf^*`. -/
@[simp] lemma pullPseudofunctor_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullPseudofunctor B S hS).pull f = pull f := rfl

/-- The pushforward functor which the pullback pseudofunctor attaches to a morphism `f` is
`Rf_*`. -/
@[simp] lemma pullPseudofunctor_push {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullPseudofunctor B S hS).push f = push f := rfl

/-- The adjunction which the pullback pseudofunctor attaches to a morphism `f` is `Lf^* ⊣ Rf_*`. -/
@[simp] lemma pullPseudofunctor_adj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (pullPseudofunctor B S hS).adj f = pullPushAdj f := rfl

/-- The unit isomorphism `L(𝟙 X)^* ≅ 𝟭` of the pullback pseudofunctor is AxiomMath's canonical
one. -/
@[simp] lemma pullPseudofunctor_pullId (X : AlgebraicSpaces B S hS) :
    (pullPseudofunctor B S hS).pullId X = (DerivedPullbackComposition.canonical B S hS).idIso X :=
      rfl

/-- The composition isomorphism `L(f ≫ g)^* ≅ Lf^* Lg^*` of the pullback pseudofunctor is
`pullComp`. -/
@[simp] lemma pullPseudofunctor_pullComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (pullPseudofunctor B S hS).pullComp f g = pullComp B S hS f g := rfl

end DCAG.BaseChange
