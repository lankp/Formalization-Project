/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import TriangulatedCategories.Mates.TensorPullPush

/-!
# Tensor product, pullback and direct image

The data of pullback, direct image and tensor product of the derived categories of algebraic spaces,
and the base change maps as mates.

## Main definitions

* `BaseChange.pullTensor`: the isomorphism `Lf^*(A ⊗^L K) ≅ Lf^*A ⊗^L Lf^*K`, natural in `A` and `K`
  ([Stacks, Tag 07A4]), as an isomorphism of curried functors.
* `BaseChange.tensorPullPushData`: the adjoint pair of pseudofunctors `Lf^* ⊣ Rf_*` of algebraic
  spaces (`pullPushData`), together with `⊗^L` and `pullTensor`.  These are the functors and
  isomorphisms used in [GL26, Setup 2.20].

## Main results

* `BaseChange.tensorPullPushData_pullComp`: the composition isomorphisms of derived pullbacks of
  `tensorPullPushData` are AxiomMath's canonical ones.
* `BaseChange.lam_hom_eq`: `λ_□` of `pullPushData` through AxiomMath's canonical composition
  isomorphisms.
* `BaseChange.lam_hom_eq_smallEtaleDerivedModulePullbackCompIso`: the isomorphism `L(f')^*Lg^* ≅
  L(g')^*Lf^*` attached to a commutative square is the composite `L(f')^*Lg^* ≅ L(f' ≫ g)^* = L(g' ≫
  f)^* ≅ L(g')^*Lf^*` of AxiomMath's composition isomorphisms.
* `BaseChange.mate_lam_eq`: the mate of the isomorphism `L(f')^*Lg^* ≅ L(g')^*Lf^*` attached to a
  commutative square is the mate of the composite `L(f')^*Lg^* ≅ L(f' ≫ g)^* = L(g' ≫ f)^* ≅
  L(g')^*Lf^*` of AxiomMath's composition isomorphisms.
* `BaseChange.theta_eq_mate`: the base change map `θ : Lg^*Rf_* ⟶ Rf'_*L(g')^*` of a commutative
  square is the mate, with respect to `Lf^* ⊣ Rf_*` and `L(f')^* ⊣ Rf'_*`, of the isomorphism
  `L(f')^*Lg^* ≅ L(g')^*Lf^*` of the pseudofunctor `L(-)^*`.
* `BaseChange.twoSquare_eq_mate`: AxiomMath's base change map `Lg^*Rf_* ⟶ Rf'_*L(g')^*` of a
  commutative square is the mate, with respect to `Lf^* ⊣ Rf_*` and `L(f')^* ⊣ Rf'_*`, of the
  composite `L(f')^*Lg^* ≅ L(f' ≫ g)^* = L(g' ≫ f)^* ≅ L(g')^*Lf^*` of its composition isomorphisms.
* `BaseChange.theta_app_eq_baseChangeMap`: AxiomMath's base change map is `θ_□` (GL26
  Lemma-Definition 7.13, `PullPushData.theta`): for a commutative square `g' ≫ f = f' ≫ g` of
  algebraic spaces (Mathlib's `CommSq f' g' g f`), the component at `E` of the base change map of
  `tensorPullPushData` is AxiomMath's `smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E`
  ([Stacks, Tag 07A7]).

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4 and 07A7.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace DCAG.BaseChange

section

open _root_.AlgebraicGeometry AlgebraicGeometry.Space DCAG.AlgebraicSpace

open scoped CategoryTheory.Prod

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

private lemma comparison_eq {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (w : g' ≫ f = f' ≫ g) :
    ((smallEtaleDerivedModulePullbackCompIso B S hS f' g).hom ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv) =
      (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f' g).hom ≫
        (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv := by
  rw [smallEtaleDerivedModulePullbackCompIso_eq, smallEtaleDerivedModulePullbackCompIso_eq]

end

section

open _root_.AlgebraicGeometry AlgebraicGeometry.Space DCAG.BaseChange.FMCube
    DCAG.AlgebraicSpace

open scoped CategoryTheory.Prod

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 07A4**, curried: `Lf^*(A ⊗^L K) ≅ Lf^*A ⊗^L Lf^*K`, natural in `A` and `K`; the
components are those of AxiomMath's `smallEtaleDerivedPullbackTensorIso f`. -/
def pullTensor {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    tensor Y ⋙ (whiskeringRight _ _ _).obj (pull f) ≅
      pull f ⋙ tensor X ⋙ (whiskeringLeft _ _ _).obj (pull f) :=
  NatIso.ofComponents
    (fun A ↦ NatIso.ofComponents
      (fun K ↦ (smallEtaleDerivedPullbackTensorIso f).app (A, K))
      (fun {K K'} k ↦ by
        have h := (smallEtaleDerivedPullbackTensorIso f).hom.naturality
          ((𝟙 A, k) : (A, K) ⟶ (A, K'))
        simpa only [comp_obj, whiskeringRight_obj_obj, whiskeringLeft_obj_obj, Functor.comp_map,
          Iso.app_hom, uncurry_obj_obj, prod_obj, uncurry_obj_map, map_id, NatTrans.id_app,
          Category.id_comp, prod_map] using h))
    (fun {A A'} a ↦ by
      ext K
      have h := (smallEtaleDerivedPullbackTensorIso f).hom.naturality
        ((a, 𝟙 K) : (A, K) ⟶ (A', K))
      simpa only [comp_obj, whiskeringRight_obj_obj, whiskeringLeft_obj_obj, Functor.comp_map,
        whiskeringRight_obj_map, NatTrans.comp_app, whiskerRight_app, NatIso.ofComponents_hom_app,
        Iso.app_hom, whiskeringLeft_obj_map, whiskerLeft_app, uncurry_obj_obj, prod_obj,
        uncurry_obj_map, map_id, Category.comp_id, prod_map] using h)

variable (B S hS) in
/-- **Pullback, direct image and tensor product of algebraic spaces**: the adjoint pair of
pseudofunctors `Lf^* ⊣ Rf_*` on the categories `D(𝒪_X)` (`pullPushData`), with `⊗^L` and the
isomorphisms `Lf^*(A ⊗^L K) ≅ Lf^*A ⊗^L Lf^*K` ([Stacks, Tag 07A4]).  These are the functors and
isomorphisms used in [GL26, Setup 2.20].

A `def`, not an `abbrev`, for the same reason as `pullPseudofunctor`. -/
def tensorPullPushData : TensorPullPushData (AlgebraicSpaces B S hS) where
  toPullPushData := pullPushData B S hS
  tensor X := tensor X
  pullTensor f := pullTensor f

variable (B S hS) in
/-- The derived categories, pullbacks, pushforwards and composition isomorphisms of
`tensorPullPushData` are those of `pullPushData`. -/
lemma tensorPullPushData_toPullPushData :
    (tensorPullPushData B S hS).toPullPushData = pullPushData B S hS :=
  rfl

end

section

open _root_.AlgebraicGeometry AlgebraicGeometry.Space DCAG.AlgebraicSpace
    DCAG.CategoricalPreliminaries

open scoped CategoryTheory.Prod

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The composition isomorphisms of derived pullbacks of `tensorPullPushData` are AxiomMath's
canonical ones. -/
lemma tensorPullPushData_pullComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorPullPushData B S hS).toPullPushData.pullComp f g =
      ((DerivedPullbackComposition.canonical B S hS).iso f g (f ≫ g) rfl).symm :=
  rfl

/-- `λ_□` of `pullPushData` through AxiomMath's canonical composition isomorphisms. -/
lemma lam_hom_eq {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) :
    ((tensorPullPushData B S hS).toPullPushData.lam sq).hom =
      (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f' g).hom ≫
        (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv := by
  rw [PullPushData.lam_hom, tensorPullPushData_pullComp, tensorPullPushData_pullComp,
    Iso.symm_inv, Iso.symm_hom, canonical_iso_eq_compIso, canonical_iso_eq_compIso]
  simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, eqToHom_refl,
    Category.id_comp]
  exact congrArg (· ≫ _) (Category.comp_id _)

/-- The isomorphism `L(f')^*Lg^* ≅ L(g')^*Lf^*` attached to a commutative square is the composite
`L(f')^*Lg^* ≅ L(f' ≫ g)^* = L(g' ≫ f)^* ≅ L(g')^*Lf^*` of AxiomMath's composition isomorphisms. -/
lemma lam_hom_eq_smallEtaleDerivedModulePullbackCompIso
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) :
    ((tensorPullPushData B S hS).toPullPushData.lam sq).hom =
      (smallEtaleDerivedModulePullbackCompIso B S hS f' g).hom ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv :=
  (lam_hom_eq sq w).trans (comparison_eq w).symm

/-- The mate of the isomorphism `L(f')^*Lg^* ≅ L(g')^*Lf^*` attached to a commutative square is the
mate of the composite `L(f')^*Lg^* ≅ L(f' ≫ g)^* = L(g' ≫ f)^* ≅ L(g')^*Lf^*` of AxiomMath's
composition isomorphisms. -/
lemma mate_lam_eq {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq f' g' g f)
    (w : g' ≫ f = f' ≫ g) :
    mateEquiv (pullPushAdj f) (pullPushAdj f')
        ((tensorPullPushData B S hS).toPullPushData.lam sq).hom =
      mateEquiv (pullPushAdj f) (pullPushAdj f')
        ((smallEtaleDerivedModulePullbackCompIso B S hS f' g).hom ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv) :=
  congrArg (mateEquiv (pullPushAdj f) (pullPushAdj f'))
    (lam_hom_eq_smallEtaleDerivedModulePullbackCompIso sq w)

/-- The base change map `θ : Lg^*Rf_* ⟶ Rf'_*L(g')^*` of a commutative square is the mate, with
respect to `Lf^* ⊣ Rf_*` and `L(f')^* ⊣ Rf'_*`, of the isomorphism `L(f')^*Lg^* ≅ L(g')^*Lf^*` of
the pseudofunctor `L(-)^*`. -/
lemma theta_eq_mate {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq f' g' g f) :
    (tensorPullPushData B S hS).toPullPushData.theta sq =
      mateEquiv (pullPushAdj f) (pullPushAdj f')
        ((tensorPullPushData B S hS).toPullPushData.lam sq).hom := rfl

/-- AxiomMath's base change map `Lg^*Rf_* ⟶ Rf'_*L(g')^*` of a commutative square is the mate, with
respect to `Lf^* ⊣ Rf_*` and `L(f')^* ⊣ Rf'_*`, of the composite
`L(f')^*Lg^* ≅ L(f' ≫ g)^* = L(g' ≫ f)^* ≅ L(g')^*Lf^*` of its composition isomorphisms. -/
lemma twoSquare_eq_mate {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (w : g' ≫ f = f' ≫ g) :
    smallEtaleDerivedBaseChangeSquare B S hS f g f' g' w =
      mateEquiv (pullPushAdj f) (pullPushAdj f')
        ((smallEtaleDerivedModulePullbackCompIso B S hS f' g).hom ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv) := rfl

/-- **AxiomMath's base change map is `θ_□`** (GL26 Lemma-Definition 7.13, `PullPushData.theta`): for
a commutative square `g' ≫ f = f' ≫ g` of algebraic spaces (Mathlib's `CommSq f' g' g f`), the
component at `E` of the base change map of `tensorPullPushData` is AxiomMath's
`smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E` ([Stacks, Tag 07A7]).  The proof uses
that AxiomMath's two constructions of the isomorphism `L(f ≫ g)^* ≅ Lf^* Lg^*` agree
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`).  It compares natural
transformations: comparing the components directly makes the kernel unfold AxiomMath's derived
categories. -/
theorem theta_app_eq_baseChangeMap
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) (E : D B S hS X) :
    ((tensorPullPushData B S hS).toPullPushData.theta sq).app E =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E :=
  congrArg (fun t ↦ NatTrans.app t E)
    ((theta_eq_mate sq).trans ((mate_lam_eq sq w).trans (twoSquare_eq_mate w).symm))

end

end DCAG.BaseChange
