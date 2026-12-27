/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.AlgebraicSpace.InternalHom.Defs
public import FourierMukai.AlgebraicSpace.NonVacuity
public import FourierMukai.BaseChange.IntegralTransformCube
public import FourierMukai.BaseChange.ProjectionFormula
public import FourierMukai.BaseChange.PullPush
public import FourierMukai.CategoricalPreliminaries.Mates.Basic
public import
    StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.CohomologyBaseChangeIso
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentWeakSerre
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso

/-!
# GL26 Setup 2.20, Lemmas 6.11 and 10.1 for algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Setup 2.20** (`setup:fm_cube_pullback`): a cube of algebraic spaces is an
  `FMCube (AlgebraicSpaces B S hS)` (`FourierMukai/BaseChange/IntegralTransformCube.lean`); the
  functors are those of `tensorPullPushData B S hS`: `D(𝒪_X)`, `Lf^*`, `Rf_*`, `⊗^L` and Stacks
  07A4 of AxiomMath, with the pseudofunctoriality of `FourierMukai/BaseChange/PullPush.lean`;
* **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`):
  `isIso_alpha_app_of_flatBaseChangeRightQc`, `isIso_alpha_app_of_isFlat`;
* **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`):
  `isIso_beta_app_of_projectionFormulaQc`, `isIso_beta_app_of_flatBaseChangeLeftQc`;
* **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`):
  `mateEquiv_alpha_eq_beta_tensorPullPushData`.

The 2-cells are literally `FMCube.alpha`, `FMCube.beta` (the pastings of Lemmas 6.11 and 10.1) for
`P = tensorPullPushData B S hS`.

## Main definitions

* `FourierMukai.BaseChange.pullTensor`: Stacks 07A4: curried: `Lf^*(A ⊗^L K) ≅ Lf^*A ⊗^L Lf^*K`,
  natural in `A` and `K`; the components are those of AxiomMath's
  `smallEtaleDerivedPullbackTensorIso f`.
* `FourierMukai.BaseChange.tensorPullPushData`: the six-functor data of GL26 Setup 2.20 for
  algebraic spaces: `pullPushData` (derived categories, `Lf^*`, `Rf_*`, pseudofunctoriality) with
  `⊗^L` and Stacks 07A4.

## Main results

* `FourierMukai.BaseChange.theta_app_eq_baseChangeMap`: AxiomMath's base change map is `θ_□` (GL26
  Lemma-Definition 7.13, `PullPushData.theta`): for a commutative square `g' ≫ f = f' ≫ g` of
  algebraic spaces (Mathlib's `CommSq f' g' g f`), the component at `E` of the base change map of
  `tensorPullPushData` is AxiomMath's `smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E`
  (Stacks 07A7).
* `FourierMukai.BaseChange.flatBaseChangeRightQc_of_isFlat`: flat base change on `D_qc` for the
  face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`, from AxiomMath: if `f'₁ : Y₁₂ ⟶ Y₂` is flat, quasi-compact and
  quasi-separated, then `θ₂ : L t₂^* R(f'₁)_* E ⟶ R(g'₁)_* L t'^* E` is invertible for every `E ∈
  D_qc(Y₁₂)`.
* `FourierMukai.BaseChange.projMap_app_eq`: AxiomMath's projection map is that of `FMCube`: the
  component at `E` of `TensorPullPushData.projMap f K` (the mate of Stacks 07A4 under `Lf^* ⊣
  Rf_*`) is AxiomMath's `smallEtaleProjectionFormulaMap B S hS f E K`.
* `FourierMukai.BaseChange.projectionFormulaQc_of`: the projection formula on `D_qc` for `t'`,
  from AxiomMath: if `t' : Y₁₂T ⟶ Y₁₂` is quasi-compact and quasi-separated, `R t'_* E ⊗^L K ⟶ R
  t'_*(E ⊗^L L t'^* K)` is invertible for `E ∈ D_qc(Y₁₂T)`, `K ∈ D_qc(Y₁₂)`.
* `FourierMukai.BaseChange.isIso_alpha_app_of_isFlat`: Lemma 6.11
  (`lem:fm_cube_flat_base_change_natural_isomorphism`) for algebraic spaces: for the cube obtained
  by base change along `t` (`FMCube`) with `p₂ = f'₁ : Y₁ ×_S Y₂ ⟶ Y₂` flat, quasi-compact and
  quasi-separated, and `K ∈ D_qc(Y₁ ×_S Y₂)`, `α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` is
  invertible at every object of `D_qc(Y₁)`: the hypotheses of the lemma; the proof uses 0A1K/08IR
  (`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`), 0D6D
  (`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`), 08F4, 08F5.
* `FourierMukai.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc`: Lemma 10.1
  (`lem:fm_cube_pullback_natural_isomorphism`) for algebraic spaces, with the projection formula
  given by AxiomMath (`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`, Stacks 08IN)
  for `t'` quasi-compact and quasi-separated.

## Implementation notes

### Flat base change and the projection formula

Over spaces, flat base change and the projection formula hold on `D_qc`, not on all of `D(𝒪)`,
and Lemmas 6.11 and 10.1 are stated objectwise on `D_qc`: `α^K` and `β^K` are invertible at
the objects of `D_qc` if the base change maps and the projection map are (`∀ E, Dqc E → IsIso …`).

* Flat base change for the face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T` (used by 6.11) is proved from AxiomMath's
  `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`
  (Stacks 0A1K/08IR, pushed morphism flat) and
  `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq` (the two AxiomMath spellings
  of Stacks 0D6D agree), for `f'₁` flat, quasi-compact and quasi-separated:
  `flatBaseChangeRightQc_of_isFlat`.  It rests on `theta_app_eq_baseChangeMap`: AxiomMath's base
  change map is the `θ_□` of GL26 Lemma-Definition 7.13 built here.
* The projection formula for `t'` (used by 10.1) is proved from AxiomMath's
  `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap` (Stacks 08IN) for `t'`
  quasi-compact and quasi-separated: `projectionFormulaQc_of`, through `projMap_app_eq` (the
  projection map of `FMCube`, the mate of Stacks 07A4, is AxiomMath's).
* Flat base change for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T` (used by 10.1) is a hypothesis of the
  declarations here: it is Stacks 08IR for a square whose *pulled* morphism `f'₂` is flat while
  the pushed morphism `t₁` is not.  It is `flatBaseChangeLeftQc_of_isFlat`, from AxiomMath's
  `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` (08IR), `torIndependent_of_isFlat_left`
  and `TorIndependent.symm`, which gives Lemma 10.1 (`BaseChange.isIso_beta_app_of_qcqs`).
* The objects at which flat base change and the projection formula are applied lie in `D_qc` by
  Stacks 08F4 and 08F5
  (`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
  `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`).

### Formal statements

* Objectwise on `D_qc`: Lemmas 6.11 and 10.1 say that `α^K`, `β^K` (natural transformations of
  functors on `D(𝒪)`) are invertible at every object of `D_qc`, i.e. restrict to natural
  isomorphisms on `D_qc`, which is GL26's statement (that `Φ` lands in `D_qc` is Stacks 08FA for
  `f'₁`, and is not needed for invertibility).
* Mathlib conventions as in `FourierMukai/BaseChange/IntegralTransformCube.lean`.

The `FourierMukaiSpaces` layer elaborates `D(𝒪_X)` with `SheafOfModules.instAbelian` at high
priority.  The kernel then becomes very slow (it unfolds AxiomMath's derived categories) when it has
to identify components (`.app E`) of natural transformations built through different spellings
(`(tensorPullPushData …).pull f` against `AlgebraicSpace.pull f`, a named `Prop` against its body).
The bridges are therefore proved as equalities of natural transformations, then specialised with
`congrArg`, and the `D_qc` hypotheses are written out rather than named.

### Non-vacuity

The identity cube on any algebraic space (`FMCube.constFMCube`) satisfies all three `D_qc`
hypotheses (`constFMCube_flatBaseChangeRightQc`, `…LeftQc`, `…projectionFormulaQc`: the base change
and projection maps of identity squares are invertible), and `D_qc` contains a zero object, so
Lemmas 6.11 and 10.1 apply (`isIso_alpha_app_id`, `isIso_beta_app_id`).

## References

* [GL26] Lemmas 6.11 and 10.1, Setup 2.20, Lemma-Definition 7.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 07A7, 08F4, 08F5, 08FA, 08IN,
  08IR, 0A1K, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
  FourierMukai.BaseChange.FMCube
open scoped CategoryTheory.Prod

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Two generic lemmas on mates and pastings -/

section Generic

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Category C₅] [Category C₆]

/-- The components of a mate (Mathlib's `mateEquiv`), through `mate_app` of
`FourierMukai/CategoricalPreliminaries/Mates/Basic.lean`. -/
lemma mateEquiv_app_eq {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} {L₂ : C₃ ⥤ C₄} {R₂ : C₄ ⥤ C₃}
    {G : C₁ ⥤ C₃} {H : C₂ ⥤ C₄} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : G ⋙ L₂ ⟶ L₁ ⋙ H)
    (d : C₂) :
    (mateEquiv adj₁ adj₂ α).app d = adj₂.unit.app (G.obj (R₁.obj d)) ≫
      R₂.map (α.app (R₁.obj d)) ≫ R₂.map (H.map (adj₁.counit.app d)) :=
  mate_app adj₁ adj₂ α d

/-- A component of a horizontal pasting of 2-squares is invertible when the two relevant
components are. -/
lemma isIso_hComp_app {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄}
    {T' : C₂ ⥤ C₅} {R' : C₅ ⥤ C₆} {B' : C₄ ⥤ C₆} (w : TwoSquare T L R B)
    (w' : TwoSquare T' R R' B') (X : C₁) [IsIso (w.app X)] [IsIso (w'.app (T.obj X))] :
    IsIso ((TwoSquare.hComp w w').app X) := by
  simp only [TwoSquare.hComp, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_hom_app, associator_inv_app]
  infer_instance

/-- A component of a vertical pasting of 2-squares is invertible when the two relevant
components are. -/
lemma isIso_vComp_app {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄}
    {L' : C₃ ⥤ C₅} {R'' : C₄ ⥤ C₆} {B'' : C₅ ⥤ C₆} (w : TwoSquare T L R B)
    (w' : TwoSquare B L' R'' B'') (X : C₁) [IsIso (w.app X)] [IsIso (w'.app (L.obj X))] :
    IsIso ((TwoSquare.vComp w w').app X) := by
  simp only [TwoSquare.vComp, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    associator_hom_app, associator_inv_app]
  infer_instance

/-- `θ_□` is invertible if the unit of `Lp'^* ⊣ Rp'_*` and the counit of `Lp^* ⊣ Rp_*` are. -/
lemma isIso_theta_of_isIso {S₀ : Type*} [Category S₀] (P : PullPushData S₀) {X' X Z' Z : S₀}
    {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X} (sq : CommSq p' q' q p)
    [IsIso (P.adj p').unit] [IsIso (P.adj p).counit] : IsIso (P.theta sq) :=
  isIso_mate (P.adj p) (P.adj p') (P.lam sq).hom

/-- The projection map is invertible if the unit and the counit of `Lf^* ⊣ Rf_*` are. -/
lemma isIso_projMap_of_isIso {S₀ : Type*} [Category S₀] (P : TensorPullPushData S₀) {X Y : S₀}
    (f : X ⟶ Y) (K : P.obj Y) [IsIso (P.adj f).unit] [IsIso (P.adj f).counit] :
    IsIso (P.projMap f K) :=
  isIso_mate (P.adj f) (P.adj f) (P.pullTensorRight f K).hom

end Generic

/-! ### The tensor product and Stacks 07A4 -/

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
/-- **The six-functor data of GL26 Setup 2.20 for algebraic spaces**: `pullPushData` (derived
categories, `Lf^*`, `Rf_*`, pseudofunctoriality) with `⊗^L` and Stacks 07A4.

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

variable (C : FMCube (AlgebraicSpaces B S hS))

/-! ### AxiomMath's base change map and projection map are those of GL26 §7.2 -/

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

private lemma comparison_eq {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (w : g' ≫ f = f' ≫ g) :
    ((smallEtaleDerivedModulePullbackCompIso B S hS f' g).hom ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv) =
      (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f' g).hom ≫
        (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS g' f ≪≫
          eqToIso (congrArg (fun f ↦ pull f) w)).inv := by
  rw [smallEtaleDerivedModulePullbackCompIso_eq, smallEtaleDerivedModulePullbackCompIso_eq]

/-- The base change map `θ : Lg^*Rf_* ⟶ Rf'_*L(g')^*` of a commutative square is the mate, with
respect to `Lf^* ⊣ Rf_*` and `L(f')^* ⊣ Rf'_*`, of the isomorphism `L(f')^*Lg^* ≅ L(g')^*Lf^*` of
the pseudofunctor `L(-)^*`. -/
lemma theta_eq_mate {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq f' g' g f) :
    (tensorPullPushData B S hS).toPullPushData.theta sq =
      mateEquiv (pullPushAdj f) (pullPushAdj f')
        ((tensorPullPushData B S hS).toPullPushData.lam sq).hom := rfl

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

/-- **AxiomMath's base change map is `θ_□`** (GL26 Lemma-Definition 7.13, `PullPushData.theta`):
for a commutative square `g' ≫ f = f' ≫ g` of algebraic spaces (Mathlib's `CommSq f' g' g f`),
the component at `E` of the base change map of `tensorPullPushData` is AxiomMath's
`smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E` (Stacks 07A7).  The proof uses that
AxiomMath's two spellings of Stacks 0D6D agree
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`).  (Proved through equalities
of natural transformations: comparing the components directly makes the kernel unfold AxiomMath's
derived categories.) -/
theorem theta_app_eq_baseChangeMap
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : CommSq f' g' g f) (w : g' ≫ f = f' ≫ g) (E : D B S hS X) :
    ((tensorPullPushData B S hS).toPullPushData.theta sq).app E =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w E :=
  congrArg (fun t ↦ NatTrans.app t E)
    ((theta_eq_mate sq).trans ((mate_lam_eq sq w).trans (twoSquare_eq_mate w).symm))

/-- AxiomMath's flat base change
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`), for the face `Y₁₂T = Y₁₂
×_{Y₂} Y₂T`. -/
theorem isIso_baseChangeMap_sq₂ (hfl : IsFlat B S hS C.f'₁.hom)
    (hqc : IsQuasiCompact B S hS C.f'₁.hom) (hqs : IsQuasiSeparated B S hS C.f'₁.hom)
    (E : D B S hS C.Y₁₂) (hE : Dqc C.Y₁₂ E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS C.f'₁ C.t₂ C.g'₁ C.t' C.isPullback₂.w E) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_isFlat C.isPullback₂ hqc hqs hfl E hE

/-- **Flat base change on `D_qc` for the face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`, from AxiomMath**: if
`f'₁ : Y₁₂ ⟶ Y₂` is flat, quasi-compact and quasi-separated, then
`θ₂ : L t₂^* R(f'₁)_* E ⟶ R(g'₁)_* L t'^* E` is invertible for every `E ∈ D_qc(Y₁₂)`.  The proof
uses `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` (Stacks 0A1K/08IR),
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq` (Stacks 0D6D). -/
theorem flatBaseChangeRightQc_of_isFlat
    (hfl : IsFlat B S hS C.f'₁.hom)
    (hqc : IsQuasiCompact B S hS C.f'₁.hom) (hqs : IsQuasiSeparated B S hS C.f'₁.hom) :
    ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E) := fun E hE ↦
  (congrArg IsIso (theta_app_eq_baseChangeMap C.sq₂ C.isPullback₂.w E)).mpr
    (isIso_baseChangeMap_sq₂ C hfl hqc hqs E hE)

/-- The projection map `Rf_*(-) ⊗^L K ⟶ Rf_*(- ⊗^L Lf^*K)` is the mate, with respect to
`Lf^* ⊣ Rf_*`, of the isomorphism `Lf^*(- ⊗^L K) ≅ Lf^*(-) ⊗^L Lf^*K`. -/
lemma projMap_eq_mate {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (K : D B S hS Y) :
    (tensorPullPushData B S hS).projMap f K =
      mateEquiv (pullPushAdj f) (pullPushAdj f)
          ((tensorPullPushData B S hS).pullTensorRight f K).hom :=
  rfl

/-- **AxiomMath's projection map is that of `FMCube`**: the component at `E` of
`TensorPullPushData.projMap f K` (the mate of Stacks 07A4 under `Lf^* ⊣ Rf_*`) is AxiomMath's
`smallEtaleProjectionFormulaMap B S hS f E K`. -/
theorem projMap_app_eq {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (K : D B S hS Y)
    (E : D B S hS X) :
    ((tensorPullPushData B S hS).projMap f K).app E =
      smallEtaleProjectionFormulaMap B S hS f E K := by
  have h : smallEtaleProjectionFormulaMap B S hS f E K =
      (pullPushAdj f).unit.app (tensorObj ((push f).obj E) K) ≫
        (push f).map ((smallEtaleDerivedPullbackTensorIso f).hom.app ((push f).obj E, K)) ≫
          (push f).map (((tensor X).map ((pullPushAdj f).counit.app E)).app ((pull f).obj K)) := by
    rw [smallEtaleProjectionFormulaMap_eq_homEquiv, Adjunction.homEquiv_unit, Functor.map_comp]
    simp
  rw [projMap_eq_mate]
  exact (mateEquiv_app_eq (pullPushAdj f) (pullPushAdj f)
    ((tensorPullPushData B S hS).pullTensorRight f K).hom E).trans h.symm

/-- **The projection formula on `D_qc` for `t'`, from AxiomMath**: if `t' : Y₁₂T ⟶ Y₁₂` is
quasi-compact and quasi-separated, `R t'_* E ⊗^L K ⟶ R t'_*(E ⊗^L L t'^* K)` is invertible for
`E ∈ D_qc(Y₁₂T)`, `K ∈ D_qc(Y₁₂)`.  The proof uses
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap` (Stacks 08IN). -/
theorem projectionFormulaQc_of (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) :
    ∀ K : D B S hS C.Y₁₂, Dqc C.Y₁₂ K → ∀ E : D B S hS C.Y₁₂T, Dqc C.Y₁₂T E →
      IsIso (((tensorPullPushData B S hS).projMap C.t' K).app E) := fun K hK E hE ↦
  (congrArg IsIso (projMap_app_eq C.t' K E)).mpr
    (isIso_smallEtaleProjectionFormulaMap B S hS C.t' hqc hqs E hE K hK)

/-! ### Lemmas 6.11 and 10.1 -/

/-- The components of `α^K` at objects of `D_qc(Y₁)` are invertible, for `K ∈ D_qc(Y₁₂)`. -/
theorem isIso_alpha_app (h : ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E))
    {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K) {E : D B S hS C.Y₁}
    (hE : Dqc C.Y₁ E) : IsIso ((C.alpha (tensorPullPushData B S hS) K).app E) := by
  have : IsIso (((tensorPullPushData B S hS).theta C.sq₂).app
      (((tensorPullPushData B S hS).tensorRight C.Y₁₂ K).obj
        (((tensorPullPushData B S hS).pull C.f'₂).obj E))) :=
    h _ (AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor C.Y₁₂ _ _
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS C.f'₂ E
      hE) hK)
  have : IsIso ((TwoSquare.hComp ((tensorPullPushData B S hS).pullTensorRight C.t' K).hom
      ((tensorPullPushData B S hS).theta C.sq₂)).app
        (((tensorPullPushData B S hS).pull C.f'₂).obj E)) := isIso_hComp_app _ _ _
  have : IsIso (((tensorPullPushData B S hS).lam C.sq₁).hom.app E) :=
    (((tensorPullPushData B S hS).lam C.sq₁).app E).isIso_hom
  exact isIso_hComp_app _ _ _

/-- **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`) for algebraic spaces: in the
situation of Setup 2.20, for `K ∈ D_qc(Y₁ ×_S Y₂)` the natural transformation
`α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` (`FMCube.alpha`, of functors `D(Y₁) ⥤ D(Y₂ ×_S T)`) is
invertible at every object of `D_qc(Y₁)`; i.e. it restricts to a natural isomorphism of functors on
`D_qc(Y₁)`, which is GL26's statement.  Hypotheses: flat base change on `D_qc` for the face
`Y₁₂T = Y₁₂ ×_{Y₂} Y₂T` (`flatBaseChangeRightQc_of_isFlat`, used by `isIso_alpha_app_of_isFlat`),
Stacks 08F4 and 08F5. -/
theorem isIso_alpha_app_of_flatBaseChangeRightQc (h : ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E))
    {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K) :
    ∀ E : D B S hS C.Y₁, Dqc C.Y₁ E → IsIso ((C.alpha (tensorPullPushData B S hS) K).app E) :=
  fun _ hE ↦ isIso_alpha_app C h hK hE

/-- **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`) for algebraic spaces: for
the cube obtained by base change along `t` (`FMCube`) with `p₂ = f'₁ : Y₁ ×_S Y₂ ⟶ Y₂` flat,
quasi-compact and quasi-separated, and `K ∈ D_qc(Y₁ ×_S Y₂)`,
`α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` is invertible at every object of `D_qc(Y₁)`: the
hypotheses of the lemma; the proof uses 0A1K/08IR
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`), 0D6D
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`), 08F4, 08F5.

Source statement: "Let `t : T → S`, `f₁ : Y₁ → S` and `f₂ : Y₂ → S` be morphisms of algebraic
spaces, and consider the commutative diagram (`diag:fm_cube_pullback`) obtained by base change
along `t`.  Suppose `p₂` is flat, quasi-compact and quasi-separated.  [...]  Let
`K ∈ D_qc(Y₁ ×_S Y₂)`.  Then on `D_qc` there is a natural isomorphism
`α^K : Lt₂^* ∘ Φ_K → Φ_{L(t')^*K} ∘ Lt₁^*`."  The isomorphism on `D_qc` is rendered as the
invertibility of `α^K` at every object of `D_qc(Y₁)`. -/
@[paper GL26 "lem:fm_cube_flat_base_change_natural_isomorphism"]
theorem isIso_alpha_app_of_isFlat
    (hfl : IsFlat B S hS C.f'₁.hom)
    (hqc : IsQuasiCompact B S hS C.f'₁.hom) (hqs : IsQuasiSeparated B S hS C.f'₁.hom)
    {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K) :
    ∀ E : D B S hS C.Y₁, Dqc C.Y₁ E → IsIso ((C.alpha (tensorPullPushData B S hS) K).app E) :=
  isIso_alpha_app_of_flatBaseChangeRightQc C (flatBaseChangeRightQc_of_isFlat C hfl hqc hqs)
      hK

/-- **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`) for algebraic spaces: in the
situation of Setup 2.20, for `K ∈ D_qc(Y₁ ×_S Y₂)` the natural transformation
`β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` (`FMCube.beta`, of functors `D(Y₁ ×_S T) ⥤ D(Y₂)`) is
invertible at every object of `D_qc(Y₁ ×_S T)`, i.e. restricts to a natural isomorphism on
`D_qc(Y₁ ×_S T)`.  Hypotheses: flat base change on `D_qc` for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`
(`flatBaseChangeLeftQc_of_isFlat`, see the module docstring), the projection formula on `D_qc` for
`t'` (`projectionFormulaQc_of`, used by `isIso_beta_app_of_flatBaseChangeLeftQc`), and Stacks 08F4.
-/
theorem isIso_beta_app_of_projectionFormulaQc (h : ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E))
    (hp : ∀ K : D B S hS C.Y₁₂, Dqc C.Y₁₂ K → ∀ E : D B S hS C.Y₁₂T, Dqc C.Y₁₂T E →
      IsIso (((tensorPullPushData B S hS).projMap C.t' K).app E))
    {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K) :
    ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E → IsIso ((C.beta (tensorPullPushData B S hS) K).app E) := by
  intro E hE
  have : IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E) := h E hE
  have : IsIso (((tensorPullPushData B S hS).projMap C.t' K).app
      (((tensorPullPushData B S hS).pull C.g'₂).obj E)) := hp K hK _
        (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS C.g'₂ E
        hE)
  have : IsIso ((TwoSquare.vComp ((tensorPullPushData B S hS).projMap C.t' K)
      ((tensorPullPushData B S hS).rho C.sq₂).hom).app
        (((tensorPullPushData B S hS).pull C.g'₂).obj E)) := isIso_vComp_app _ _ _
  exact isIso_vComp_app _ _ _

/-- **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`) for algebraic spaces, with the
projection formula given by AxiomMath
(`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`, Stacks 08IN) for `t'` quasi-compact
and quasi-separated.  The hypothesis `h` is flat base change on `D_qc` for the face
`Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`; it holds for `p₁ = f'₂` flat and `t₁` quasi-compact and quasi-separated
(`flatBaseChangeLeftQc_of_isFlat`, Stacks 08IR), which gives `BaseChange.isIso_beta_app_of_isFlat`.
The statement as printed is `BaseChange.isIso_beta_app_of_qcqs`. -/
@[paper GL26 "lem:fm_cube_pullback_natural_isomorphism"
  "flat base change for one face as a hypothesis"]
theorem isIso_beta_app_of_flatBaseChangeLeftQc (h : ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E))
    (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K) :
    ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E → IsIso ((C.beta (tensorPullPushData B S hS) K).app E) :=
  isIso_beta_app_of_projectionFormulaQc C h (projectionFormulaQc_of C hqc hqs) hK

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces: `β^K` is
the right mate of `α^K` (`FMCube.mateEquiv_alpha_eq_beta` for `tensorPullPushData`). -/
theorem mateEquiv_alpha_eq_beta_tensorPullPushData (K : D B S hS C.Y₁₂) :
    mateEquiv (pullPushAdj C.t₁) (pullPushAdj C.t₂) (C.alpha (tensorPullPushData B S hS) K) =
      C.beta (tensorPullPushData B S hS) K :=
  C.mateEquiv_alpha_eq_beta (tensorPullPushData B S hS) K

/-! ### Non-vacuity: the identity cube -/

section NonVacuity

variable (X : AlgebraicSpaces B S hS)

instance isIso_pullPushAdj_id_unit : IsIso (pullPushAdj (𝟙 X)).unit := by
  have hff : (pull (𝟙 X)).FullyFaithful :=
    (Functor.FullyFaithful.id (D B S hS X)).ofIso
      ((DerivedPullbackComposition.canonical B S hS).idIso X).symm
  have := hff.full
  have := hff.faithful
  infer_instance

instance isIso_pullPushAdj_id_counit : IsIso (pullPushAdj (𝟙 X)).counit := by
  have hff : (push (𝟙 X)).FullyFaithful :=
    (Functor.FullyFaithful.id (D B S hS X)).ofIso ((pullPushData B S hS).pushId X).symm
  have := hff.full
  have := hff.faithful
  infer_instance

instance isIso_tensorPullPushData_adj_id_unit :
    IsIso ((tensorPullPushData B S hS).adj (𝟙 X)).unit :=
  isIso_pullPushAdj_id_unit X

instance isIso_tensorPullPushData_adj_id_counit :
    IsIso ((tensorPullPushData B S hS).adj (𝟙 X)).counit :=
  isIso_pullPushAdj_id_counit X

private lemma isIso_theta_const_sq₂ :
    IsIso ((tensorPullPushData B S hS).theta (constFMCube (AlgebraicSpaces B S hS) X).sq₂) :=
  isIso_theta_of_isIso (p := 𝟙 X) (p' := 𝟙 X) _ _

private lemma isIso_theta_const_sq₁ :
    IsIso ((tensorPullPushData B S hS).theta (constFMCube (AlgebraicSpaces B S hS) X).sq₁) :=
  isIso_theta_of_isIso (p := 𝟙 X) (p' := 𝟙 X) _ _

private lemma isIso_projMap_id (K : D B S hS X) :
    IsIso ((tensorPullPushData B S hS).projMap (𝟙 X) K) :=
  isIso_projMap_of_isIso _ _ _

/-- In the identity cube on `X` (`FMCube.constFMCube`), the base change map of the face `sq₂` is
invertible on `D_qc`: the hypothesis of `isIso_alpha_app_of_flatBaseChangeRightQc` holds. -/
theorem constFMCube_flatBaseChangeRightQc :
    ∀ E : D B S hS X, Dqc X E → IsIso (((tensorPullPushData B S hS).theta
      (constFMCube (AlgebraicSpaces B S hS) X).sq₂).app E) := fun E _ ↦
  @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_theta_const_sq₂ X) E

/-- In the identity cube on `X` (`FMCube.constFMCube`), the base change map of the face `sq₁` is
invertible on `D_qc`. -/
theorem constFMCube_flatBaseChangeLeftQc :
    ∀ E : D B S hS X, Dqc X E → IsIso (((tensorPullPushData B S hS).theta
      (constFMCube (AlgebraicSpaces B S hS) X).sq₁).app E) := fun E _ ↦
  @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_theta_const_sq₁ X) E

/-- The projection formula on `D_qc` holds for `𝟙 X`; with `constFMCube_flatBaseChangeLeftQc` this
gives the hypotheses of `isIso_beta_app_of_projectionFormulaQc` for the identity cube. -/
theorem constFMCube_projectionFormulaQc :
    ∀ K : D B S hS X, Dqc X K → ∀ E : D B S hS X, Dqc X E →
      IsIso (((tensorPullPushData B S hS).projMap (𝟙 X) K).app E) := fun K _ E _ ↦
  @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_projMap_id X K) E

/-- A zero object of `D(𝒪_X)` (the derived category has one). -/
noncomputable def zeroObj : D B S hS X :=
  Classical.choose (Limits.HasZeroObject.zero (C := D B S hS X))

/-- The object `zeroObj X` of `D(𝒪_X)` is a zero object. -/
lemma isZero_zeroObj : Limits.IsZero (zeroObj X) :=
  Classical.choose_spec (Limits.HasZeroObject.zero (C := D B S hS X))

/-- Lemma 6.11 applies to the identity cube, at a zero kernel. -/
theorem isIso_alpha_app_id :
    ∀ E : D B S hS X, Dqc X E → IsIso (((constFMCube (AlgebraicSpaces B S hS) X).alpha
      (tensorPullPushData B S hS) (zeroObj X)).app E) :=
  isIso_alpha_app_of_flatBaseChangeRightQc (constFMCube (AlgebraicSpaces B S hS) X)
      (constFMCube_flatBaseChangeRightQc X)
    (Dqc_of_isZero (isZero_zeroObj X))

/-- Lemma 10.1 applies to the identity cube, at a zero kernel. -/
theorem isIso_beta_app_id :
    ∀ E : D B S hS X, Dqc X E → IsIso (((constFMCube (AlgebraicSpaces B S hS) X).beta
      (tensorPullPushData B S hS) (zeroObj X)).app E) :=
  isIso_beta_app_of_projectionFormulaQc (constFMCube (AlgebraicSpaces B S hS) X)
      (constFMCube_flatBaseChangeLeftQc X)
    (constFMCube_projectionFormulaQc X) (Dqc_of_isZero (isZero_zeroObj X))

end NonVacuity

end FourierMukai.BaseChange
