/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.ProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.TensorPullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeFinitePresentation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.IntegralTransformCube
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
public import TriangulatedCategories.Mates.Basic

/-!
# The base change morphisms of integral transforms are invertible on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26).  The *cube*
of morphisms `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S`, `t : T ⟶ S` consists of the fibre product `Y₁₂ = Y₁ ×_S
Y₂`, the base changes `Y₁T`, `Y₂T`, `Y₁₂T` of `Y₁`, `Y₂`, `Y₁₂` along `t`, and their projections.

* **Setup 2.20** (`setup:fm_cube_pullback`): a cube of algebraic spaces is an
  `FMCube (AlgebraicSpaces B S hS)`
  (`FourierMukaiTheory/BaseChange/IntegralTransformCube.lean`); the
  functors are those of `tensorPullPushData B S hS`: `D(𝒪_X)`, `Lf^*`, `Rf_*`, `⊗^L` and
  `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` of AxiomMath, with the pseudofunctoriality of
  `AlgebraicSpace/DerivedCategoriesOfSpaces/BaseChange/PullPush.lean`;
* **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`):
  `isIso_alpha_app_of_flatBaseChangeRightQc`, `isIso_alpha_app_of_isFlat`;
* **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`):
  `isIso_beta_app_of_projectionFormulaQc`, `isIso_beta_app_of_flatBaseChangeLeftQc`;
* **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`):
  `mateEquiv_alpha_eq_beta_tensorPullPushData`.

The 2-cells are `FMCube.alpha`, `FMCube.beta` for
`P = tensorPullPushData B S hS`.

## Main results

* `DCAG.BaseChange.isIso_theta_app_sq₂_of_isFlat`: flat base change on `D_qc` for the
  face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`, from AxiomMath: if `f'₁ : Y₁₂ ⟶ Y₂` is flat, quasi-compact and
  quasi-separated, then `θ₂ : L t₂^* R(f'₁)_* E ⟶ R(g'₁)_* L t'^* E` is invertible for every `E ∈
  D_qc(Y₁₂)`.
* `DCAG.BaseChange.projMap_app_eq`: AxiomMath's projection map is that of `FMCube`: the
  component at `E` of `TensorPullPushData.projMap f K` (the mate of the tensor isomorphism of `Lf^*`
  under `Lf^* ⊣ Rf_*`) is AxiomMath's `smallEtaleProjectionFormulaMap B S hS f E K`.
* `DCAG.BaseChange.isIso_projMap_app_of_isQuasiCompact`: the projection formula on `D_qc` for `t'`,
  from AxiomMath: if `t' : Y₁₂T ⟶ Y₁₂` is quasi-compact and quasi-separated, `R t'_* E ⊗^L K ⟶ R
  t'_*(E ⊗^L L t'^* K)` is invertible for `E ∈ D_qc(Y₁₂T)`, `K ∈ D_qc(Y₁₂)`.
* `DCAG.BaseChange.isIso_alpha_app_of_isFlat`: Lemma 6.11
  (`lem:fm_cube_flat_base_change_natural_isomorphism`) for algebraic spaces: for the cube obtained
  by base change along `t` (`FMCube`) with `p₂ = f'₁ : Y₁ ×_S Y₂ ⟶ Y₂` flat, quasi-compact and
  quasi-separated, and `K ∈ D_qc(Y₁ ×_S Y₂)`, `α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` is
  invertible at every object of `D_qc(Y₁)`, by flat base change
  (`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`).
* `DCAG.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc`: Lemma 10.1
  (`lem:fm_cube_pullback_natural_isomorphism`) for algebraic spaces, with the projection formula
  given by AxiomMath (`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`)
  for `t'` quasi-compact and quasi-separated.

## Implementation notes

### Flat base change and the projection formula

Over spaces, flat base change and the projection formula hold on `D_qc`, not on all of `D(𝒪)`, and
Lemmas 6.11 and 10.1 are stated objectwise: `α^K` and `β^K` are invertible at the objects of `D_qc`
if the base change maps and the projection map are (`∀ E, Dqc E → IsIso …`).

* `isIso_theta_app_sq₂_of_isFlat`: flat base change for the face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T` (Lemma
  6.11), for `f'₁` flat, quasi-compact and quasi-separated; from AxiomMath's
  `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`, whose
  base change map is the `θ_□` of GL26 Lemma-Definition 7.13 (`theta_app_eq_baseChangeMap`, by
  `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`).
* `isIso_projMap_app_of_isQuasiCompact`: the projection formula for `t'` (Lemma 10.1), quasi-compact
  and quasi-separated; from AxiomMath's
  `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`, whose projection map
  is that of `FMCube` (`projMap_app_eq`).
* Flat base change for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T` (Lemma 10.1) is a hypothesis here: the
  *pulled* morphism `f'₂` is flat, the pushed morphism `t₁` is not.  It is
  `flatBaseChangeLeftQc_of_isFlat`, which gives Lemma 10.1 (`BaseChange.isIso_beta_app_of_qcqs`).

### Formal statements

* Objectwise on `D_qc`: Lemmas 6.11 and 10.1 say that `α^K`, `β^K` (natural transformations of
  functors on `D(𝒪)`) are invertible at every object of `D_qc`, i.e. restrict to natural
  isomorphisms on `D_qc`, which is GL26's statement (that `Φ` lands in `D_qc` holds for `f'₁`
  quasi-compact and quasi-separated, and is not needed for invertibility).
* Mathlib conventions as in
  `FourierMukaiTheory/BaseChange/IntegralTransformCube.lean`.

The `DerivedCategoriesAndAlgebraicGeometrySpaces` layer elaborates `D(𝒪_X)` with
`SheafOfModules.instAbelian` at high
priority.  The kernel then becomes very slow (it unfolds AxiomMath's derived categories) when it has
to identify components (`.app E`) of natural transformations built through different spellings
(`(tensorPullPushData …).pull f` against `AlgebraicSpace.pull f`, a named `Prop` against its body).
The bridges are therefore proved as equalities of natural transformations, then specialised with
`congrArg`, and the `D_qc` hypotheses are written out rather than named.

### Non-vacuity

The identity cube on any algebraic space (`FMCube.constFMCube`) satisfies all three `D_qc`
hypotheses (`isIso_theta_app_sq₂_constFMCube`, `…LeftQc`, `…projectionFormulaQc`: the base change
and projection maps of identity squares are invertible), and `D_qc` contains a zero object, so
`α^K` and `β^K` are invertible for it (`isIso_alpha_app_id`, `isIso_beta_app_id`).

## References

* [GL26] Lemmas 6.11 and 10.1, Setup 2.20, Lemma-Definition 7.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 07A7, 08F4, 08F5, 08FA, 08IN,
  08IR, 0A1K, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.BaseChange.FMCube
open scoped CategoryTheory.Prod

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Two generic lemmas on mates and pastings -/

section Generic

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Category C₅] [Category C₆]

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

variable (C : FMCube (AlgebraicSpaces B S hS))

/-! ### AxiomMath's base change map and projection map are the mates of the cube -/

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
theorem isIso_theta_app_sq₂_of_isFlat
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
`TensorPullPushData.projMap f K`, the mate of `Lf^*(E' ⊗^L K) ≅ Lf^*E' ⊗^L Lf^*K` under
`Lf^* ⊣ Rf_*`, is AxiomMath's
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
  exact (mate_app (pullPushAdj f) (pullPushAdj f)
    ((tensorPullPushData B S hS).pullTensorRight f K).hom E).trans h.symm

/-- **The projection formula on `D_qc` for `t'`, from AxiomMath**: if `t' : Y₁₂T ⟶ Y₁₂` is
quasi-compact and quasi-separated, `R t'_* E ⊗^L K ⟶ R t'_*(E ⊗^L L t'^* K)` is invertible for
`E ∈ D_qc(Y₁₂T)`, `K ∈ D_qc(Y₁₂)`.  The proof uses
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap` (Stacks 08IN). -/
theorem isIso_projMap_app_of_isQuasiCompact (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) :
    ∀ K : D B S hS C.Y₁₂, Dqc C.Y₁₂ K → ∀ E : D B S hS C.Y₁₂T, Dqc C.Y₁₂T E →
      IsIso (((tensorPullPushData B S hS).projMap C.t' K).app E) := fun K hK E hE ↦
  (congrArg IsIso (projMap_app_eq C.t' K E)).mpr
    (isIso_smallEtaleProjectionFormulaMap B S hS C.t' hqc hqs E hE K hK)

/-! ### The base change morphisms `α^K` and `β^K` -/

/-- **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`) for algebraic spaces: in a
cube of algebraic spaces (`FMCube`), for `K ∈ D_qc(Y₁ ×_S Y₂)` the natural transformation
`α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` (`FMCube.alpha`, of functors `D(Y₁) ⥤ D(Y₂ ×_S T)`) is
invertible at every object of `D_qc(Y₁)`; i.e. it restricts to a natural isomorphism of functors on
`D_qc(Y₁)`, which is GL26's statement.  The hypothesis is flat base change on `D_qc` for the face
`Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`; it holds for flat, quasi-compact and quasi-separated `f'₁` by
`isIso_theta_app_sq₂_of_isFlat`, which gives `isIso_alpha_app_of_isFlat`. -/
theorem isIso_alpha_app_of_flatBaseChangeRightQc (h : ∀ E : D B S hS C.Y₁₂, Dqc C.Y₁₂ E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₂).app E))
    {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K) :
    ∀ E : D B S hS C.Y₁, Dqc C.Y₁ E → IsIso ((C.alpha (tensorPullPushData B S hS) K).app E) := by
  intro E hE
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
  isIso_alpha_app_of_flatBaseChangeRightQc C (isIso_theta_app_sq₂_of_isFlat C hfl hqc hqs)
      hK

/-- **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`) for algebraic spaces: in a cube of
algebraic spaces (`FMCube`), for `K ∈ D_qc(Y₁ ×_S Y₂)` the natural transformation
`β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` (`FMCube.beta`, of functors `D(Y₁ ×_S T) ⥤ D(Y₂)`) is
invertible at every object of `D_qc(Y₁ ×_S T)`, i.e. restricts to a natural isomorphism on
`D_qc(Y₁ ×_S T)`.  Hypotheses: flat base change on `D_qc` for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`
(`flatBaseChangeLeftQc_of_isFlat`, see the module docstring) and the projection formula on `D_qc`
for `t'` (`isIso_projMap_app_of_isQuasiCompact`, used by `isIso_beta_app_of_flatBaseChangeLeftQc`).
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
(`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`) for `t'` quasi-compact
and quasi-separated.  The hypothesis `h` is flat base change on `D_qc` for the face
`Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`; it holds for `p₁ = f'₂` flat and `t₁` quasi-compact and quasi-separated
(`flatBaseChangeLeftQc_of_isFlat`), which gives `BaseChange.isIso_beta_app_of_isFlat`.
The statement as printed is `BaseChange.isIso_beta_app_of_qcqs`. -/
@[paper GL26 "lem:fm_cube_pullback_natural_isomorphism"
  "flat base change for one face as a hypothesis"]
theorem isIso_beta_app_of_flatBaseChangeLeftQc (h : ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E))
    (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K) :
    ∀ E : D B S hS C.Y₁T, Dqc C.Y₁T E → IsIso ((C.beta (tensorPullPushData B S hS) K).app E) :=
  isIso_beta_app_of_projectionFormulaQc C h (isIso_projMap_app_of_isQuasiCompact C hqc hqs) hK

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces: `β^K` is
the right mate of `α^K` (`FMCube.mateEquiv_alpha_eq_beta` for `tensorPullPushData`). -/
theorem mateEquiv_alpha_eq_beta_tensorPullPushData (K : D B S hS C.Y₁₂) :
    mateEquiv (pullPushAdj C.t₁) (pullPushAdj C.t₂) (C.alpha (tensorPullPushData B S hS) K) =
      C.beta (tensorPullPushData B S hS) K :=
  C.mateEquiv_alpha_eq_beta (tensorPullPushData B S hS) K

/-! ### Non-vacuity: the identity cube -/

section NonVacuity

variable (X : AlgebraicSpaces B S hS)

instance instIsIsoPullPushAdjIdUnit : IsIso (pullPushAdj (𝟙 X)).unit := by
  have hff : (pull (𝟙 X)).FullyFaithful :=
    (Functor.FullyFaithful.id (D B S hS X)).ofIso
      ((DerivedPullbackComposition.canonical B S hS).idIso X).symm
  have := hff.full
  have := hff.faithful
  infer_instance

instance instIsIsoPullPushAdjIdCounit : IsIso (pullPushAdj (𝟙 X)).counit := by
  have hff : (push (𝟙 X)).FullyFaithful :=
    (Functor.FullyFaithful.id (D B S hS X)).ofIso ((pullPushData B S hS).pushId X).symm
  have := hff.full
  have := hff.faithful
  infer_instance

instance instIsIsoTensorPullPushDataAdjIdUnit :
    IsIso ((tensorPullPushData B S hS).adj (𝟙 X)).unit :=
  instIsIsoPullPushAdjIdUnit X

instance instIsIsoTensorPullPushDataAdjIdCounit :
    IsIso ((tensorPullPushData B S hS).adj (𝟙 X)).counit :=
  instIsIsoPullPushAdjIdCounit X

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
theorem isIso_theta_app_sq₂_constFMCube :
    ∀ E : D B S hS X, Dqc X E → IsIso (((tensorPullPushData B S hS).theta
      (constFMCube (AlgebraicSpaces B S hS) X).sq₂).app E) := fun E _ ↦
  @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_theta_const_sq₂ X) E

/-- In the identity cube on `X` (`FMCube.constFMCube`), the base change map of the face `sq₁` is
invertible on `D_qc`. -/
theorem isIso_theta_app_sq₁_constFMCube :
    ∀ E : D B S hS X, Dqc X E → IsIso (((tensorPullPushData B S hS).theta
      (constFMCube (AlgebraicSpaces B S hS) X).sq₁).app E) := fun E _ ↦
  @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_theta_const_sq₁ X) E

/-- The projection formula on `D_qc` holds for `𝟙 X`; with `isIso_theta_app_sq₁_constFMCube` this
gives the hypotheses of `isIso_beta_app_of_projectionFormulaQc` for the identity cube. -/
theorem isIso_projMap_app_constFMCube :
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
      (isIso_theta_app_sq₂_constFMCube X)
    (dqc_of_isZero (isZero_zeroObj X))

/-- Lemma 10.1 applies to the identity cube, at a zero kernel. -/
theorem isIso_beta_app_id :
    ∀ E : D B S hS X, Dqc X E → IsIso (((constFMCube (AlgebraicSpaces B S hS) X).beta
      (tensorPullPushData B S hS) (zeroObj X)).app E) :=
  isIso_beta_app_of_projectionFormulaQc (constFMCube (AlgebraicSpaces B S hS) X)
      (isIso_theta_app_sq₁_constFMCube X)
    (isIso_projMap_app_constFMCube X) (dqc_of_isZero (isZero_zeroObj X))

end NonVacuity

end DCAG.BaseChange
