/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.ProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.ThetaSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Quot.SmallEtaleDerivedTensorPairingSheafHom
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.MonoidalBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Characterizations
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Diagonal
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced
public import TriangulatedCategories.Mates.SectionBaseChange

/-!
# The transform with kernel `𝒪` and the counit of `Lπ^* ⊣ Rπ_*`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* ([GL26]), for the
proof of **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`).  Let `π : C ⟶ P` be a morphism
with projections `p₁, p₂ : C ×_P C ⟶ C` and diagonal `Δ`.

## Main definitions

* `structureEval π : Φ_𝒪 ⟶ 𝟭`: the map induced by the morphism of kernels `𝒪 ⟶ RΔ_*𝒪`
  (`structureUnit Δ`), followed by `Φ_{RΔ_*𝒪} ⟶ 𝟭` of [GL26, Lemma 2.25]
  (`IntegralTransform.diagTrans`).
* `structureBaseChange π : Lπ^*Rπ_* ⟶ Φ_𝒪`: the base change map `Lπ^*Rπ_* ⟶ Rp₂_*Lp₁^*`, an
  isomorphism on `D_qc(C)` for `π` flat, quasi-compact and quasi-separated
  (`isIso_structureBaseChange_app`, Stacks 08IR and 0A1K).

## Main results

* `structureBaseChange_comp_structureEval`: under the base change map, `Φ_𝒪 ⟶ 𝟭` is the counit of
  `Lπ^* ⊣ Rπ_*`.

## Implementation notes

The constructions are made for a section `Δ : C ⟶ W` of two morphisms `p, q : W ⟶ C` with
`p ≫ π = q ≫ π`, and applied to the diagonal.  By the projection formula at the unit of the
structure sheaf (`structureUnit_projectionFormulaMap`) the evaluation is `Rq_*` of the unit of
`LΔ^* ⊣ RΔ_*` (`map_tensorRightUnitor_inv_comp_sectionEval`).  The base change maps of the squares
`𝟙 ≫ 𝟙 = Δ ≫ q` and `q ≫ π = p ≫ π` compose to that of the rectangle, which is the counit
(`theta_comp_whiskerLeft_unit`, [GL26, Lemma 7.17 (1)]).

## References

* [GL26] Lemmas 2.25 and 7.17.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 08IR, 0A1K.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform.Elliptic

open DCAG.BaseChange DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {C P W : AlgebraicSpaces B S hS}

/-- `LΔ^*` of the unit `𝒪 ⟶ RΔ_*𝒪`, followed by the counit, is `LΔ^*𝒪 ≅ 𝒪` (triangle identity). -/
theorem pull_structureUnit_counit {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y) :
    (pull g).map (structureUnit g) ≫ (pullPushAdj g).counit.app (structureObj X) =
      (pullStructureIso g).hom := by
  rw [IntegralTransform.Elliptic.structureUnit_eq, Functor.map_comp, Category.assoc]
  have h := (pullPushAdj g).counit.naturality (pullStructureIso g).hom
  have h' := (pullPushAdj g).left_triangle_components (structureObj Y)
  exact (congrArg (fun t ↦ (pull g).map ((pullPushAdj g).unit.app (structureObj Y)) ≫ t) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pullStructureIso g).hom) h').trans
      (Category.id_comp _)))

/-- **The projection formula at the unit of the structure sheaf.**  For `g : X ⟶ Y` and
`A ∈ D(𝒪_Y)`, the composite `A ⊗ 𝒪_Y ⟶ A ⊗ Rg_*𝒪_X ≅ Rg_*𝒪_X ⊗ A ⟶ Rg_*(𝒪_X ⊗ Lg^*A)` of the
unit `𝒪_Y ⟶ Rg_*𝒪_X`, the symmetry and the projection map is the unit of `Lg^* ⊣ Rg_*` at
`A ⊗ 𝒪_Y` followed by `Rg_*` of `Lg^*(A ⊗ 𝒪_Y) ≅ Lg^*(𝒪_Y ⊗ A) ≅ Lg^*𝒪_Y ⊗ Lg^*A ≅ 𝒪_X ⊗ Lg^*A`. -/
theorem structureUnit_projectionFormulaMap {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    (A : D B S hS Y) :
    ((tensor Y).obj A).map (structureUnit g) ≫
        ((tensorBraiding Y).inv.app ((push g).obj (structureObj X))).app A ≫
          smallEtaleProjectionFormulaMap B S hS g (structureObj X) A =
      (pullPushAdj g).unit.app (tensorObj A (structureObj Y)) ≫
        (push g).map ((pull g).map (((tensorBraiding Y).inv.app (structureObj Y)).app A) ≫
          (smallEtaleDerivedPullbackTensorIso g).hom.app (structureObj Y, A) ≫
            ((tensor X).map (pullStructureIso g).hom).app ((pull g).obj A)) := by
  apply ((pullPushAdj g).homEquiv _ _).symm.injective
  have hr : ∀ {M : D B S hS Y} {N : D B S hS X} (k : (pull g).obj M ⟶ N),
      ((pullPushAdj g).homEquiv M N).symm ((pullPushAdj g).unit.app M ≫ (push g).map k) = k :=
    fun k ↦ by rw [← Adjunction.homEquiv_unit, Equiv.symm_apply_apply]
  rw [hr, ← Category.assoc, smallEtaleProjectionFormulaMap_eq_homEquiv,
    Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  -- naturality of the symmetry
  have h1 := congrArg (fun t ↦ NatTrans.app t A)
    ((tensorBraiding Y).inv.naturality (structureUnit g))
  simp only [NatTrans.comp_app, Functor.flip_map_app] at h1
  rw [h1, Functor.map_comp, Category.assoc]
  congr 1
  -- naturality of Stacks 07A4
  rw [← Category.assoc, ← Mates.pullTensorIso_naturality_left g (structureUnit g) A,
    Category.assoc]
  congr 1
  rw [DCAG.Cohomology.DerivedProjectionFormula.uncurry_map_id_right, ← NatTrans.comp_app,
    ← Functor.map_comp, pull_structureUnit_counit]

/-- The symmetry of `⊗^L` is AxiomMath's `DerivedTensorProduct.braiding`. -/
theorem tensorBraiding_inv_app_app (X : AlgebraicSpaces B S hS) (K A : D B S hS X) :
    ((tensorBraiding X).inv.app K).app A =
      ((smallEtaleDerivedTensorProduct B S hS X).braiding A K).hom := by
  let R := (smallEtaleRingedSite B S hS X.1 X.2).O
  have h := @SymmetricCategory.braiding_swap_eq_inv_braiding _ _
    (DCAG.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal R)
    (DCAG.SheafOfModules.DerivedMonoidalGeneral.derivedSymmetric R) K A
  exact (Category.assoc _ _ _).trans (congrArg (fun t ↦
    (((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app A).app K).inv ≫ t ≫
      (((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app K).app A).hom) h.symm)

/-- **The unit law of `⊗^L` is compatible with pullback**: for `g : X ⟶ Y` and `A ∈ D(𝒪_Y)`, `Lg^*`
of `A ≅ A ⊗^L 𝒪 ≅ 𝒪 ⊗^L A`, followed by `Lg^*(𝒪 ⊗^L A) ≅ Lg^*𝒪 ⊗^L Lg^*A ≅ 𝒪 ⊗^L Lg^*A`, is
`Lg^*A ≅ Lg^*A ⊗^L 𝒪 ≅ 𝒪 ⊗^L Lg^*A` (AxiomMath's
`smallEtaleDerivedPullbackTensorIso_structureIso`). -/
theorem map_tensorRightUnitor_inv {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y) (A : D B S hS Y) :
    (pull g).map ((tensorRightUnitor Y).inv.app A) ≫
      (pull g).map (((tensorBraiding Y).inv.app (structureObj Y)).app A) ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (structureObj Y, A) ≫
          ((tensor X).map (pullStructureIso g).hom).app ((pull g).obj A) =
      (tensorRightUnitor X).inv.app ((pull g).obj A) ≫
        ((tensorBraiding X).inv.app (structureObj X)).app ((pull g).obj A) := by
  have e (X : AlgebraicSpaces B S hS) (K : D B S hS X) :
      (tensorRightUnitor X).inv.app K ≫ ((tensorBraiding X).inv.app (structureObj X)).app K =
        (smallEtaleDerivedTensorStructureIso X K).hom := by
    rw [tensorBraiding_inv_app_app, tensorRightUnitor_eq]
    rfl
  refine ((pull g).map_comp_assoc _ _ _).symm.trans ?_
  rw [e, e]
  exact smallEtaleDerivedPullbackTensorIso_structureIso g A

section Section

variable (Δ : C ⟶ W) (p q : W ⟶ C) (hp : Δ ≫ p = 𝟙 C) (hq : Δ ≫ q = 𝟙 C) (π : C ⟶ P)
  (w : p ≫ π = q ≫ π)

/-- `F ↦ Lp^*F ⊗^L 𝒪_W`, so that the transform with kernel `𝒪_W` is this functor followed by
`Rq_*`.  An abbreviation, so that the lemmas on the values of a composite functor apply. -/
abbrev pullUnit : D B S hS C ⥤ D B S hS W :=
  pull p ⋙ (tensor W).flip.obj (structureObj W)

/-- The map of transforms induced by the morphism of kernels `𝒪_W ⟶ RΔ_*𝒪_C`, followed by
`IntegralTransform.sectionTrans`. -/
def sectionEval : spanTransform p q (structureObj W) ⟶ 𝟭 (D B S hS C) :=
  spanTransformMap p q (structureUnit Δ) ≫ sectionTrans Δ p q hp hq

/-- `LΔ^*(A ⊗^L 𝒪) ≅ 𝒪 ⊗^L LΔ^*A`, naturally in `A`: symmetry of `⊗^L`, Stacks 07A4 and
`LΔ^*𝒪 ≅ 𝒪`. -/
def unitTensorPullIso :
    (tensor W).flip.obj (structureObj W) ⋙ pull Δ ≅ pull Δ ⋙ (tensor C).obj (structureObj C) :=
  isoWhiskerRight ((tensorBraiding W).app (structureObj W)).symm (pull Δ) ≪≫
    (pullTensor Δ).app (structureObj W) ≪≫
    isoWhiskerLeft (pull Δ) ((tensor C).mapIso (pullStructureIso Δ))

/-- The isomorphism `unitTensorPullIso Δ` at `A`: it is the composite `LΔ^*(A ⊗ᴸ 𝒪_W) ⟶ LΔ^*(𝒪_W ⊗ᴸ
A) ⟶ LΔ^*𝒪_W ⊗ᴸ LΔ^*A ⟶ 𝒪_C ⊗ᴸ LΔ^*A` of the symmetry of the tensor product, the compatibility of
`LΔ^*` with it, and `LΔ^*𝒪_W ≅ 𝒪_C`. -/
theorem unitTensorPullIso_hom_app (A : D B S hS W) :
    (unitTensorPullIso Δ).hom.app A =
      (pull Δ).map (((tensorBraiding W).inv.app (structureObj W)).app A) ≫
        (smallEtaleDerivedPullbackTensorIso Δ).hom.app (structureObj W, A) ≫
          ((tensor C).map (pullStructureIso Δ).hom).app ((pull Δ).obj A) :=
  rfl

/-- `LΔ^*` of `A ≅ A ⊗^L 𝒪`, followed by `LΔ^*(A ⊗^L 𝒪) ≅ 𝒪 ⊗^L LΔ^*A` and the unit law of
`LΔ^*A`, is the identity. -/
theorem map_tensorRightUnitor_inv_comp_unitTensorPullIso (A : D B S hS W) :
    (pull Δ).map ((tensorRightUnitor W).inv.app A) ≫ (unitTensorPullIso Δ).hom.app A ≫
      (tensorLeftUnitor C).hom.app ((pull Δ).obj A) = 𝟙 ((pull Δ).obj A) := by
  have h := congrArg (· ≫ (tensorLeftUnitor C).hom.app ((pull Δ).obj A))
    (map_tensorRightUnitor_inv Δ A)
  simp only [Category.assoc] at h
  rw [unitTensorPullIso_hom_app, Category.assoc, Category.assoc]
  refine h.trans ?_
  have h₁ : (tensorLeftUnitor C).hom.app ((pull Δ).obj A) =
      ((tensorBraiding C).hom.app (structureObj C)).app ((pull Δ).obj A) ≫
        (tensorRightUnitor C).hom.app ((pull Δ).obj A) := rfl
  have h₂ : ((tensorBraiding C).inv.app (structureObj C)).app ((pull Δ).obj A) ≫
      ((tensorBraiding C).hom.app (structureObj C)).app ((pull Δ).obj A) = 𝟙 _ :=
    congrArg (fun t ↦ t.app ((pull Δ).obj A))
      (Iso.inv_hom_id_app (tensorBraiding C) (structureObj C))
  rw [h₁, reassoc_of% h₂]
  exact Iso.inv_hom_id_app (tensorRightUnitor C) ((pull Δ).obj A)

/-- **The projection formula at the unit, for a section**: `Rq_*` of `Lp^*F ≅ Lp^*F ⊗^L 𝒪`, followed
by `sectionEval`, is `Rq_*` of the unit of `LΔ^* ⊣ RΔ_*` at `Lp^*F`, followed by `Rq_*RΔ_* ≅ 1` and
`LΔ^*Lp^* ≅ 1`. -/
theorem map_tensorRightUnitor_inv_comp_sectionEval (F : D B S hS C) :
    (push q).map ((tensorRightUnitor W).inv.app ((pull p).obj F)) ≫
        (sectionEval Δ p q hp hq).app F =
      (push q).map ((pullPushAdj Δ).unit.app ((pull p).obj F)) ≫
        (sectionPushIso Δ q hq).hom.app ((pull Δ).obj ((pull p).obj F)) ≫
          (sectionPullIso Δ p hp).hom.app F := by
  have hk := structureUnit_projectionFormulaMap Δ ((pull p).obj F)
  rw [← unitTensorPullIso_hom_app Δ ((pull p).obj F)] at hk
  have h := congrArg (fun t ↦ (push q).map t ≫ (sectionStep₃ Δ p q hp hq).hom.app F) hk
  simp only [Functor.map_comp, Category.assoc] at h
  -- the unit is natural, and the unit laws of `⊗^L` cancel
  have hn := (pullPushAdj Δ).unit.naturality ((tensorRightUnitor W).inv.app ((pull p).obj F))
  have hu := congrArg (fun t ↦ (push q).map ((push Δ).map t))
    (map_tensorRightUnitor_inv_comp_unitTensorPullIso Δ ((pull p).obj F))
  have hn' := congrArg (push q).map hn
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Functor.id_map, Functor.comp_map,
    Functor.id_obj, Functor.comp_obj] at hn' hu
  refine (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hn').trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  refine Eq.trans ?_ ((congrArg (· ≫ (sectionPushIso Δ q hq).hom.app
    ((pull Δ).obj ((pull p).obj F)) ≫ (sectionPullIso Δ p hp).hom.app F) hu).trans
      (Category.id_comp _))
  simp only [Category.assoc]
  rfl

/-- **The base change map `Lπ^*Rπ_* ⟶ Rq_*(Lp^*(-) ⊗^L 𝒪_W)`**: the base change map
`Lπ^*Rπ_*F ⟶ Rq_*Lp^*F` of the square `p ≫ π = q ≫ π` (Stacks 08IR), followed by
`Rq_*(Lp^*F ≅ Lp^*F ⊗^L 𝒪)`. -/
def squareBaseChange : push π ⋙ pull π ⟶ pullUnit p ⋙ push q where
  app F := smallEtaleDerivedModuleBaseChangeMap B S hS π π q p w F ≫
    (push q).map ((tensorRightUnitor W).inv.app ((pull p).obj F))
  naturality F F' φ := by
    have h1 : (pull π).map ((push π).map φ) ≫
          smallEtaleDerivedModuleBaseChangeMap B S hS π π q p w F' =
        smallEtaleDerivedModuleBaseChangeMap B S hS π π q p w F ≫
          (push q).map ((pull p).map φ) :=
      smallEtaleDerivedModuleBaseChangeMap_naturality B S hS π π q p w φ
    have h2 := (tensorRightUnitor W).inv.naturality ((pull p).map φ)
    simp only [Functor.id_obj, Functor.id_map] at h2
    simp only [Functor.comp_map]
    rw [reassoc_of% h1, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h2]

/-- The transformation `squareBaseChange p q π w` at `F` is the base change map
`Lπ^*Rπ_*F ⟶ Rq_*Lp^*F` of the square `p ≫ π = q ≫ π`, followed by `Rq_*` of the isomorphism
`Lp^*F ≅ Lp^*F ⊗ᴸ 𝒪_W`. -/
theorem squareBaseChange_app (F : D B S hS C) :
    (squareBaseChange p q π w).app F =
      smallEtaleDerivedModuleBaseChangeMap B S hS π π q p w F ≫
        (push q).map ((tensorRightUnitor W).inv.app ((pull p).obj F)) :=
  rfl

/-- `squareBaseChange` is the base change map `θ` of the square, followed by the unit law. -/
theorem squareBaseChange_eq :
    squareBaseChange p q π w =
      (pullPushData B S hS).theta (⟨w.symm⟩ : CommSq q p π π) ≫
        whiskerLeft (pull p) (whiskerRight (tensorRightUnitor W).inv (push q)) := by
  ext F
  exact congrArg (· ≫ (push q).map ((tensorRightUnitor W).inv.app ((pull p).obj F)))
    (theta_pullPushData_app_eq_baseChangeMap ⟨w.symm⟩ w F).symm

/-- `map_tensorRightUnitor_inv_comp_sectionEval` as an equality of natural transformations. -/
theorem whiskerLeft_tensorRightUnitor_inv_comp_sectionEval :
    whiskerLeft (pull p) (whiskerRight (tensorRightUnitor W).inv (push q)) ≫
        sectionEval Δ p q hp hq =
      whiskerLeft (pull p) (whiskerRight (pullPushAdj Δ).unit (push q)) ≫
        whiskerLeft (pull p ⋙ pull Δ) (sectionPushIso Δ q hq).hom ≫
          (sectionPullIso Δ p hp).hom := by
  ext F
  exact (map_tensorRightUnitor_inv_comp_sectionEval Δ p q hp hq F).trans
    (whiskerLeft_unit_comp_app _ _ _ _).symm

/-- The base change map of the square `q ≫ π = p ≫ π`, followed by `Rq_*` of the unit of
`LΔ^* ⊣ RΔ_*` and the isomorphisms `Rq_*RΔ_* ≅ 1` and `LΔ^*Lp^* ≅ 1`, is the counit of
`Lπ^* ⊣ Rπ_*`: the base change maps of the squares `1 ≫ 1 = Δ ≫ q` and `q ≫ π = p ≫ π` compose to
that of the rectangle ([GL26, Lemma 7.17 (1)]), which is the counit. -/
theorem theta_comp_whiskerLeft_unit :
    (pullPushData B S hS).theta (⟨w.symm⟩ : CommSq q p π π) ≫
        whiskerLeft (pull p) (whiskerRight (pullPushAdj Δ).unit (push q)) ≫
          whiskerLeft (pull p ⋙ pull Δ) (sectionPushIso Δ q hq).hom ≫
            (sectionPullIso Δ p hp).hom = (pullPushAdj π).counit :=
  (pullPushData B S hS).theta_comp_whiskerLeft_unit hp hq ⟨w.symm⟩

/-- **The base change map followed by the evaluation along the section is the counit.** -/
theorem squareBaseChange_comp_sectionEval :
    squareBaseChange p q π w ≫ sectionEval Δ p q hp hq = (pullPushAdj π).counit :=
  (congrArg (· ≫ sectionEval Δ p q hp hq) (squareBaseChange_eq p q π w)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg ((pullPushData B S hS).theta (⟨w.symm⟩ : CommSq q p π π) ≫ ·)
        (whiskerLeft_tensorRightUnitor_inv_comp_sectionEval Δ p q hp hq)).trans
          (theta_comp_whiskerLeft_unit Δ p q hp hq π w)))

end Section

section Diagonal

variable (π : C ⟶ P)

/-- **The evaluation `Φ_𝒪 ⟶ 𝟭`**: the map of transforms induced by the morphism of kernels
`𝒪_{C ×_P C} ⟶ RΔ_*𝒪_C`, followed by `Φ_{RΔ_*𝒪_C} ⟶ 𝟭` ([GL26, Lemma 2.25]). -/
def structureEval : transformOver π π (structureObj (pullback π π)) ⟶ 𝟭 (D B S hS C) :=
  sectionEval (W := pullback π π) (pullback.diagonal π) (pullback.fst π π) (pullback.snd π π)
    (pullback.diagonal_fst π) (pullback.diagonal_snd π)

/-- The morphism `structureEval` is that of the unit of the diagonal followed by the transform of
the diagonal. -/
theorem structureEval_eq : structureEval π =
    transformOverMap π π (structureUnit (pullback.diagonal π)) ≫ diagTrans π :=
  rfl

/-- **The base change map `Lπ^*Rπ_* ⟶ Φ_𝒪`** of the square `p₁ ≫ π = p₂ ≫ π`. -/
def structureBaseChange : push π ⋙ pull π ⟶ transformOver π π (structureObj (pullback π π)) :=
  squareBaseChange (pullback.fst π π) (pullback.snd π π) π (IsPullback.of_hasPullback π π).w

/-- **Under the base change map, `Φ_𝒪 ⟶ 𝟭` is the counit of `Lπ^* ⊣ Rπ_*`** ([GL26], proof of
Theorem 1.7, `thm:elliptic_fibration_autoequivalence`). -/
theorem structureBaseChange_comp_structureEval :
    structureBaseChange π ≫ structureEval π = (pullPushAdj π).counit :=
  squareBaseChange_comp_sectionEval (W := pullback π π) (pullback.diagonal π) (pullback.fst π π)
    (pullback.snd π π) (pullback.diagonal_fst π) (pullback.diagonal_snd π) π
    (IsPullback.of_hasPullback π π).w

/-- **Flat base change**: `Lπ^*Rπ_*F ⟶ Φ_𝒪(F)` is an isomorphism for `F ∈ D_qc(C)`, when `π` is
flat, quasi-compact and quasi-separated (Stacks 08IR and 0A1K). -/
theorem isIso_structureBaseChange_app (hqc : IsQuasiCompact B S hS π.hom)
    (hqs : IsQuasiSeparated B S hS π.hom) (hfl : IsFlatHom π) {F : D B S hS C} (hF : Dqc C F) :
    IsIso ((structureBaseChange π).app F) := by
  have := isIso_smallEtaleDerivedBaseChangeMap_of_isFlat (IsPullback.of_hasPullback π π) hqc
    hqs
    hfl F hF
  have h₂ : IsIso ((push (pullback.snd π π)).map
      ((tensorRightUnitor (pullback π π)).inv.app ((pull (pullback.fst π π)).obj F))) :=
    inferInstance
  rw [structureBaseChange, squareBaseChange_app]
  exact IsIso.comp_isIso' this h₂

end Diagonal

end DCAG.Examples.Elliptic
