/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.TensorHomNatural
public import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Opposites
public import FourierMukai.IntegralTransform.Kernels.Basic
public import FourierMukai.Mates.BraidedPull
public import FourierMukai.Reflexivity.Basic
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The canonical morphism `E ⟶ R𝓗om(R𝓗om(E, A), A)`: naturality, and perfect complexes

Let `X` be an algebraic space and `A ∈ D(X)`.  The canonical morphism
`δ_E : E ⟶ R𝓗om(R𝓗om(E, A), A)` is natural in `E` and satisfies the triangle identities: the
functor `R𝓗om(-, A)` is adjoint to itself, with unit `δ`.  For `A = 𝒪_X` and `E` perfect it is an
isomorphism.

## Main results

* `comp_reflexMap`, `reflexMap_comp_map_reflexMap`: naturality and the triangle identity.
* `Reflexivity.bidualMap`, `Reflexivity.perfDualAdjunction`: `δ_E : E ⟶ E^∨∨` for `A = 𝒪_X`, and the
  adjunction of the dual of perfect complexes with itself.
* `Reflexivity.isIso_reflexMap_of_perf`: `δ_E : E ⟶ E^∨∨` is an isomorphism for `E` perfect.

## References

* [Stacks Project, Tags 08JJ, 0A89, 0FPT](https://stacks.math.columbia.edu)

## Tags

biduality, reflexive, perfect complex, derived sheaf Hom
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

namespace FourierMukai.Reflexivity

open FourierMukai.AlgebraicSpace

/-- **The symmetry of `⊗^L` is involutive** (Stacks 0FPT): `braid(E, F) ≫ braid(F, E) = 𝟙`, from
the symmetric monoidal structure `Mates.symmetricD` (`Mates.braiding_symmetricD`). -/
@[reassoc]
theorem braid_hom_braid_hom (E F : D B S hS X) :
    (braid E F).hom ≫ (braid F E).hom = 𝟙 (tensorObj E F) := by
  let := Mates.monoidalD X
  let := Mates.symmetricD X
  have h := SymmetricCategory.symmetry (C := D B S hS X) E F
  rw [Mates.braiding_symmetricD, Mates.braiding_symmetricD] at h
  exact h

/-- Naturality of the symmetry in its first variable. -/
@[reassoc]
theorem map_app_comp_braid_hom {E E' : D B S hS X} (g : E ⟶ E') (Q : D B S hS X) :
    ((tensor X).map g).app Q ≫ (braid E' Q).hom = (braid E Q).hom ≫ ((tensor X).obj Q).map g :=
  congrArg (fun t ↦ t.app Q) ((tensorBraiding X).hom.naturality g)

/-- The transpose of `f : P ⟶ R𝓗om(E, C)` is `f ⊗ E` followed by the evaluation. -/
theorem homEquiv_symm_eq {E P C : D B S hS X} (f : P ⟶ sheafHomObj E C) :
    ((tensorSheafHomAdj E).homEquiv P C).symm f = ((tensor X).map f).app E ≫ evalMap E C :=
  Adjunction.homEquiv_counit _ _ _ _

/-- **The triangle identity of biduality** (Stacks 0A89; cf. AxiomMath's
`RingedSite.derivedBiduality_comp_map_derivedBiduality`): the canonical morphism of `R𝓗om(E, A)`
followed by `R𝓗om(-, A)` of the canonical morphism of `E` is the identity. -/
theorem reflexMap_comp_map_reflexMap (E A : D B S hS X) :
    reflexMap (sheafHomObj E A) A ≫ ((AlgebraicSpace.sheafHom X).map (reflexMap E A).op).app A =
      𝟙 (sheafHomObj E A) := by
  apply ((tensorSheafHomAdj E).homEquiv (sheafHomObj E A) A).symm.injective
  rw [homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap, map_comp_braid_hom_assoc]
  have h1 : ((tensor X).map (reflexMap E A)).app (sheafHomObj E A) ≫
      evalMap (sheafHomObj E A) A = (braid E (sheafHomObj E A)).hom ≫ evalMap E A := by
    rw [← homEquiv_symm_reflexMap, homEquiv_symm_eq]
  rw [h1, braid_hom_braid_hom_assoc, homEquiv_symm_eq, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]

/-- **The canonical morphism is natural** in `E` (Stacks 0A89): for `g : E ⟶ E'`,
`g ≫ δ_{E'} = δ_E ≫ R𝓗om(R𝓗om(g, A), A)`. -/
theorem comp_reflexMap {E E' : D B S hS X} (g : E ⟶ E') (A : D B S hS X) :
    g ≫ reflexMap E' A = reflexMap E A ≫
      ((AlgebraicSpace.sheafHom X).map (((AlgebraicSpace.sheafHom X).map g.op).app A).op).app
        A := by
  apply ((tensorSheafHomAdj (sheafHomObj E' A)).homEquiv E A).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, homEquiv_symm_reflexMap,
    homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap, map_comp_braid_hom_assoc]
  have hD : ((tensor X).obj (sheafHomObj E' A)).map g ≫ evalMap E' A =
      ((tensor X).map (((AlgebraicSpace.sheafHom X).map g.op).app A)).app E ≫ evalMap E A := by
    have h := homEquiv_symm_comp_sheafHom_map g (𝟙 (sheafHomObj E' A))
    rw [Category.id_comp, homEquiv_symm_eq, homEquiv_symm_eq, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h.symm
  rw [Functor.flip_obj_map, map_app_comp_braid_hom_assoc, hD]

end FourierMukai.Reflexivity

namespace FourierMukai.Reflexivity

open FourierMukai.AlgebraicSpace


/-- The dual `R𝓗om(-, 𝒪_X)` on the perfect complexes of `X`. -/
def perfDual (X : AlgebraicSpaces B S hS) :
    ObjectProperty.FullSubcategory (Perf X) ⥤ (ObjectProperty.FullSubcategory (Perf X))ᵒᵖ where
  obj E := op ⟨dual E.obj, perf_dual E.property⟩
  map g := (ObjectProperty.homMk (dualMap g.hom)).op
  map_id E := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact dualMap_id E.obj
  map_comp g h := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact dualMap_comp g.hom h.hom

/-- The object of `D(𝒪_X)` underlying the dual of a perfect complex `E` is `E^∨ = R𝓗om(E, 𝒪_X)`. -/
@[simp] theorem perfDual_obj_unop_obj (E : ObjectProperty.FullSubcategory (Perf X)) :
    ((perfDual X).obj E).unop.obj = dual E.obj := rfl

/-- The morphism of `D(𝒪_X)` underlying the dual of a morphism `g` of perfect complexes is `g^∨`. -/
@[simp] theorem perfDual_map_unop_hom {E E' : ObjectProperty.FullSubcategory (Perf X)}
    (g : E ⟶ E') : ((perfDual X).map g).unop.hom = dualMap g.hom := rfl

/-- The canonical morphism `E ⟶ E^∨∨` (`reflexMap` for `𝒪_X`). -/
def bidualMap (E : D B S hS X) : E ⟶ dual (dual E) := reflexMap E (IntegralTransform.structureObj X)

/-- The canonical morphism `E ⟶ E^∨∨` is natural in `E`: for `g : E ⟶ E'`, the composite
`E ⟶ E' ⟶ E'^∨∨` is the composite `E ⟶ E^∨∨ ⟶ E'^∨∨`, whose second morphism is `g^∨∨`. -/
theorem comp_bidualMap {E E' : D B S hS X} (g : E ⟶ E') :
    g ≫ bidualMap E' = bidualMap E ≫ dualMap (dualMap g) :=
  comp_reflexMap g (IntegralTransform.structureObj X)

/-- The canonical morphism of the dual, followed by the dual of the canonical morphism, is the
identity. -/
theorem bidualMap_dual_comp_dualMap (E : D B S hS X) :
    bidualMap (dual E) ≫ dualMap (bidualMap E) = 𝟙 (dual E) :=
  reflexMap_comp_map_reflexMap E (IntegralTransform.structureObj X)

/-- **The dual of perfect complexes is adjoint to itself**, with unit and counit the canonical
morphism `E ⟶ E^∨∨`. -/
def perfDualAdjunction (X : AlgebraicSpaces B S hS) : perfDual X ⊣ (perfDual X).leftOp :=
  (perfDual X).adjunctionLeftOp (fun E ↦ ObjectProperty.homMk (bidualMap E.obj))
    (fun g ↦ ObjectProperty.hom_ext _ (comp_bidualMap g.hom))
    fun E ↦ by
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom, perfDual_map_unop_hom,
        ObjectProperty.FullSubcategory.id_hom]
      simp only [perfDual_obj_unop_obj]
      exact bidualMap_dual_comp_dualMap E.obj

/-- The unit of the self-adjunction of the dual on perfect complexes is, at `E`, the canonical
morphism `E ⟶ E^∨∨`. -/
@[simp] theorem perfDualAdjunction_unit_app_hom (E : ObjectProperty.FullSubcategory (Perf X)) :
    ((perfDualAdjunction X).unit.app E).hom = bidualMap E.obj := rfl

/-- **Perfect complexes are reflexive** (Stacks 08JJ): for `E` perfect, the canonical morphism
`E ⟶ R𝓗om(R𝓗om(E, 𝒪_X), 𝒪_X)` is an isomorphism.  This is AxiomMath's
`AlgebraicGeometry.RingedSite.isIso_derivedBidual_of_isPerfect`, through the natural isomorphism
`AlgebraicGeometry.Space.smallEtaleDerivedBidualIso : E^∨∨ ≅ E`: the canonical morphism is the unit
of the adjunction of the dual with itself, and the unit of an adjunction is invertible as soon as
the composite functor is isomorphic to the identity. -/
theorem isIso_reflexMap_of_perf {E : D B S hS X} (hE : Perf X E) :
    IsIso (reflexMap E (IntegralTransform.structureObj X)) := by
  let e : perfDual X ⋙ (perfDual X).leftOp ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun K ↦ (Perf X).isoMk (smallEtaleDerivedBidualIso B S hS X K.obj K.property))
      fun {K K'} g ↦ ObjectProperty.hom_ext _ (bidualIso_naturality K.property K'.property g.hom)
  have := (perfDualAdjunction X).isIso_unit_of_iso e
  have h : IsIso ((Perf X).ι.map ((perfDualAdjunction X).unit.app ⟨E, hE⟩)) := inferInstance
  rwa [ObjectProperty.ι_map, perfDualAdjunction_unit_app_hom, bidualMap] at h

end FourierMukai.Reflexivity
