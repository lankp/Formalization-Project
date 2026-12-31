/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Preliminaries.Categories.Monoidal.InternalHomStrengthTensorDual
public import Preliminaries.Categories.Monoidal.ProjectionFormulaDualizable

/-!
# The canonical morphism of GL26 Proposition 5.12, for monoidal categories

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), **Proposition
5.12** (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): the
categorical part of its proof for perfect `B`.  Mathlib and the statements about monoidal categories
of AxiomMath's Stacks Project (Stacks 0A9S, 0BYS).

## Setting

`C`, `D` braided monoidal categories (`D_qc(X)`, `D_qc(Y)`), `F : C ⥤ D` a braided monoidal
functor (`Lf^*`) with a right adjoint `G` (`Rf_*`), which has a right adjoint `a` (`f^×`); an
object `E` of `D` and a right adjoint `H` of `- ⊗ E` (`𝐑𝓗om(E, -)`).

* `projectionMapRight adj E K : G E ⊗ K ⟶ G (E ⊗ F K)`, the projection map with the pulled back
  factor on the right (the shape of Stacks 08IN in the repository,
  `smallEtaleProjectionFormulaMap`): the adjoint of `δ : F (G E ⊗ K) ⟶ F G E ⊗ F K`
  followed by the counit.
* `projectionFormulaMap_eq`: AxiomMath's projection map `K ⊗ G E ⟶ G (F K ⊗ E)` (factor on the
  left) is `projectionMapRight` conjugated by the braidings, because `F` is braided.
* `tensorComparison adj adj' adjE G B : H (a G) ⊗ F B ⟶ H (a (G ⊗ B))`, **the canonical morphism
  of Proposition 5.12**, defined when the projection maps are invertible: the composite

  `H (a G) ⊗ F B ≅ F B ⊗ H (a G) ⟶ H (F B ⊗ a G) ⟶ H (a (B ⊗ G)) ≅ H (a (G ⊗ B))`

  of the braiding, the strength of the internal Hom (the tensor–Hom diagonal of Stacks 0BYS:
  the adjoint of the associator followed by the evaluation), `H` of the comparison
  `F B ⊗ a G ⟶ a (B ⊗ G)` of Stacks 0A9S (48.8.0.1 in two variables: the adjoint of the inverse
  projection map followed by the counit of `G ⊣ a`), and the braiding.
* `tensorComparison_naturality`, `tensorComparisonNatTrans`: it is natural in `B`;
  `tensorComparison_naturality_left`: it is natural in `G` (from the naturality of the strength,
  `internalHomStrength_naturality_right`, and of the comparison, `comparison_naturality_right`).
* `homEquiv_symm_tensorComparison`: its adjoint is the composite of GL26 (below).
* `tensorRightIsoInternalHom`: `M ⊗ K ≅ 𝐑𝓗om(K', M)` for `K'` dualizable with dual `K`
  (Stacks 08JJ).
* `tensorComparisonHomEquiv`: for a dualizable `B` and every `A`, the chain of bijections of GL26
  from `Hom(A, H (a G) ⊗ F B)` to `Hom(A, H (a (G ⊗ B)))`; `tensorComparisonHomEquiv_apply`: it is
  postcomposition with the canonical morphism.
* **`isIso_tensorComparison`: if `B` and `F B` have duals `B'` and `N`, and `F B' ≅ N` compatibly
  with the evaluations, the canonical morphism is an isomorphism.**

## Rendering

The morphism of GL26 is the adjoint, for `Rf_*(E ⊗ -) ⊣ 𝐑𝓗om(E, f^×(-))`, of `Rf_*(E ⊗ 𝐑𝓗om(E, f^×G)
⊗ Lf^*B) ≅ Rf_*(E ⊗ 𝐑𝓗om(E, f^×G)) ⊗ B ⟶ G ⊗ B` (the projection formula and the counit).  The
adjunction `Rf_*(- ⊗ E) ⊣ 𝐑𝓗om(E, f^×(-))` is a composite of two adjunctions, and the morphism is
written as the composite of the two corresponding canonical maps (for `- ⊗ E ⊣ 𝐑𝓗om(E, -)` and for
`Rf_* ⊣ f^×`), with the symmetry of `⊗` written out.  `homEquiv_symm_tensorComparison` proves that
this is GL26's morphism: its adjoint for `Rf_*(- ⊗ E) ⊣ 𝐑𝓗om(E, f^×(-))` is the interchange
`Rf_*((𝐑𝓗om(E, f^×G) ⊗ Lf^*B) ⊗ E) ≅ Rf_*((𝐑𝓗om(E, f^×G) ⊗ E) ⊗ Lf^*B)`, the inverse of the
projection map, and the counit tensored with `B`.  (GL26 writes `E` on the left; the adjunction `- ⊗
E ⊣ 𝐑𝓗om(E, -)` of the repository, AxiomMath's Stacks 08J8, has it on the right.)

## Non-vacuity

The hypotheses are type classes and adjunctions; they are instantiated at `D_qc` of algebraic
spaces in
`RelativelyQuasiPerfect/UpperShriekPullbackPerfect.lean`.

## References

* [GL26, Proposition 5.12]
* [Stacks, Tag 08JJ]
* [Stacks, Tag 0A9S]
* [Stacks, Tag 0BYS]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

namespace DCAG.RelativelyQuasiPerfect

universe v₁ v₂ u₁ u₂

section

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G)

/-- **The projection map with the pulled back factor on the right**, `G E ⊗ K ⟶ G (E ⊗ F K)`:
the adjoint of `δ : F (G E ⊗ K) ⟶ F G E ⊗ F K` followed by the counit in the first factor. -/
def projectionMapRight (E : D) (K : C) : G.obj E ⊗ K ⟶ G.obj (E ⊗ F.obj K) :=
  adj.homEquiv _ _ (δ F (G.obj E) K ≫ adj.counit.app E ▷ F.obj K)

/-- `projectionMapRight` as a transpose. -/
theorem projectionMapRight_eq (E : D) (K : C) :
    projectionMapRight adj E K =
      adj.homEquiv _ _ (δ F (G.obj E) K ≫ adj.counit.app E ▷ F.obj K) :=
  rfl

/-- `F` of the projection map, followed by the counit, is `δ` followed by the counit in the first
factor. -/
@[reassoc]
theorem map_projectionMapRight_comp_counit (E : D) (K : C) :
    F.map (projectionMapRight adj E K) ≫ adj.counit.app (E ⊗ F.obj K) =
      δ F (G.obj E) K ≫ adj.counit.app E ▷ F.obj K :=
  (adj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

/-- The projection map with the factor on the right is natural in the pushed-forward
variable. -/
theorem projectionMapRight_naturality_left {E E' : D} (g : E ⟶ E') (K : C) :
    G.map g ▷ K ≫ projectionMapRight adj E' K =
      projectionMapRight adj E K ≫ G.map (g ▷ F.obj K) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  simp only [projectionMapRight, Equiv.symm_apply_apply, Category.assoc]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg (fun φ ↦ δ F (G.obj E) K ≫ φ ▷ F.obj K) (adj.counit.naturality g)

/-- The projection map with the factor on the left (AxiomMath's
`MonoidalProjectionFormula.projectionFormulaMap`) is the one with the factor on the right
conjugated by the braidings, for a braided monoidal functor. -/
theorem projectionFormulaMap_eq (E : D) (K : C) :
    MonoidalProjectionFormula.projectionFormulaMap adj E K =
      (β_ K (G.obj E)).hom ≫ projectionMapRight adj E K ≫ G.map (β_ (F.obj K) E).inv := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, MonoidalProjectionFormula.map_projectionFormulaMap_comp_counit,
    Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    projectionMapRight, Equiv.symm_apply_apply, Functor.map_braiding_assoc]
  simp only [Category.assoc]
  rw [Functor.Monoidal.μ_δ_assoc, ← BraidedCategory.braiding_naturality_right_assoc]
  exact (congrArg (fun φ ↦ δ F K (G.obj E) ≫ F.obj K ◁ adj.counit.app E ≫ φ)
    (β_ (F.obj K) E).hom_inv_id).trans
      (congrArg (fun φ ↦ δ F K (G.obj E) ≫ φ) (Category.comp_id _)) |>.symm

/-- If the projection maps with the factor on the right are invertible, so are those with the
factor on the left. -/
theorem isIso_projectionFormulaMap [∀ (E : D) (K : C), IsIso (projectionMapRight adj E K)]
    (E : D) (K : C) : IsIso (MonoidalProjectionFormula.projectionFormulaMap adj E K) := by
  rw [projectionFormulaMap_eq]
  infer_instance

omit [BraidedCategory D] in
/-- The strength `K ⊗ H(L) ⟶ H(K ⊗ L)` of an internal-hom adjunction is natural in `L`. -/
@[reassoc]
theorem internalHomStrength_naturality_right {M : D} {H : D ⥤ D} (a : tensorRight M ⊣ H) (K : D)
    {L L' : D} (l : L ⟶ L') :
    K ◁ H.map l ≫ internalHomStrength a K L' = internalHomStrength a K L ≫ H.map (K ◁ l) := by
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_naturality_left_symm, a.homEquiv_naturality_right_symm]
  simp only [internalHomStrength, Equiv.symm_apply_apply]
  change (K ◁ H.map l) ▷ M ≫ (α_ K (H.obj L') M).hom ≫ K ◁ a.counit.app L' =
    ((α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L) ≫ K ◁ l
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun φ ↦ (α_ K (H.obj L) M).hom ≫ K ◁ φ) (a.counit.naturality l)

omit [BraidedCategory D] in
/-- The adjoint of the strength `K ⊗ H(L) ⟶ H(K ⊗ L)` of an internal-hom adjunction is the
associator followed by the evaluation. -/
@[reassoc]
theorem internalHomStrength_whiskerRight_comp_counit {M : D} {H : D ⥤ D} (a : tensorRight M ⊣ H)
    (K L : D) :
    internalHomStrength a K L ▷ M ≫ a.counit.app (K ⊗ L) =
      (α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L :=
  (a.homEquiv_counit (g := internalHomStrength a K L)).symm.trans (Equiv.symm_apply_apply _ _)

/-- The comparison map `F K ⊗ a L ⟶ a (K ⊗ L)` (Stacks 0A9S) is natural in `L`. -/
@[reassoc]
theorem comparison_naturality_right {a : C ⥤ D} (adj' : G ⊣ a)
    [∀ (E : D) (K : C), IsIso (MonoidalProjectionFormula.projectionFormulaMap adj E K)]
    (K : C) {L L' : C} (l : L ⟶ L') :
    F.obj K ◁ a.map l ≫ MonoidalProjectionFormula.comparison adj adj' K L' =
      MonoidalProjectionFormula.comparison adj adj' K L ≫ a.map (K ◁ l) := by
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    MonoidalProjectionFormula.map_comparison_comp_counit,
    MonoidalProjectionFormula.map_comparison_comp_counit]
  have h' : G.map (F.obj K ◁ a.map l) ≫
      inv (MonoidalProjectionFormula.projectionFormulaMap adj (a.obj L') K) =
      inv (MonoidalProjectionFormula.projectionFormulaMap adj (a.obj L) K) ≫
        K ◁ G.map (a.map l) := by
    rw [IsIso.comp_inv_eq, Category.assoc,
      MonoidalProjectionFormula.projectionFormulaMap_naturality_right, IsIso.inv_hom_id_assoc]
  rw [reassoc_of% h', ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun φ ↦ inv (MonoidalProjectionFormula.projectionFormulaMap adj (a.obj L) K) ≫
    K ◁ φ) (adj'.counit.naturality l)

variable {a : C ⥤ D} (adj' : G ⊣ a) {E : D} {H : D ⥤ D} (adjE : tensorRight E ⊣ H)
  [∀ (E : D) (K : C), IsIso (projectionMapRight adj E K)]

/-- **The canonical morphism of GL26 Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), for monoidal
categories: `H (a G) ⊗ F B ⟶ H (a (G ⊗ B))`, i.e. `𝐑𝓗om(E, f^×G) ⊗ Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗ B))`.
The braiding, followed by the strength `F B ⊗ H (a G) ⟶ H (F B ⊗ a G)` of the internal Hom, by
`H` of the comparison `F B ⊗ a G ⟶ a (B ⊗ G)` (the adjoint of the inverse projection map followed
by the counit of `G ⊣ a`), and by `H a` of the braiding. -/
def tensorComparison (G₀ B : C) : H.obj (a.obj G₀) ⊗ F.obj B ⟶ H.obj (a.obj (G₀ ⊗ B)) :=
  haveI := isIso_projectionFormulaMap adj
  (β_ (H.obj (a.obj G₀)) (F.obj B)).hom ≫ internalHomStrength adjE (F.obj B) (a.obj G₀) ≫
    H.map (MonoidalProjectionFormula.comparison adj adj' B G₀ ≫ a.map (β_ B G₀).hom)

/-- The canonical morphism of Proposition 5.12 is natural in `B`. -/
theorem tensorComparison_naturality (G₀ : C) {B B' : C} (b : B ⟶ B') :
    H.obj (a.obj G₀) ◁ F.map b ≫ tensorComparison adj adj' adjE G₀ B' =
      tensorComparison adj adj' adjE G₀ B ≫ H.map (a.map (G₀ ◁ b)) := by
  simp only [tensorComparison, Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    reassoc_of% (internalHomStrength_naturality_left adjE (F.map b) (a.obj G₀)), ← H.map_comp,
    ← H.map_comp, MonoidalProjectionFormula.comparison_naturality_left_assoc, ← a.map_comp,
    BraidedCategory.braiding_naturality_left, a.map_comp, Category.assoc]

/-- The canonical morphism of Proposition 5.12 as a morphism of functors of `B`:
`H (a G) ⊗ F(-) ⟶ H (a (G ⊗ -))`. -/
@[simps]
def tensorComparisonNatTrans (G₀ : C) :
    F ⋙ tensorLeft (H.obj (a.obj G₀)) ⟶ tensorLeft G₀ ⋙ a ⋙ H where
  app B := tensorComparison adj adj' adjE G₀ B
  naturality _ _ b := tensorComparison_naturality adj adj' adjE G₀ b

/-- The canonical morphism of Proposition 5.12 is natural in `G`. -/
@[reassoc]
theorem tensorComparison_naturality_left {G₀ G₀' : C} (g : G₀ ⟶ G₀') (B : C) :
    H.map (a.map g) ▷ F.obj B ≫ tensorComparison adj adj' adjE G₀' B =
      tensorComparison adj adj' adjE G₀ B ≫ H.map (a.map (g ▷ B)) := by
  simp only [tensorComparison, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    reassoc_of% (internalHomStrength_naturality_right adjE (F.obj B) (a.map g)), ← H.map_comp,
    ← H.map_comp, comparison_naturality_right_assoc, ← a.map_comp,
    BraidedCategory.braiding_naturality_right, a.map_comp, Category.assoc]

/-- The inverse of the projection map with the factor on the right is natural in the
pushed-forward variable. -/
theorem map_whiskerRight_comp_inv_projectionMapRight {M M' : D} (g : M ⟶ M') (K : C) :
    G.map (g ▷ F.obj K) ≫ inv (projectionMapRight adj M' K) =
      inv (projectionMapRight adj M K) ≫ G.map g ▷ K := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (projectionMapRight_naturality_left adj g K).symm

/-- The inverse of the projection map with the factor on the left is the one with the factor on
the right conjugated by the braidings. -/
theorem inv_projectionFormulaMap (M : D) (K : C)
    [IsIso (MonoidalProjectionFormula.projectionFormulaMap adj M K)] :
    inv (MonoidalProjectionFormula.projectionFormulaMap adj M K) =
      G.map (β_ (F.obj K) M).hom ≫ inv (projectionMapRight adj M K) ≫ (β_ K (G.obj M)).inv := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [projectionFormulaMap_eq]
  simp only [Category.assoc, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp,
    IsIso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- The adjoint of the comparison map `F B ⊗ a G₀ ⟶ a (B ⊗ G₀)` (Stacks 0A9S) followed by the
braiding `B ⊗ G₀ ≅ G₀ ⊗ B` is the braiding, followed by the inverse of the projection map with
the factor on the right and by the counit tensored with `B`. -/
theorem map_comparison_braiding_comp_counit
    [∀ (E : D) (K : C), IsIso (MonoidalProjectionFormula.projectionFormulaMap adj E K)]
    (G₀ B : C) :
    G.map (MonoidalProjectionFormula.comparison adj adj' B G₀ ≫ a.map (β_ B G₀).hom) ≫
        adj'.counit.app (G₀ ⊗ B) =
      G.map (β_ (F.obj B) (a.obj G₀)).hom ≫ inv (projectionMapRight adj (a.obj G₀) B) ≫
        adj'.counit.app G₀ ▷ B := by
  have hn := adj'.counit.naturality (β_ B G₀).hom
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [G.map_comp, Category.assoc, hn,
    reassoc_of% (MonoidalProjectionFormula.map_comparison_comp_counit adj adj' B G₀),
    inv_projectionFormulaMap]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]

/-- **The canonical morphism is GL26's**: its adjoint, for the composite adjunction
`G (- ⊗ E) ⊣ H (a (-))` (`Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))`), is

`G ((H (a G₀) ⊗ F B) ⊗ E) ≅ G ((H (a G₀) ⊗ E) ⊗ F B) ≅ G (H (a G₀) ⊗ E) ⊗ B ⟶ G₀ ⊗ B`,

the interchange of the last two factors (written with the braidings and the associator),
followed by the inverse of the projection map and by the counit of the composite adjunction
tensored with `B`.  This is the definition in the proof of Proposition 5.12
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`). -/
theorem homEquiv_symm_tensorComparison (G₀ B : C) :
    ((adjE.comp adj').homEquiv _ _).symm (tensorComparison adj adj' adjE G₀ B) =
      G.map ((β_ (H.obj (a.obj G₀)) (F.obj B)).hom ▷ E ≫
          (α_ (F.obj B) (H.obj (a.obj G₀)) E).hom ≫
          (β_ (F.obj B) (H.obj (a.obj G₀) ⊗ E)).hom) ≫
        inv (projectionMapRight adj (H.obj (a.obj G₀) ⊗ E) B) ≫
        (adjE.comp adj').counit.app G₀ ▷ B := by
  have := isIso_projectionFormulaMap adj
  have hm := adjE.counit.naturality
    (MonoidalProjectionFormula.comparison adj adj' B G₀ ≫ a.map (β_ B G₀).hom)
  simp only [Functor.comp_map, Functor.id_map, Functor.flip_obj_map, curriedTensor_map_app] at hm
  rw [Adjunction.homEquiv_counit, Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  simp only [Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, tensorComparison,
    comp_whiskerRight, Category.assoc, ← G.map_comp_assoc]
  rw [hm, internalHomStrength_whiskerRight_comp_counit_assoc]
  simp only [G.map_comp, Category.assoc]
  have hb : F.obj B ◁ adjE.counit.app (a.obj G₀) ≫ (β_ (F.obj B) (a.obj G₀)).hom =
      (β_ (F.obj B) (H.obj (a.obj G₀) ⊗ E)).hom ≫ adjE.counit.app (a.obj G₀) ▷ F.obj B :=
    BraidedCategory.braiding_naturality_right _ _
  have hp := map_whiskerRight_comp_inv_projectionMapRight adj (M := H.obj (a.obj G₀) ⊗ E)
    (M' := a.obj G₀) (adjE.counit.app (a.obj G₀)) B
  rw [← G.map_comp_assoc (MonoidalProjectionFormula.comparison adj adj' B G₀),
    map_comparison_braiding_comp_counit,
    ← G.map_comp_assoc (F.obj B ◁ adjE.counit.app (a.obj G₀)), hb, G.map_comp, Category.assoc,
    reassoc_of% hp]

/-! ### The projection map and a pairing `K ⊗ K' ⟶ 𝟙` -/

/-- The interchange `(A ⊗ K) ⊗ E ≅ (A ⊗ E) ⊗ K` of the last two factors. -/
def interchange (A K E : D) : (A ⊗ K) ⊗ E ≅ (A ⊗ E) ⊗ K :=
  α_ A K E ≪≫ whiskerLeftIso A (β_ K E) ≪≫ (α_ A E K).symm

/-- `interchange` in terms of the associator and the braiding. -/
theorem interchange_hom (A K E : D) :
    (interchange A K E).hom = (α_ A K E).hom ≫ A ◁ (β_ K E).hom ≫ (α_ A E K).inv := rfl

/-- The interchange is natural in the first factor. -/
@[reassoc]
theorem interchange_hom_naturality_left {A A' : D} (g : A ⟶ A') (K E : D) :
    (g ▷ K) ▷ E ≫ (interchange A' K E).hom = (interchange A K E).hom ≫ (g ▷ E) ▷ K := by
  simp only [interchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- Moving `K` and then `K'` past `E` and pairing them by `e : K ⊗ K' ⟶ 𝟙` is pairing them first. -/
theorem interchange_cap (A K K' E : D) (e : K ⊗ K' ⟶ 𝟙_ D) :
    (interchange (A ⊗ K) K' E).hom ≫ (interchange A K E).hom ▷ K' ≫ (α_ (A ⊗ E) K K').hom ≫
        (A ⊗ E) ◁ e ≫ (ρ_ (A ⊗ E)).hom =
      ((α_ A K K').hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ E := by
  have h := BraidedCategory.braiding_naturality_left e E
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  have h' : (α_ A K K').hom ▷ E ≫ (α_ A (K ⊗ K') E).hom ≫ A ◁ ((α_ K K' E).hom ≫ K ◁ (β_ K' E).hom ≫
      (α_ K E K').inv ≫ (β_ K E).hom ▷ K' ≫ (α_ E K K').hom ≫ E ◁ e) ≫ (α_ A E (𝟙_ D)).inv ≫
        (ρ_ (A ⊗ E)).hom = ((α_ A K K').hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ E := by
    have h2 : (α_ K K' E).hom ≫ K ◁ (β_ K' E).hom ≫
      (α_ K E K').inv ≫ (β_ K E).hom ▷ K' ≫ (α_ E K K').hom ≫ E ◁ e =
        e ▷ E ≫ (λ_ E).hom ≫ (ρ_ E).inv := by simpa using h.symm
    rw [h2]
    monoidal
  rw [← h']
  simp only [interchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

/-- For `c : F Y ⟶ X`, the comparison maps `δ` of `F` followed by `c` and by the pairing that
`e : K ⊗ K' ⟶ 𝟙` induces on `F K ⊗ F K'` are `F` of the pairing by `e`, followed by `c`. -/
theorem oplax_cap {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {Y : C} {X : D}
    (c : F.obj Y ⟶ X) (K K' : C) (e : K ⊗ K' ⟶ 𝟙_ C) :
    δ F (Y ⊗ K) K' ≫ (δ F Y K ≫ c ▷ F.obj K) ▷ F.obj K' ≫ (α_ X (F.obj K) (F.obj K')).hom ≫
        X ◁ (μ F K K' ≫ F.map e ≫ η F) ≫ (ρ_ X).hom =
      F.map ((α_ Y K K').hom ≫ Y ◁ e ≫ (ρ_ Y).hom) ≫ c := by
  rw [comp_whiskerRight_assoc, associator_naturality_left_assoc,
    Functor.OplaxMonoidal.associativity_assoc F, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.map_rightUnitor,
    MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← δ_natural_right_assoc]

omit [∀ (E : D) (K : C), IsIso (projectionMapRight adj E K)] in
/-- The projection maps for `K` and then for `K'`, followed by the pairing that `e : K ⊗ K' ⟶ 𝟙`
induces on `F K ⊗ F K'`, are the pairing by `e` on `G X ⊗ K ⊗ K'`. -/
theorem projectionMapRight_cap (X : D) (K K' : C) (e : K ⊗ K' ⟶ 𝟙_ C) :
    projectionMapRight adj X K ▷ K' ≫ projectionMapRight adj (X ⊗ F.obj K) K' ≫
        G.map ((α_ X (F.obj K) (F.obj K')).hom ≫ X ◁ (μ F K K' ≫ F.map e ≫ η F) ≫ (ρ_ X).hom) =
      (α_ (G.obj X) K K').hom ≫ G.obj X ◁ e ≫ (ρ_ (G.obj X)).hom := by
  have hc {Z Z' : D} (g : Z ⟶ Z') : F.map (G.map g) ≫ adj.counit.app Z' = adj.counit.app Z ≫ g :=
    adj.counit.naturality g
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit, F.map_comp, F.map_comp, Category.assoc,
    Category.assoc, hc, map_projectionMapRight_comp_counit_assoc, ← δ_natural_left_assoc,
    ← comp_whiskerRight_assoc, map_projectionMapRight_comp_counit]
  exact oplax_cap F (adj.counit.app X) K K' e

/-- **The projection formula for `G (- ⊗ E)`**: `G ((A ⊗ F K) ⊗ E) ≅ G (A ⊗ E) ⊗ K`, the interchange
followed by the inverse of the projection map. -/
def pushTensorIso (E A : D) (K : C) : G.obj ((A ⊗ F.obj K) ⊗ E) ≅ G.obj (A ⊗ E) ⊗ K :=
  G.mapIso (interchange A (F.obj K) E) ≪≫ (asIso (projectionMapRight adj (A ⊗ E) K)).symm

/-- The inverse of `pushTensorIso`: the projection map followed by the interchange. -/
theorem pushTensorIso_inv (E A : D) (K : C) : (pushTensorIso adj E A K).inv =
    projectionMapRight adj (A ⊗ E) K ≫ G.map (interchange A (F.obj K) E).inv := by
  simp [pushTensorIso]

/-- `pushTensorIso` is natural in `A`. -/
@[reassoc]
theorem pushTensorIso_inv_naturality (E : D) {A A' : D} (g : A ⟶ A') (K : C) :
    G.map (g ▷ E) ▷ K ≫ (pushTensorIso adj E A' K).inv =
      (pushTensorIso adj E A K).inv ≫ G.map ((g ▷ F.obj K) ▷ E) := by
  have h : (g ▷ E) ▷ F.obj K ≫ (interchange A' (F.obj K) E).inv =
      (interchange A (F.obj K) E).inv ≫ (g ▷ F.obj K) ▷ E := by
    rw [Iso.comp_inv_eq, Category.assoc, interchange_hom_naturality_left, Iso.inv_hom_id_assoc]
  rw [pushTensorIso_inv, pushTensorIso_inv,
    reassoc_of% (projectionMapRight_naturality_left adj (g ▷ E) K),
    Category.assoc, ← G.map_comp, ← G.map_comp, h]

/-- `pushTensorIso` for `K` and then for `K'`, followed by the pairing induced by
`e : K ⊗ K' ⟶ 𝟙`, is the pairing by `e` on `G (A ⊗ E) ⊗ K ⊗ K'`. -/
theorem pushTensorIso_inv_cap (E A : D) (K K' : C) (e : K ⊗ K' ⟶ 𝟙_ C) :
    (pushTensorIso adj E A K).inv ▷ K' ≫ (pushTensorIso adj E (A ⊗ F.obj K) K').inv ≫
        G.map (((α_ A (F.obj K) (F.obj K')).hom ≫ A ◁ (μ F K K' ≫ F.map e ≫ η F) ≫
          (ρ_ A).hom) ▷ E) =
      (α_ (G.obj (A ⊗ E)) K K').hom ≫ G.obj (A ⊗ E) ◁ e ≫ (ρ_ _).hom := by
  have h := interchange_cap A (F.obj K) (F.obj K') E (μ F K K' ≫ F.map e ≫ η F)
  rw [← h, ← projectionMapRight_cap adj (A ⊗ E) K K' e, pushTensorIso_inv, pushTensorIso_inv,
    comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% (projectionMapRight_naturality_left adj (interchange A (F.obj K) E).inv K')]
  simp only [← G.map_comp]
  congr 3
  rw [Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]

end

/-! ### The case of a dualizable `B` -/

section Dualizable

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [SymmetricCategory D]
  {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G)
  {a : C ⥤ D} (adj' : G ⊣ a) {E : D} {H : D ⥤ D} (adjE : tensorRight E ⊣ H)
  [∀ (E : D) (K : C), IsIso (projectionMapRight adj E K)]

/-- In a symmetric category the interchange is the one of `homEquiv_symm_tensorComparison`. -/
theorem interchange_hom_eq (A K E : D) : (interchange A K E).hom =
    (β_ A K).hom ▷ E ≫ (α_ K A E).hom ≫ (β_ K (A ⊗ E)).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]
  simp [interchange]

/-- The adjoint of the canonical morphism is the projection formula `pushTensorIso` followed by the
counit tensored with `B` (`homEquiv_symm_tensorComparison`). -/
theorem homEquiv_symm_tensorComparison_eq_pushTensorIso (G₀ B : C) :
    ((adjE.comp adj').homEquiv _ _).symm (tensorComparison adj adj' adjE G₀ B) =
      (pushTensorIso adj E (H.obj (a.obj G₀)) B).hom ≫ (adjE.comp adj').counit.app G₀ ▷ B := by
  rw [homEquiv_symm_tensorComparison, ← interchange_hom_eq]
  simp [pushTensorIso]

/-- **`- ⊗ K ≅ 𝐑𝓗om(K', -)` for `K'` dualizable with dual `K`** (Stacks 08JJ), for any right adjoint
`I = 𝐑𝓗om(K', -)` of `- ⊗ K'`: the isomorphism `M ⊗ K ⟶ 𝐑𝓗om(K', M)` adjoint to `M` tensored with
the evaluation `K ⊗ K' ⟶ 𝟙`. -/
def tensorRightIsoInternalHom {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] (K' K : V)
    [ExactPairing K' K] {I : V ⥤ V} (adjI : tensorRight K' ⊣ I) : tensorRight K ≅ I :=
  (tensorRightAdjunction K' K).rightAdjointUniq adjI

/-- `tensorRightIsoInternalHom` followed by tensor/hom is the duality bijection
`Hom(A, M ⊗ K) ≃ Hom(A ⊗ K', M)`. -/
theorem homEquiv_symm_comp_tensorRightIsoInternalHom {V : Type u₁} [Category.{v₁} V]
    [MonoidalCategory V] (K' K : V) [ExactPairing K' K] {I : V ⥤ V} (adjI : tensorRight K' ⊣ I)
    {A M : V} (g : A ⟶ M ⊗ K) :
    (adjI.homEquiv A M).symm (g ≫ (tensorRightIsoInternalHom K' K adjI).hom.app M) =
      (tensorRightHomEquiv A K' K M).symm g := by
  refine (adjI.homEquiv_naturality_left_symm _ _).trans ?_
  exact (congrArg ((tensorRight K').map g ≫ ·)
    (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (tensorRightAdjunction K' K) adjI M)).trans
      (((tensorRightAdjunction K' K).homEquiv_counit A M g).symm.trans
        (by rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]))

variable (G₀ B B' : C) [ExactPairing B' B] (N : D) [ExactPairing N (F.obj B)]
  (κ : F.obj B' ≅ N) {I : D ⥤ D} (adjN : tensorRight N ⊣ I) {J : C ⥤ C} (adjB : tensorRight B' ⊣ J)

/-- **The chain of bijections in the proof of Proposition 5.12 for a dualizable `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): let `B'` be a dual
of `B`, `N` a dual of `F B`, `κ : F B' ≅ N`, and `I = 𝐑𝓗om(N, -)`, `J = 𝐑𝓗om(B', -)` right
adjoints of `- ⊗ N` and `- ⊗ B'`.  For every `A`, the bijections are, in this order:

1. `Hom(A, H (a G₀) ⊗ F B) ≃ Hom(A, 𝐑𝓗om(N, H (a G₀)))` (Stacks 08JJ);
2. `≃ Hom(A ⊗ N, H (a G₀))` (tensor/hom);
3. `≃ Hom((A ⊗ N) ⊗ E, a G₀)` (tensor/hom);
4. `≃ Hom(G ((A ⊗ N) ⊗ E), G₀)` (the right adjoint of `G`);
5. `≃ Hom(G ((A ⊗ F B') ⊗ E), G₀)` (`κ`, Lemma 2.16);
6. `≃ Hom(G (A ⊗ E) ⊗ B', G₀)` (the projection formula);
7. `≃ Hom(G (A ⊗ E), 𝐑𝓗om(B', G₀))` (tensor/hom);
8. `≃ Hom(G (A ⊗ E), G₀ ⊗ B)` (Stacks 08JJ);
9. `≃ Hom(A ⊗ E, a (G₀ ⊗ B))` (the right adjoint of `G`);
10. `≃ Hom(A, H (a (G₀ ⊗ B)))` (tensor/hom). -/
def tensorComparisonHomEquiv (A : D) :
    (A ⟶ H.obj (a.obj G₀) ⊗ F.obj B) ≃ (A ⟶ H.obj (a.obj (G₀ ⊗ B))) :=
  ((Iso.refl A).homCongr ((tensorRightIsoInternalHom N (F.obj B) adjN).app _)).trans <|
    (adjN.homEquiv A _).symm.trans <|
      (adjE.homEquiv (A ⊗ N) _).symm.trans <|
        (adj'.homEquiv ((A ⊗ N) ⊗ E) G₀).symm.trans <|
          ((G.mapIso (whiskerRightIso (whiskerLeftIso A κ) E)).symm.homCongr (Iso.refl G₀)).trans <|
            ((pushTensorIso adj E A B').homCongr (Iso.refl G₀)).trans <|
              (adjB.homEquiv (G.obj (A ⊗ E)) G₀).trans <|
                ((Iso.refl _).homCongr ((tensorRightIsoInternalHom B' B adjB).app G₀).symm).trans <|
                  (adj'.homEquiv (A ⊗ E) (G₀ ⊗ B)).trans (adjE.homEquiv A _)

/-- The chain of bijections with 1 and 2, and 7 and 8, combined into the duality bijections of
`tensorRightHomEquiv`. -/
theorem tensorComparisonHomEquiv_eq (A : D) (h : A ⟶ H.obj (a.obj G₀) ⊗ F.obj B) :
    tensorComparisonHomEquiv adj adj' adjE G₀ B B' N κ adjN adjB A h =
      (adjE.comp adj').homEquiv A (G₀ ⊗ B) (tensorRightHomEquiv (G.obj (A ⊗ E)) B' B G₀
        ((pushTensorIso adj E A B').inv ≫ G.map ((A ◁ κ.hom) ▷ E) ≫
          ((adjE.comp adj').homEquiv (A ⊗ N) G₀).symm
            ((tensorRightHomEquiv A N (F.obj B) (H.obj (a.obj G₀))).symm h))) := by
  have h₁ := homEquiv_symm_comp_tensorRightIsoInternalHom N (F.obj B) adjN h
  have h₂ (v : G.obj (A ⊗ E) ⊗ B' ⟶ G₀) : adjB.homEquiv _ _ v ≫
      (tensorRightIsoInternalHom B' B adjB).inv.app G₀ = tensorRightHomEquiv _ B' B G₀ v := by
    rw [← Equiv.symm_apply_eq, ← homEquiv_symm_comp_tensorRightIsoInternalHom B' B adjB,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Equiv.symm_apply_apply]
  simp only [tensorComparisonHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom,
    Iso.refl_inv, Category.comp_id, Category.id_comp, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
  exact congrArg (adjE.homEquiv A _) (congrArg (adj'.homEquiv (A ⊗ E) _) ((h₂ _).trans
    (congrArg (fun v ↦ tensorRightHomEquiv _ B' B G₀ ((pushTensorIso adj E A B').inv ≫
      G.map ((A ◁ κ.hom) ▷ E) ≫ (adj'.homEquiv _ G₀).symm ((adjE.homEquiv _ _).symm v))) h₁)))

omit [BraidedCategory C] in
/-- The pairing by `e : K ⊗ K' ⟶ 𝟙` is natural in the first factor. -/
theorem whiskerRight_cap {X Y K K' : C} (c : X ⟶ Y) (e : K ⊗ K' ⟶ 𝟙_ C) :
    (c ▷ K) ▷ K' ≫ (α_ Y K K').hom ≫ Y ◁ e ≫ (ρ_ Y).hom =
      ((α_ X K K').hom ≫ X ◁ e ≫ (ρ_ X).hom) ≫ c := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- At the identity, the chain of bijections gives the canonical morphism, when `κ` is compatible
with the evaluations of the two dualities. -/
theorem tensorComparisonHomEquiv_id
    (hκ : F.obj B ◁ κ.hom ≫ ε_ N (F.obj B) = μ F B B' ≫ F.map (ε_ B' B) ≫ η F) :
    tensorComparisonHomEquiv adj adj' adjE G₀ B B' N κ adjN adjB _ (𝟙 _) =
      tensorComparison adj adj' adjE G₀ B := by
  let R := H.obj (a.obj G₀)
  let c : G.obj (R ⊗ E) ⟶ G₀ := (adjE.comp adj').counit.app G₀
  let ev : (R ⊗ F.obj B) ⊗ N ⟶ R := (tensorRightHomEquiv _ N (F.obj B) R).symm (𝟙 _)
  have hev : (R ⊗ F.obj B) ◁ κ.hom ≫ ev = (α_ R (F.obj B) (F.obj B')).hom ≫
      R ◁ (μ F B B' ≫ F.map (ε_ B' B) ≫ η F) ≫ (ρ_ R).hom := by
    have h : ev = (α_ R (F.obj B) N).hom ≫ R ◁ ε_ N (F.obj B) ≫ (ρ_ R).hom := by
      change (𝟙 _) ▷ _ ≫ _ = _
      rw [id_whiskerRight, Category.id_comp]
    rw [h, ← hκ, associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  -- the counit of the adjunction, tensored with `B`, against the counit inserted by the chain
  have key : (pushTensorIso adj E (R ⊗ F.obj B) B').inv ≫
      G.map (((R ⊗ F.obj B) ◁ κ.hom ≫ ev) ▷ E) ≫ c =
      ((pushTensorIso adj E R B).hom ≫ c ▷ B) ▷ B' ≫ (α_ G₀ B B').hom ≫ G₀ ◁ ε_ B' B ≫
        (ρ_ G₀).hom := by
    rw [hev, ← cancel_epi ((pushTensorIso adj E R B).inv ▷ B'),
      comp_whiskerRight (pushTensorIso adj E R B).hom (c ▷ B) B', Category.assoc,
      inv_hom_whiskerRight_assoc, whiskerRight_cap, ← pushTensorIso_inv_cap adj E R B B' (ε_ B' B)]
    simp only [Category.assoc]
  have hθ : tensorRightHomEquiv _ B' B G₀ ((pushTensorIso adj E (R ⊗ F.obj B) B').inv ≫
      G.map (((R ⊗ F.obj B) ◁ κ.hom ≫ ev) ▷ E) ≫ c) = (pushTensorIso adj E R B).hom ≫ c ▷ B :=
    ((tensorRightHomEquiv _ B' B G₀).eq_symm_apply).1 key
  have h₁ : ((adjE.comp adj').homEquiv _ G₀).symm ev = G.map (ev ▷ E) ≫ c :=
    Adjunction.homEquiv_counit ..
  rw [tensorComparisonHomEquiv_eq]
  rw [h₁, ← G.map_comp_assoc, ← comp_whiskerRight]
  exact (congrArg _ hθ).trans (((adjE.comp adj').homEquiv _ _).eq_symm_apply.1
    (homEquiv_symm_tensorComparison_eq_pushTensorIso adj adj' adjE G₀ B).symm)

/-- The chain of bijections is natural in `A`. -/
theorem tensorComparisonHomEquiv_naturality {A A' : D}
    (g : A ⟶ A') (h : A' ⟶ H.obj (a.obj G₀) ⊗ F.obj B) :
    tensorComparisonHomEquiv adj adj' adjE G₀ B B' N κ adjN adjB A (g ≫ h) =
      g ≫ tensorComparisonHomEquiv adj adj' adjE G₀ B B' N κ adjN adjB A' h := by
  have hr {X X' : C} (u : X ⟶ X') (v : X' ⊗ B' ⟶ G₀) :
      tensorRightHomEquiv X B' B G₀ (u ▷ B' ≫ v) = u ≫ tensorRightHomEquiv X' B' B G₀ v := by
    apply (tensorRightHomEquiv X B' B G₀).symm.injective
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hw : (A ◁ κ.hom) ▷ E ≫ (g ▷ N) ▷ E = (g ▷ F.obj B') ▷ E ≫ (A' ◁ κ.hom) ▷ E := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, whisker_exchange]
  rw [tensorComparisonHomEquiv_eq, tensorComparisonHomEquiv_eq,
    tensorRightHomEquiv_symm_naturality, Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_left]
  refine congrArg _ (Eq.trans (congrArg _ ?_) (hr (G.map (g ▷ E)) _))
  refine Eq.trans (congrArg _ ?_) (pushTensorIso_inv_naturality_assoc adj E g B' _).symm
  have hw' := congrArg (fun k ↦ G.map k) hw
  simp only [G.map_comp] at hw'
  exact (reassoc_of% hw') _

/-- **The chain of bijections is postcomposition with the canonical morphism.** -/
theorem tensorComparisonHomEquiv_apply
    (hκ : F.obj B ◁ κ.hom ≫ ε_ N (F.obj B) = μ F B B' ≫ F.map (ε_ B' B) ≫ η F) (A : D)
    (g : A ⟶ H.obj (a.obj G₀) ⊗ F.obj B) :
    tensorComparisonHomEquiv adj adj' adjE G₀ B B' N κ adjN adjB A g =
      g ≫ tensorComparison adj adj' adjE G₀ B := by
  have h := tensorComparisonHomEquiv_naturality adj adj' adjE G₀ B B' N κ adjN adjB g (𝟙 _)
  rwa [Category.comp_id, tensorComparisonHomEquiv_id adj adj' adjE G₀ B B' N κ adjN adjB hκ] at h

omit [ExactPairing B' B] [ExactPairing N (F.obj B)] in
include adjN adjB in
/-- **Proposition 5.12 for a dualizable `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`, the case of a
perfect `B`), for monoidal categories: let `B'` be a dual of `B`, `N` a dual of `F B` and
`κ : F B' ≅ N` an isomorphism compatible with the evaluations.  Then the canonical morphism
`H (a G) ⊗ F B ⟶ H (a (G ⊗ B))` is an isomorphism: postcomposition with it is the bijection
`tensorComparisonHomEquiv` for every `A`.  The internal Homs `I = 𝐑𝓗om(N, -)` and `J = 𝐑𝓗om(B', -)`
of the chain are right adjoints of `- ⊗ N` and `- ⊗ B'`. -/
theorem isIso_tensorComparison [ExactPairing B B'] [ExactPairing (F.obj B) N]
    (hκ : κ.hom ▷ F.obj B ≫ ε_ (F.obj B) N = μ F B' B ≫ F.map (ε_ B B') ≫ η F) :
    IsIso (tensorComparison adj adj' adjE G₀ B) := by
  let _ := BraidedCategory.exactPairing_swap B B'
  let _ := BraidedCategory.exactPairing_swap (F.obj B) N
  have hκ' : F.obj B ◁ κ.hom ≫ ε_ N (F.obj B) = μ F B B' ≫ F.map (ε_ B' B) ≫ η F := by
    change F.obj B ◁ κ.hom ≫ (β_ (F.obj B) N).hom ≫ ε_ (F.obj B) N =
      μ F B B' ≫ F.map ((β_ B B').hom ≫ ε_ B B') ≫ η F
    rw [BraidedCategory.braiding_naturality_right_assoc, hκ, F.map_comp, Functor.map_braiding]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [isIso_iff_yoneda_map_bijective]
  intro A
  have h := (tensorComparisonHomEquiv adj adj' adjE G₀ B B' N κ adjN adjB A).bijective
  rwa [show ⇑(tensorComparisonHomEquiv adj adj' adjE G₀ B B' N κ adjN adjB A) = fun g ↦ g ≫ _ from
    funext (tensorComparisonHomEquiv_apply adj adj' adjE G₀ B B' N κ adjN adjB hκ' A)] at h

end Dualizable

end DCAG.RelativelyQuasiPerfect
