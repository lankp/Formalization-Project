/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Invertible
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerivedPerfect
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.RepresentedGlobalSections
public import TopicsForDerivedCategoriesInGeometry.Perfectness.ResidueFieldVanishing

/-!
# The tensor product of a point and an invertible complex

On the spectrum of a field every invertible complex is a shift of the structure sheaf.  So for a
proper morphism $i : \operatorname{Spec}(\kappa) \to X$ from the spectrum of a field and an
invertible complex `ω` on `X`, the projection formula gives
$\mathbf{R}i_*\mathcal{O} \otimes^{\mathbf{L}} \omega \cong \mathbf{R}i_*\mathcal{O}[m]$ for some
`m`, and `m ≥ -a` if `ω` has no cohomology in the degrees above `a`.

## Main results

* `DCAG.AlgebraicSpace.exists_iso_shift_structureObj_of_isInvertible`: invertible complexes on the
  spectrum of a field.
* `DCAG.AlgebraicSpace.exists_tensorObj_push_structureObj_iso_shift`: the tensor product.

## References

* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.IntegralTransform DCAG.Perfectness

universe u

/-- Let `F` be a fully faithful functor and `U` an object whose nonzero endomorphisms have a
retraction.  A split monomorphism from a nonzero object to `F(U)` is an isomorphism, since its
idempotent is the identity. -/
private theorem isIso_of_comp_eq_id {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms] {U : C}
    (hU : ∀ e : U ⟶ U, e ≠ 0 → ∃ r : U ⟶ U, e ≫ r = 𝟙 U) {A : D} (hA : ¬ IsZero A)
    (v : A ⟶ F.obj U) (r : F.obj U ⟶ A) (h : v ≫ r = 𝟙 A) : IsIso v := by
  obtain ⟨e, he⟩ := F.map_surjective (r ≫ v)
  have hid : e ≫ e = e := F.map_injective (by
    rw [F.map_comp, he, Category.assoc, reassoc_of% h])
  have hne : e ≠ 0 := fun h0 ↦ hA ((IsZero.iff_id_eq_zero A).2 (by
    rw [h0, F.map_zero] at he
    rw [← Category.comp_id (𝟙 A), ← h, Category.assoc, reassoc_of% he.symm, zero_comp,
      comp_zero]))
  obtain ⟨s, hs⟩ := hU e hne
  have h1 : e = 𝟙 U := by rw [← Category.comp_id e, ← hs, reassoc_of% hid]
  exact ⟨r, h, by rw [← he, h1, F.map_id]⟩

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] Mates.monoidalD
attribute [local instance] DCAG.Perfectness.instMonoidalCategoryDYonedaSpace
  DCAG.Perfectness.monoidalPreadditiveDYonedaSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An invertible complex on the spectrum of a field is a shift of the structure sheaf**: it has a
nonzero morphism from a shift of `𝒪`, which splits, and its nonzero idempotents are the identity,
since tensoring with it is an equivalence. -/
theorem exists_iso_shift_structureObj_of_isInvertible (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : IsField Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    {L : D B S hS (yonedaSpace B S hS T)} (hL : IsInvertible L) :
    ∃ m : ℤ, Nonempty (L ≅ (structureObj (yonedaSpace B S hS T))⟦m⟧) := by
  let X := yonedaSpace B S hS T
  have hq : Dqc X L :=
    qcohDerived_of_isPerfect_derivedCategoryB X L (isPerfect_of_isInvertible X L hL)
  obtain ⟨H⟩ := hL
  have hO : ¬ IsZero (structureObj X) := Examples.Elliptic.not_isZero_structureObj
    (Examples.globalFunctionsIsField_of_isField T hT)
  have hL0 : ¬ IsZero L := fun h ↦ hO (((tensorRight H.inv).map_isZero h).of_iso H.isoLeft.symm)
  obtain ⟨q, g, hg⟩ : ∃ (q : ℤ) (g : structureObj X ⟶ L⟦q⟧), g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hL0 (isZero_of_forall_homFromUnit_eq_zero (representedAffineFinalChart B S hS T)
      (isTerminalChartOfIso T (Iso.refl _)) (isAffineChart_representedAffineFinalChart B S hS T)
        L hq hc)
  have hq' : Dqc X (L⟦q⟧) := qcohDerived_shift L q hq
  obtain ⟨r, hr⟩ := exists_comp_eq_id_of_isField T hT hq' g hg
  let F := H.tensorLeftEquivalence.functor ⋙ shiftFunctor (D B S hS X) q
  let i : L⟦q⟧ ≅ F.obj (𝟙_ _) := (shiftFunctor _ q).mapIso (ρ_ L).symm
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full F
  have hv := isIso_of_comp_eq_id F (U := 𝟙_ _)
    (fun e he ↦ exists_comp_eq_id_of_isField T hT (structureQcObj X).property e he) hO
    (g ≫ i.hom) (i.inv ≫ r) (by rw [Category.assoc, i.hom_inv_id_assoc, hr])
  have : IsIso g := (isIso_comp_right_iff g i.hom).1 hv
  exact ⟨-q, ⟨((shiftFunctorCompIsoId (D B S hS X) q (-q) (add_neg_cancel q)).app L).symm ≪≫
    (shiftFunctor _ (-q)).mapIso (asIso g).symm⟩⟩

/-- If the structure sheaf is not zero and `𝒪[m]` has no cohomology in the degrees above `a`, then
`m ≥ -a`. -/
theorem neg_le_of_isLE_shift_structureObj {X : AlgebraicSpaces B S hS}
    (hX : ¬ IsZero (structureObj X)) {m a : ℤ} (h : ((structureObj X)⟦m⟧).IsLE a) : -a ≤ m := by
  by_contra hm
  rw [not_le] at hm
  have := (DerivedCategory.TStructure.t.isLE_shift_iff (structureObj X) (m + a) m a rfl).1 h
  have : (structureObj X).IsGE 0 := (DerivedCategory.isGE_iff _ 0).2 fun i hi ↦
    DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ (by lia)
  exact hX (DerivedCategory.TStructure.t.isZero (structureObj X) (m + a) 0 (by lia))

/-- **The tensor product of a point and an invertible complex**: for a proper morphism `i` from the
spectrum of a field to `X` and an invertible complex `ω` in `D_qc(X)` without cohomology in the
degrees above `a`,
$\mathbf{R}i_*\mathcal{O} \otimes^{\mathbf{L}} \omega \cong \mathbf{R}i_*\mathcal{O}[m]$ for some
`m ≥ -a`, by the projection formula. -/
theorem exists_tensorObj_push_structureObj_iso_shift (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : IsField Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) {X : AlgebraicSpaces B S hS}
    (i : yonedaSpace B S hS T ⟶ X) (hi : IsProperHom i) {ω : D B S hS X} (hω : IsInvertible ω)
    {a : ℤ} (ha : ω.IsLE a) :
    ∃ m : ℤ, -a ≤ m ∧ Nonempty (tensorObj ((push i).obj (structureObj _)) ω ≅
      ((push i).obj (structureObj _))⟦m⟧) := by
  obtain ⟨m, ⟨e⟩⟩ := exists_iso_shift_structureObj_of_isInvertible T hT (isInvertible_pull i hω)
  have := DirectImageLocalization.isIso_projectionFormulaMap i hi (structureQcObj _).property
    (qcohDerived_of_isPerfect_derivedCategoryB X ω (isPerfect_of_isInvertible X ω hω))
  have hO : ¬ IsZero (structureObj (yonedaSpace B S hS T)) :=
    Examples.Elliptic.not_isZero_structureObj (Examples.globalFunctionsIsField_of_isField T hT)
  have := isLE_smallEtaleDerivedModulePullback_obj i ω a ha
  have hm := neg_le_of_isLE_shift_structureObj hO
    (DerivedCategory.TStructure.t.isLE_of_iso e a :
      ((structureObj (yonedaSpace B S hS T))⟦m⟧).IsLE a)
  let _ : (push i).CommShift ℤ := instCommShiftPush i
  exact ⟨m, hm, ⟨asIso (smallEtaleProjectionFormulaMap B S hS i (structureObj _) ω) ≪≫
    (push i).mapIso (λ_ ((pull i).obj ω) ≪≫ e) ≪≫ ((push i).commShiftIso m).app _⟩⟩

end DCAG.AlgebraicSpace
