/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GroupScheme.PoincareSheaf
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.AssemblyCubeRelation
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.FibreSubgroup
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.Coefficients
public import SchemeTheory.Varieties.Curve.SectionsOfInverseTwist
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.DirectImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.FibreCohomology

/-!
# The Poincaré sheaf has no cohomology on the fibres over the points other than the origin

An invertible sheaf `P` on an abelian variety `A` with `m^*P ≅ p₁^*P ⊗ p₂^*P` has no cohomology if
it is not trivial [Mum70, p. 76, (vii)]. A nonzero section of `P` and its
inverse image under `-1` would trivialize `P ⊗ (-1)^*P ≅ 𝒪` and hence `P`. The identity of
`H¹(A, P)` factors through `H¹(A × A, p₁^*P ⊗ p₂^*P)`, which vanishes with `H⁰(A, P)`.

For the Poincaré sheaf this gives `R(p₁)_*𝒫 ≅ e_*𝒪[-1]`, with `e` the neutral element. It is used
in `DCAG.Examples.isEquivalenceOn_transformOver_poincareKernel` ([Lan26k, Example 5.3]).

## Main results

* `DCAG.Examples.isZero_cohomologyOverField_of_additive`: the vanishing in degrees at most one.
* `DCAG.Examples.isZero_cohomologyOverField_pullback_point_poincareSheaf`: the vanishing on the
  fibres of the Poincaré sheaf.
* `DCAG.Examples.nonempty_directImagePoincare_iso`: `R(p₁)_*𝒫 ≅ e_*𝒪[-1]`.

## References

* [Mum70] D. Mumford, *Abelian varieties*, Sections 8 and 13

## Tags

abelian variety, Poincaré bundle, theorem of the cube
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DCAG.Groupoids RingedSpaceModuleAdjunction
open DCAG.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open DCAG.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Examples

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- The multiplication of a group scheme over a field is flat: it is the first projection after the
automorphism `(a, b) ↦ (a + b, b)`. -/
theorem flat_mul_left : Flat (μ[A]).left := by
  have : IsIso (lift (fst A A * snd A A) (snd A A)) := by
    refine ⟨lift (fst A A / snd A A) (snd A A), hom_ext _ _ ?_ ?_, hom_ext _ _ ?_ ?_⟩ <;>
      simp [MonObj.comp_mul, GrpObj.comp_div]
  have h : lift (fst A A * snd A A) (snd A A) ≫ fst A A = μ[A] := by
    rw [lift_fst, Hom.mul_def, lift_fst_snd, Category.id_comp]
  have : IsIso (lift (fst A A * snd A A) (snd A A)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (lift (fst A A * snd A A) (snd A A))))
  rw [← h, Over.comp_left]
  have : Flat A.hom := DCAG.KunnethLowDegree.flat_of_spec_field A.hom
  have : Flat (fst A A).left := inferInstanceAs (Flat (pullback.fst A.hom A.hom))
  infer_instance

/-! ### Invertible sheaves with additive class -/

section Additive

variable (P : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
  (hP : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf P)
  (hadd : ∀ {B : Over (Spec (.of k))} (f g : B ⟶ A), pullbackPicardClass (f * g).left P hP =
    pullbackPicardClass f.left P hP + pullbackPicardClass g.left P hP)

include hP hadd in
/-- If the class of `P` is additive, then `m^*P ≅ p₁^*P ⊗ p₂^*P`. -/
theorem nonempty_pullbackOver_mul_iso :
    Nonempty (pullbackOver μ[A] P ≅
      schemeTensor (A ⊗ A).left (pullbackOver (fst A A) P) (pullbackOver (snd A A) P)) := by
  have hm := isInvertible_pullbackOver μ[A] P hP
  have h₁ := isInvertible_pullbackOver (fst A A) P hP
  have h₂ := isInvertible_pullbackOver (snd A A) P hP
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ hm
    (DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ h₁ h₂)).1 ?_
  rw [← DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ h₁ h₂,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hP,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hP,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hP, ← hadd,
    Hom.mul_def, lift_fst_snd, Category.id_comp]

include hP hadd in
/-- If the class of `P` is additive, then `P ⊗ (-1)^*P` is trivial. -/
theorem isTrivial_tensor_pullbackOver_inv :
    DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
      (schemeTensor A.left P (pullbackOver ι[A] P)) := by
  have hi := isInvertible_pullbackOver ι[A] P hP
  refine (DCAG.SheafOfModules.picardClass_eq_zero_iff _ _ _
    (DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ hP hi)).1 ?_
  have h : pullbackPicardClass (𝟙 A : A ⟶ A).left P hP =
      picardClass A.left.presheaf A.left.ringCatIsSheaf P hP :=
    DCAG.SheafOfModules.pullbackPicardClass_id P hP
  rw [← DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ hP hi, ← h,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hP, ← hadd]
  have hι : ι[A] = (𝟙 A)⁻¹ := by rw [Hom.inv_def, Category.id_comp]
  have h1 : (𝟙 A * ι[A] : A ⟶ A) = 1 := by rw [hι, mul_inv_cancel]
  rw [h1, pullbackPicardClass_one]

variable [AlgebraicGeometry.IsAbelianVariety k A]

include hP hadd in
/-- **[Mum70, p. 76, (vii)]**, for `H⁰`: a nontrivial `P` with additive class
has no nonzero global section. -/
theorem isZero_globalSections_of_additive
    (hnt : ¬ DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf P) :
    IsZero ((moduleGlobalSections A.left).obj P) := by
  have : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2
      ((Scheme.Modules.pullback ι[A].left).obj P) :=
    isInvertible_pullbackOver ι[A] P hP
  have hι : ι[A].left ≫ ι[A].left = 𝟙 _ := by
    rw [← Over.comp_left]
    simp
  have : Surjective ι[A].left :=
    have : IsIso ι[A].left := ⟨_, hι, hι⟩
    inferInstance
  have : Subsingleton ((moduleGlobalSections A.left).obj P) :=
    subsingleton_sections_of_isTrivial_tensor_pullback (isField_globalSections A) ι[A].left P
    (isTrivial_tensor_pullbackOver_inv A P hP hadd) hnt
  exact ModuleCat.isZero_of_subsingleton _

include hP hadd in
/-- **[Mum70, p. 76, (vii)]**, for `H¹`. -/
theorem isZero_H1_of_additive
    (hnt : ¬ DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf P) :
    IsZero (((moduleGlobalSections A.left).rightDerived 1).obj P) := by
  have h0 := isZero_globalSections_of_additive A P hP hadd hnt
  have := flat_mul_left A
  have : DCAG.SheafOfModules.IsInvertible A.left.sheaf.obj A.left.ringCatSheaf.property P := hP
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  let F : A.left.Modules := P
  have hc := DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible A.left F
  obtain ⟨e⟩ := nonempty_pullbackOver_mul_iso A P hP hadd
  refine DCAG.KunnethLowDegree.isZero_H1_of_isZero_H1_pullback (lift (𝟙 A) 1).left μ[A].left ?_ P
    ((DCAG.KunnethLowDegree.isZero_H1_tensor_pullback A.hom A.hom F P hP h0 h0).of_iso
      (((moduleGlobalSections (A ⊗ A).left).rightDerived 1).mapIso e))
  rw [← Over.comp_left]
  have : lift (𝟙 A) 1 ≫ μ[A] = 𝟙 A := by rw [← Hom.mul_def, mul_one]
  rw [this]
  exact Over.id_left _

include hP hadd in
/-- **[Mum70, p. 76, (vii)]**, in degrees at most one. -/
theorem isZero_cohomologyOverField_of_additive
    (hnt : ¬ DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf P) (n : ℕ)
    (hn : n < 2) : IsZero (cohomologyOverField k A.hom P n) := by
  refine (ModuleCat.restrictScalars _).map_isZero ?_
  obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
  · exact (isZero_globalSections_of_additive A P hP hadd hnt).of_iso
      ((moduleGlobalSections A.left).rightDerivedZeroIsoSelf.app P)
  · exact isZero_H1_of_additive A P hP hadd hnt

end Additive

/-! ### The fibres of the Poincaré sheaf -/

section Mumford

variable [IsAlgClosed k] [AlgebraicGeometry.IsAbelianVariety k A]
  (L N : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
  (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
  (hN : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf N)
  (hLN : DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
    (schemeTensor A.left L N))

include hL hN hLN in
/-- For `M = m^*L ⊗ p₁^*N ⊗ p₂^*N` with `L ⊗ N` trivial and a rational point `b`, the class of the
restriction of `M` to `{b} × A` is additive: the theorem of the cube for `b`, `f`, `g`. -/
theorem pullbackPicardClass_mumfordSheaf_point_mul (b : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (h : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      (pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) (mumfordSheaf A L N)))
    {B : Over (Spec (.of k))} (f g : B ⟶ A) :
    pullbackPicardClass (f * g).left
        (pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) (mumfordSheaf A L N)) h =
      pullbackPicardClass f.left
          (pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) (mumfordSheaf A L N)) h +
        pullbackPicardClass g.left
          (pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) (mumfordSheaf A L N)) h := by
  have hM := isInvertible_mumfordSheaf A L N hL hN
  have key (f : B ⟶ A) : pullbackPicardClass f.left
      (pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) (mumfordSheaf A L N)) h =
        pullbackPicardClass ((toUnit B ≫ b) * f).left L hL -
          pullbackPicardClass f.left L hL := by
    rw [← DCAG.SheafOfModules.pullbackPicardClass_comp _ _ _ hM h, ← Over.comp_left, comp_lift,
      Category.comp_id, ← Category.assoc, toUnit_unique (f ≫ toUnit A) (toUnit B),
      pullbackPicardClass_mumfordSheaf A L N hL hN,
      pullbackPicardClass_eq_neg_of_isTrivial A L N hL hN hLN,
      pullbackPicardClass_eq_neg_of_isTrivial A L N hL hN hLN,
      pullbackPicardClass_toUnit_comp, neg_zero, add_zero, sub_eq_add_neg]
  have hcube := pullbackPicardClass_cubeRelation_of_hasCubeRelation
    (hasCubeRelation_of_isAlgClosed A) L hL (toUnit B ≫ b) f g
  rw [pullbackPicardClass_toUnit_comp, add_zero, mul_assoc] at hcube
  have habel {G : Type _} [AddCommGroup G] (s x y xy bx bY : G) (h : s + x + y = bx + bY + xy) :
      s - xy = bx - x + (bY - y) := by
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq h)]
    abel
  rw [key, key, key]
  exact habel _ _ _ _ _ _ hcube

/-- **The Poincaré sheaf has no cohomology on the fibre over a rational point `b ≠ e`**
[Mum70, p. 76, (vii)]. -/
theorem isZero_cohomologyOverField_pullback_point_poincareSheaf
    (hA : topologicalKrullDim A.left = 1) (b : 𝟙_ (Over (Spec (.of k))) ⟶ A) (hb : b ≠ η[A])
    (n : ℕ) (hn : n < 2) :
    IsZero (cohomologyOverField k A.hom
      ((Scheme.Modules.pullback (lift (toUnit A ≫ b) (𝟙 A)).left).obj (poincareSheaf A)) n) := by
  have hL := isInvertible_invertibleSheaf_unitIdeal A hA
  have hN := isInvertible_negativeTwist_unitIdeal A hA
  have hLN := isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA
  have hP := isInvertible_pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) _
    (isInvertible_poincareSheaf A hA)
  exact isZero_cohomologyOverField_of_additive A _ hP
    (pullbackPicardClass_mumfordSheaf_point_mul A _ _ hL hN hLN b hP)
    (not_isTrivial_pullback_point_poincareSheaf A hA b hb) n hn

end Mumford

/-- **`R(p₁)_*𝒫 ≅ e_*𝒪[-1]`** for the Poincaré sheaf `𝒫` of an abelian variety `A` of dimension one
over an algebraically closed field, with unit `e` [Mum70, Section 13]. -/
theorem nonempty_directImagePoincare_iso [IsAlgClosed k] [AlgebraicGeometry.IsAbelianVariety k A]
    (hA : topologicalKrullDim A.left = 1) :
    letI := HasDerivedCategory.standard A.left.Modules
    Nonempty (directImagePoincare A ≅ (DerivedCategory.singleFunctor A.left.Modules 1).obj
      ((Scheme.Modules.pushforward (η[A]).left).obj (SheafOfModules.unit _))) :=
  nonempty_derivedPushforward_poincareSheaf_iso A hA
    (isZero_cohomologyOverField_pullback_point_poincareSheaf A hA)
    (not_isTrivial_pullback_poincareSheaf_of_ne_one A hA)

end DCAG.Examples
