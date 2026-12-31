/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentHomDescentTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentMayerVietoris

/-!
# Descent of derived morphisms and distinguished triangles in the first argument

For a relative descent situation [Stacks, Tag 0DI6] and objects `K₀`, `L₀` of `D(𝒪_{X₀})`, descent
of derived morphisms says that `colim Hom(Kᵢ, Lᵢ) ⟶ Hom(K, L)` is bijective, where `Kᵢ`, `Lᵢ`, `K`,
`L` are the derived pullbacks to `Xᵢ` and `X`.  For fixed `L₀` the objects `K₀` with this property
are closed under isomorphisms and binary biproducts, and those for which every shift has it under
distinguished triangles.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.stagePullback`,
  `AlgebraicGeometry.RelativeDescentSituation.limitPullback`: derived pullback from `X₀` to `Xᵢ` and
  to `X`.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.homTransition_map_comp`,
  `AlgebraicGeometry.RelativeDescentSituation.homComparison_map_comp`: the maps of the system are
  natural in the first argument.
* `AlgebraicGeometry.RelativeDescentSituation.homDescent_of_iso_fst`: invariance under an
  isomorphism of the first argument.
* `AlgebraicGeometry.RelativeDescentSituation.homDescent_biprod`: closure under binary biproducts.
* `AlgebraicGeometry.RelativeDescentSituation.homDescent_shift_obj₃`: closure under distinguished
  triangles, for the property at every shift.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace DCAG.DerivedPullback

variable {X Y Z : Scheme.{u}}

/-- **For morphisms `f ≫ g = k` of schemes, the map `Hom(Lg^*K, Lg^*L) ⟶ Hom(Lk^*K, Lk^*L)` is
natural in `K`.** -/
theorem schemeFactorHom_map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K K' L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (a : K ⟶ K')
    (φ : (derivedPullback g.toLRSHom.toShHom).obj K' ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    schemeFactorHom f g k h K L ((derivedPullback g.toLRSHom.toShHom).map a ≫ φ) =
      (derivedPullback k.toLRSHom.toShHom).map a ≫ schemeFactorHom f g k h K' L φ := by
  have nat := (schemeFactorIso f g k h).inv.naturality a
  simp only [Functor.comp_map] at nat
  simp only [schemeFactorHom, Iso.homCongr_apply, Functor.map_comp, Category.assoc, Iso.app_hom,
    Iso.app_inv]
  rw [reassoc_of% nat]

end DCAG.DerivedPullback

namespace CategoryTheory.Functor

/-- A morphism out of the image of a binary biproduct under an additive functor is the sum of
its two components. -/
theorem eq_map_fst_comp_add_map_snd_comp {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] {A B : C} [HasBinaryBiproduct A B]
    {W : D} (x : F.obj (A ⊞ B) ⟶ W) :
    x = F.map biprod.fst ≫ F.map biprod.inl ≫ x + F.map biprod.snd ≫ F.map biprod.inr ≫ x := by
  rw [← F.map_comp_assoc, ← F.map_comp_assoc, ← Preadditive.add_comp, ← F.map_add,
    biprod.total, F.map_id, Category.id_comp]

/-- If `a ≫ b = 0`, then `F(a) ≫ F(b) ≫ x = 0`. -/
theorem map_comp_map_comp_eq_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A B E : C} {a : A ⟶ B} {b : B ⟶ E} (hab : a ≫ b = 0) {W : D} (x : F.obj E ⟶ W) :
    F.map a ≫ F.map b ≫ x = 0 := by
  rw [← F.map_comp_assoc, hab, F.map_zero, zero_comp]

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : X₃ ⟶ X₁⟦(1 : ℤ)⟧)
  (hT : Triangle.mk f g h ∈ distTriang C) {W : D}

include hT

/-- Exactness of `Hom(F(-), W)` at `F(X₂)` for a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`. -/
theorem exists_eq_map_comp_of_distTriang₂ (φ : F.obj X₂ ⟶ W) (hφ : F.map f ≫ φ = 0) :
    ∃ ψ : F.obj X₃ ⟶ W, φ = F.map g ≫ ψ :=
  Triangle.yoneda_exact₂ _ (F.map_distinguished _ hT) φ hφ

/-- Exactness of `Hom(F(-), W)` at `F(X₃)` for a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`. -/
theorem exists_eq_map_comp_of_distTriang₃ (φ : F.obj X₃ ⟶ W) (hφ : F.map g ≫ φ = 0) :
    ∃ ψ : F.obj (X₁⟦(1 : ℤ)⟧) ⟶ W, φ = F.map h ≫ ψ := by
  obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ _ (F.map_distinguished _ hT) φ hφ
  exact ⟨((F.commShiftIso (1 : ℤ)).hom.app X₁) ≫ ψ, hψ.trans (Category.assoc _ _ _)⟩

/-- Exactness of `Hom(F(-), W)` at `F(X₁⟦1⟧)` for a distinguished triangle
`X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`. -/
theorem exists_eq_map_comp_of_distTriang₁ (φ : F.obj (X₁⟦(1 : ℤ)⟧) ⟶ W)
    (hφ : F.map h ≫ φ = 0) :
    ∃ ψ : F.obj (X₂⟦(1 : ℤ)⟧) ⟶ W, φ = F.map (f⟦(1 : ℤ)⟧') ≫ ψ := by
  obtain ⟨ψ, hψ⟩ := F.exists_eq_map_comp_of_distTriang₃ g h (-f⟦(1 : ℤ)⟧')
    (rot_of_distTriang _ hT) φ hφ
  refine ⟨-ψ, hψ.trans ?_⟩
  have e : F.map (-f⟦(1 : ℤ)⟧') = -F.map (f⟦(1 : ℤ)⟧') := F.map_neg
  rw [e]
  exact (Preadditive.neg_comp _ _).trans (Preadditive.comp_neg _ _).symm

end CategoryTheory.Functor

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

/-- The derived pullback `Lf_{i0}^*` from `X₀` to the stage `Xᵢ`. -/
abbrev stagePullback (i : D.LaterIndex) :=
  derivedPullback (D.toFixedStage i).toLRSHom.toShHom

/-- The derived pullback `Lf₀^*` from `X₀` to the limit `X`. -/
abbrev limitPullback := derivedPullback D.limitToFixedStage.toLRSHom.toShHom

section Naturality

variable {K₀ K₀' :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace))}
  (L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-- The transition maps `Hom(Kᵢ, Lᵢ) ⟶ Hom(Kⱼ, Lⱼ)` are natural in the first argument. -/
theorem homTransition_map_comp (a : K₀ ⟶ K₀') {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ : (D.stagePullback i).obj K₀' ⟶ (D.stagePullback i).obj L₀) :
    D.homTransition K₀ L₀ h ((D.stagePullback i).map a ≫ φ) =
      (D.stagePullback j).map a ≫ D.homTransition K₀' L₀ h φ :=
  DCAG.DerivedPullback.schemeFactorHom_map_comp (D.transition h) (D.toFixedStage i)
    (D.toFixedStage j) (D.transition_comp_toFixedStage h) K₀ K₀' L₀ a φ

/-- The comparison maps `Hom(Kᵢ, Lᵢ) ⟶ Hom(K, L)` are natural in the first argument. -/
theorem homComparison_map_comp (a : K₀ ⟶ K₀') (i : D.LaterIndex)
    (φ : (D.stagePullback i).obj K₀' ⟶ (D.stagePullback i).obj L₀) :
    D.homComparison K₀ L₀ i ((D.stagePullback i).map a ≫ φ) =
      (D.limitPullback).map a ≫ D.homComparison K₀' L₀ i φ :=
  DCAG.DerivedPullback.schemeFactorHom_map_comp (D.projection i) (D.toFixedStage i)
    D.limitToFixedStage (D.projection_comp_toFixedStage i) K₀ K₀' L₀ a φ

end Naturality

section Additivity

variable (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-- The transition maps `Hom(Kᵢ, Lᵢ) ⟶ Hom(Kⱼ, Lⱼ)` are additive. -/
theorem homTransition_add {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ ψ : (D.stagePullback i).obj K₀ ⟶ (D.stagePullback i).obj L₀) :
    D.homTransition K₀ L₀ h (φ + ψ) = D.homTransition K₀ L₀ h φ + D.homTransition K₀ L₀ h ψ :=
  DCAG.DerivedPullback.schemeFactorHom_add (D.transition h) (D.toFixedStage i)
    (D.toFixedStage j) (D.transition_comp_toFixedStage h) K₀ L₀ φ ψ

/-- The comparison maps `Hom(Kᵢ, Lᵢ) ⟶ Hom(K, L)` are additive. -/
theorem homComparison_add (i : D.LaterIndex)
    (φ ψ : (D.stagePullback i).obj K₀ ⟶ (D.stagePullback i).obj L₀) :
    D.homComparison K₀ L₀ i (φ + ψ) = D.homComparison K₀ L₀ i φ + D.homComparison K₀ L₀ i ψ :=
  DCAG.DerivedPullback.schemeFactorHom_add (D.projection i) (D.toFixedStage i)
    D.limitToFixedStage (D.projection_comp_toFixedStage i) K₀ L₀ φ ψ

/-- The transition map `Hom(Kᵢ, Lᵢ) ⟶ Hom(Kⱼ, Lⱼ)` as a group homomorphism. -/
def homTransitionAddHom {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    ((D.stagePullback i).obj K₀ ⟶ (D.stagePullback i).obj L₀) →+
      ((D.stagePullback j).obj K₀ ⟶ (D.stagePullback j).obj L₀) :=
  AddMonoidHom.mk' (D.homTransition K₀ L₀ h) (D.homTransition_add K₀ L₀ h)

/-- The comparison map `Hom(Kᵢ, Lᵢ) ⟶ Hom(K, L)` as a group homomorphism. -/
def homComparisonAddHom (i : D.LaterIndex) :
    ((D.stagePullback i).obj K₀ ⟶ (D.stagePullback i).obj L₀) →+
      ((D.limitPullback).obj K₀ ⟶ (D.limitPullback).obj L₀) :=
  AddMonoidHom.mk' (D.homComparison K₀ L₀ i) (D.homComparison_add K₀ L₀ i)

/-- The transition maps preserve differences. -/
theorem homTransition_sub {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ ψ : (D.stagePullback i).obj K₀ ⟶ (D.stagePullback i).obj L₀) :
    D.homTransition K₀ L₀ h (φ - ψ) = D.homTransition K₀ L₀ h φ - D.homTransition K₀ L₀ h ψ :=
  (D.homTransitionAddHom K₀ L₀ h).map_sub φ ψ

/-- The comparison maps preserve differences. -/
theorem homComparison_sub (i : D.LaterIndex)
    (φ ψ : (D.stagePullback i).obj K₀ ⟶ (D.stagePullback i).obj L₀) :
    D.homComparison K₀ L₀ i (φ - ψ) = D.homComparison K₀ L₀ i φ - D.homComparison K₀ L₀ i ψ :=
  (D.homComparisonAddHom K₀ L₀ i).map_sub φ ψ

/-- The transition maps preserve zero. -/
theorem homTransition_zero {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.homTransition K₀ L₀ h 0 = 0 :=
  (D.homTransitionAddHom K₀ L₀ h).map_zero

/-- The comparison maps preserve zero. -/
theorem homComparison_zero (i : D.LaterIndex) : D.homComparison K₀ L₀ i 0 = 0 :=
  (D.homComparisonAddHom K₀ L₀ i).map_zero

end Additivity

/-- Two stages have a common later stage. -/
theorem exists_laterIndex_ge_ge (i j : D.LaterIndex) :
    ∃ k : D.LaterIndex, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := by
  have := D.isDirected_laterIndex
  exact directed_of (· ≤ ·) i j

section Closure

variable (L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

section Helpers

variable {X Y : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace))}

/-- If the comparison map sends `φ` to `ψ`, it sends `a ≫ φ` to `a ≫ ψ`. -/
theorem homComparison_map_comp_of_eq (a : X ⟶ Y) {i : D.LaterIndex}
    {φ : (D.stagePullback i).obj Y ⟶ (D.stagePullback i).obj L₀}
    {ψ : (D.limitPullback).obj Y ⟶ (D.limitPullback).obj L₀}
    (hφ : D.homComparison Y L₀ i φ = ψ) :
    D.homComparison X L₀ i ((D.stagePullback i).map a ≫ φ) = (D.limitPullback).map a ≫ ψ :=
  (D.homComparison_map_comp L₀ a i φ).trans (congrArg (fun x ↦ (D.limitPullback).map a ≫ x) hφ)

/-- If the comparison map sends `φ` to `ψ`, it sends each transition image of `φ` to `ψ`. -/
theorem homComparison_homTransition_of_eq {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    {φ : (D.stagePullback i).obj X ⟶ (D.stagePullback i).obj L₀}
    {ψ : (D.limitPullback).obj X ⟶ (D.limitPullback).obj L₀}
    (hφ : D.homComparison X L₀ i φ = ψ) :
    D.homComparison X L₀ j (D.homTransition X L₀ h φ) = ψ :=
  (D.homComparison_homTransition X L₀ h φ).trans hφ

/-- Morphisms whose transition images at a stage agree have equal images at each later stage. -/
theorem homTransition_eq_of_le {i j k : D.LaterIndex} (hij : i.1 ≤ j.1) (hjk : j.1 ≤ k.1)
    {φ φ' : (D.stagePullback i).obj X ⟶ (D.stagePullback i).obj L₀}
    (e : D.homTransition X L₀ hij φ = D.homTransition X L₀ hij φ') :
    D.homTransition X L₀ (hij.trans hjk) φ = D.homTransition X L₀ (hij.trans hjk) φ' :=
  (D.homTransition_homTransition X L₀ hij hjk φ).symm.trans
    ((congrArg (D.homTransition X L₀ hjk) e).trans (D.homTransition_homTransition X L₀ hij hjk φ'))

/-- If the transition images of `a ≫ φ` and `a ≫ φ'` agree, then so do the precomposites with `a` of
the transition images of `φ` and `φ'`. -/
theorem homTransition_map_comp_of_eq (a : X ⟶ Y) {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    {φ φ' : (D.stagePullback i).obj Y ⟶ (D.stagePullback i).obj L₀}
    (e : D.homTransition X L₀ h ((D.stagePullback i).map a ≫ φ) =
      D.homTransition X L₀ h ((D.stagePullback i).map a ≫ φ')) :
    (D.stagePullback j).map a ≫ D.homTransition Y L₀ h φ =
      (D.stagePullback j).map a ≫ D.homTransition Y L₀ h φ' :=
  (D.homTransition_map_comp L₀ a h φ).symm.trans (e.trans (D.homTransition_map_comp L₀ a h φ'))

/-- If `φ` and `φ'` have the same image under the comparison map, so have `a ≫ φ` and `a ≫ φ'`. -/
theorem homComparison_map_comp_congr (a : X ⟶ Y) {i : D.LaterIndex}
    {φ φ' : (D.stagePullback i).obj Y ⟶ (D.stagePullback i).obj L₀}
    (e : D.homComparison Y L₀ i φ = D.homComparison Y L₀ i φ') :
    D.homComparison X L₀ i ((D.stagePullback i).map a ≫ φ) =
      D.homComparison X L₀ i ((D.stagePullback i).map a ≫ φ') :=
  (D.homComparison_map_comp L₀ a i φ).trans
    ((congrArg (fun x ↦ (D.limitPullback).map a ≫ x) e).trans
      (D.homComparison_map_comp L₀ a i φ').symm)

/-- Suppose derived morphisms out of `X` descend.  If `a : X ⟶ Y` satisfies `a ≫ ψ = 0` for the
image `ψ` of `φ` in the limit, then `a` kills a transition image of `φ`. -/
private theorem exists_map_comp_homTransition_eq_zero (hX : D.HomDescent X L₀) (a : X ⟶ Y)
    {i : D.LaterIndex} {φ : (D.stagePullback i).obj Y ⟶ (D.stagePullback i).obj L₀}
    {ψ : (D.limitPullback).obj Y ⟶ (D.limitPullback).obj L₀}
    (hφ : D.homComparison Y L₀ i φ = ψ) (hψ : (D.limitPullback).map a ≫ ψ = 0) :
    ∃ (j : D.LaterIndex) (hij : i.1 ≤ j.1),
      (D.stagePullback j).map a ≫ D.homTransition Y L₀ hij φ = 0 := by
  obtain ⟨j, hij, hj⟩ := hX.2 i _ _ ((D.homComparison_map_comp_of_eq L₀ a hφ).trans
    (hψ.trans (D.homComparison_zero X L₀ i).symm))
  exact ⟨j, hij, (D.homTransition_map_comp L₀ a hij φ).symm.trans
    (hj.trans (D.homTransition_zero X L₀ hij))⟩

/-- Suppose derived morphisms out of `X` and `Y` descend.  If the image of `χ` in the limit factors
through `a : X ⟶ Y`, then so does a transition image of `χ`. -/
private theorem exists_homTransition_eq_map_comp (hX : D.HomDescent X L₀) (hY : D.HomDescent Y L₀)
    (a : X ⟶ Y) {j : D.LaterIndex} (χ : (D.stagePullback j).obj X ⟶ (D.stagePullback j).obj L₀)
    (ω : (D.limitPullback).obj Y ⟶ (D.limitPullback).obj L₀)
    (hω : D.homComparison X L₀ j χ = (D.limitPullback).map a ≫ ω) :
    ∃ (l : D.LaterIndex) (hjl : j.1 ≤ l.1)
      (η : (D.stagePullback l).obj Y ⟶ (D.stagePullback l).obj L₀),
      D.homTransition X L₀ hjl χ = (D.stagePullback l).map a ≫ η := by
  obtain ⟨k, ωk, hωk⟩ := hY.1 ω
  obtain ⟨m, hjm, hkm⟩ := D.exists_laterIndex_ge_ge j k
  obtain ⟨l, hml, hl⟩ := hX.2 m _ _ ((D.homComparison_homTransition X L₀ hjm χ).trans (hω.trans
    (D.homComparison_map_comp_of_eq L₀ a (D.homComparison_homTransition_of_eq L₀ hkm hωk)).symm))
  exact ⟨l, hjm.trans hml, _, (D.homTransition_homTransition X L₀ hjm hml χ).symm.trans
    (hl.trans (D.homTransition_map_comp L₀ a hml _))⟩

end Helpers

/-- **Descent of derived morphisms (`HomDescent`: `colim Hom(K_i, L_i) ⟶ Hom(K, L)` is bijective) is
invariant under an isomorphism of the first argument.** -/
theorem homDescent_of_iso_fst {K₀ K₀' : DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace))} (e : K₀ ≅ K₀') (hd : D.HomDescent K₀ L₀) :
    D.HomDescent K₀' L₀ := by
  refine ⟨fun ψ ↦ ?_, fun i φ φ' hφ ↦ ?_⟩
  · obtain ⟨i, φ, hφ⟩ := hd.1 ((D.limitPullback).map e.hom ≫ ψ)
    exact ⟨i, (D.stagePullback i).map e.inv ≫ φ, (D.homComparison_map_comp_of_eq L₀ e.inv hφ).trans
      (e.inv_hom_id_map_assoc D.limitPullback ψ)⟩
  · obtain ⟨j, hij, hj⟩ := hd.2 i ((D.stagePullback i).map e.hom ≫ φ)
      ((D.stagePullback i).map e.hom ≫ φ') (D.homComparison_map_comp_congr L₀ e.hom hφ)
    exact ⟨j, hij, (cancel_epi _).1 (D.homTransition_map_comp_of_eq L₀ e.hom hij hj)⟩

/-- If derived morphisms out of `K₁` and `K₂` descend, then each morphism out of `K₁ ⊞ K₂` in the
limit comes from a stage. -/
private theorem exists_homComparison_eq_of_biprod {K₁ K₂ : DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace))}
    (h₁ : D.HomDescent K₁ L₀) (h₂ : D.HomDescent K₂ L₀)
    (ψ : (D.limitPullback).obj (K₁ ⊞ K₂) ⟶ (D.limitPullback).obj L₀) :
    ∃ (i : D.LaterIndex)
      (φ : (D.stagePullback i).obj (K₁ ⊞ K₂) ⟶ (D.stagePullback i).obj L₀),
      D.homComparison (K₁ ⊞ K₂) L₀ i φ = ψ := by
  have t₁ := h₁.1 ((D.limitPullback).map (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) ≫ ψ)
  obtain ⟨i₁, φ₁, hφ₁⟩ := t₁
  have t₂ := h₂.1 ((D.limitPullback).map (biprod.inr : K₂ ⟶ K₁ ⊞ K₂) ≫ ψ)
  obtain ⟨i₂, φ₂, hφ₂⟩ := t₂
  have t₃ := D.exists_laterIndex_ge_ge i₁ i₂
  obtain ⟨k, h₁k, h₂k⟩ := t₃
  exact ⟨k, (D.stagePullback k).map (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) ≫
      D.homTransition K₁ L₀ h₁k φ₁ +
    (D.stagePullback k).map (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) ≫ D.homTransition K₂ L₀ h₂k φ₂,
    (D.homComparison_add _ L₀ k _ _).trans ((congrArg₂ (· + ·)
      (D.homComparison_map_comp_of_eq L₀ _ (D.homComparison_homTransition_of_eq L₀ h₁k hφ₁))
      (D.homComparison_map_comp_of_eq L₀ _
        (D.homComparison_homTransition_of_eq L₀ h₂k hφ₂))).trans
      ((D.limitPullback).eq_map_fst_comp_add_map_snd_comp ψ).symm)⟩

/-- If derived morphisms out of `K₁` and `K₂` descend, then two morphisms out of `K₁ ⊞ K₂` at a
stage that agree in the limit agree at a later stage. -/
private theorem exists_homTransition_eq_of_biprod {K₁ K₂ : DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace))}
    (h₁ : D.HomDescent K₁ L₀) (h₂ : D.HomDescent K₂ L₀) (i : D.LaterIndex)
    (φ φ' : (D.stagePullback i).obj (K₁ ⊞ K₂) ⟶ (D.stagePullback i).obj L₀)
    (hφ : D.homComparison (K₁ ⊞ K₂) L₀ i φ = D.homComparison (K₁ ⊞ K₂) L₀ i φ') :
    ∃ (j : D.LaterIndex) (hj : i.1 ≤ j.1),
      D.homTransition (K₁ ⊞ K₂) L₀ hj φ = D.homTransition (K₁ ⊞ K₂) L₀ hj φ' := by
  have t₁ := h₁.2 i ((D.stagePullback i).map (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) ≫ φ)
    ((D.stagePullback i).map (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) ≫ φ')
    (D.homComparison_map_comp_congr L₀ _ hφ)
  obtain ⟨j₁, hij₁, hj₁⟩ := t₁
  have t₂ := h₂.2 i ((D.stagePullback i).map (biprod.inr : K₂ ⟶ K₁ ⊞ K₂) ≫ φ)
    ((D.stagePullback i).map (biprod.inr : K₂ ⟶ K₁ ⊞ K₂) ≫ φ')
    (D.homComparison_map_comp_congr L₀ _ hφ)
  obtain ⟨j₂, hij₂, hj₂⟩ := t₂
  have t₃ := D.exists_laterIndex_ge_ge j₁ j₂
  obtain ⟨k, h₁k, h₂k⟩ := t₃
  have e₁ := D.homTransition_map_comp_of_eq L₀ _ (hij₁.trans h₁k)
    (D.homTransition_eq_of_le L₀ hij₁ h₁k hj₁)
  have e₂ := D.homTransition_map_comp_of_eq L₀ _ (hij₂.trans h₂k)
    (D.homTransition_eq_of_le L₀ hij₂ h₂k hj₂)
  exact ⟨k, hij₁.trans h₁k,
    ((D.stagePullback k).eq_map_fst_comp_add_map_snd_comp _).trans
      ((congrArg₂ (fun x y ↦ (D.stagePullback k).map (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) ≫ x +
        (D.stagePullback k).map (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) ≫ y) e₁ e₂).trans
        ((D.stagePullback k).eq_map_fst_comp_add_map_snd_comp _).symm)⟩

/-- **Descent of derived morphisms (`HomDescent`) is closed under binary biproducts in the first
argument.** -/
theorem homDescent_biprod (K₁ K₂ : DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace)))
    (h₁ : D.HomDescent K₁ L₀) (h₂ : D.HomDescent K₂ L₀) : D.HomDescent (K₁ ⊞ K₂) L₀ :=
  ⟨D.exists_homComparison_eq_of_biprod L₀ h₁ h₂, D.exists_homTransition_eq_of_biprod L₀ h₁ h₂⟩

section Triangle

variable {X₁ X₂ X₃ : DerivedCategory (SheafOfModules.{u}
    (structureSheafRing D.X₀.left.toRingedSpace))}
  (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : X₃ ⟶ X₁⟦(1 : ℤ)⟧)
  (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory (SheafOfModules.{u}
    (structureSheafRing D.X₀.left.toRingedSpace))))

include hT in
/-- Let `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle.  If derived morphisms out of `X₁`, `X₂`
and `X₁⟦1⟧` descend, then each morphism out of `X₃` in the limit comes from a stage. -/
theorem exists_homComparison_eq_of_distTriang (h₂ : D.HomDescent X₂ L₀)
    (h₁ : D.HomDescent X₁ L₀) (h₁' : D.HomDescent (X₁⟦(1 : ℤ)⟧) L₀)
    (ψ : (D.limitPullback).obj X₃ ⟶ (D.limitPullback).obj L₀) :
    ∃ (i : D.LaterIndex) (φ : (D.stagePullback i).obj X₃ ⟶ (D.stagePullback i).obj L₀),
      D.homComparison X₃ L₀ i φ = ψ := by
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨i, φ₂, hφ₂⟩ := h₂.1 ((D.limitPullback).map g ≫ ψ)
  obtain ⟨j, hij, hj'⟩ := D.exists_map_comp_homTransition_eq_zero L₀ h₁ f hφ₂
    ((D.limitPullback).map_comp_map_comp_eq_zero hfg ψ)
  obtain ⟨φ₃, hφ₃⟩ := (D.stagePullback j).exists_eq_map_comp_of_distTriang₂ f g h hT _ hj'
  have hψ' : (D.limitPullback).map g ≫ (ψ - D.homComparison X₃ L₀ j φ₃) = 0 :=
    (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 (hφ₂.symm.trans
      ((D.homComparison_homTransition X₂ L₀ hij φ₂).symm.trans
        ((congrArg (D.homComparison X₂ L₀ j) hφ₃).trans (D.homComparison_map_comp L₀ g j φ₃)))))
  obtain ⟨χ, hχ⟩ := (D.limitPullback).exists_eq_map_comp_of_distTriang₃ f g h hT _ hψ'
  obtain ⟨k, χk, hχk⟩ := h₁'.1 χ
  obtain ⟨m, hjm, hkm⟩ := D.exists_laterIndex_ge_ge j k
  exact ⟨m, D.homTransition _ _ hjm φ₃ + (D.stagePullback m).map h ≫ D.homTransition _ _ hkm χk,
    (D.homComparison_add _ L₀ m _ _).trans ((congrArg₂ (· + ·)
      (D.homComparison_homTransition X₃ L₀ hjm φ₃)
      ((D.homComparison_map_comp_of_eq L₀ h (D.homComparison_homTransition_of_eq L₀ hkm hχk)).trans
        hχ.symm)).trans (add_sub_cancel _ _))⟩

include hT in
/-- Let `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle.  If derived morphisms out of `X₂`,
`X₁⟦1⟧` and `X₂⟦1⟧` descend, then two morphisms out of `X₃` at a stage that agree in the limit agree
at a later stage. -/
theorem exists_homTransition_eq_of_distTriang (h₂ : D.HomDescent X₂ L₀)
    (h₂' : D.HomDescent (X₂⟦(1 : ℤ)⟧) L₀) (h₁' : D.HomDescent (X₁⟦(1 : ℤ)⟧) L₀)
    (i : D.LaterIndex) (φ φ' : (D.stagePullback i).obj X₃ ⟶ (D.stagePullback i).obj L₀)
    (hφ : D.homComparison X₃ L₀ i φ = D.homComparison X₃ L₀ i φ') :
    ∃ (j : D.LaterIndex) (hj : i.1 ≤ j.1),
      D.homTransition X₃ L₀ hj φ = D.homTransition X₃ L₀ hj φ' := by
  have hhf : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have hδ : D.homComparison X₃ L₀ i (φ - φ') = 0 :=
    (D.homComparison_sub X₃ L₀ i φ φ').trans (sub_eq_zero.2 hφ)
  obtain ⟨j, hij, hj'⟩ := D.exists_map_comp_homTransition_eq_zero L₀ h₂ g hδ comp_zero
  obtain ⟨χ, hχ⟩ := (D.stagePullback j).exists_eq_map_comp_of_distTriang₃ f g h hT _ hj'
  have hχ0 : (D.limitPullback).map h ≫ D.homComparison _ L₀ j χ = 0 :=
    (D.homComparison_map_comp L₀ h j χ).symm.trans
      ((congrArg (D.homComparison X₃ L₀ j) hχ).symm.trans
        ((D.homComparison_homTransition X₃ L₀ hij _).trans hδ))
  obtain ⟨ω, hω⟩ := (D.limitPullback).exists_eq_map_comp_of_distTriang₁ f g h hT _ hχ0
  obtain ⟨l, hjl, η, hη⟩ := D.exists_homTransition_eq_map_comp L₀ h₁' h₂' _ χ ω hω
  have hzero : D.homTransition X₃ L₀ (hij.trans hjl) (φ - φ') = 0 :=
    (D.homTransition_homTransition X₃ L₀ hij hjl _).symm.trans
      ((congrArg (D.homTransition X₃ L₀ hjl) hχ).trans
        ((D.homTransition_map_comp L₀ h hjl χ).trans
          ((congrArg (fun x ↦ (D.stagePullback l).map h ≫ x) hη).trans
            ((D.stagePullback l).map_comp_map_comp_eq_zero hhf _))))
  exact ⟨l, hij.trans hjl,
    sub_eq_zero.1 ((D.homTransition_sub X₃ L₀ _ φ φ').symm.trans hzero)⟩

include hT in
/-- **Descent of derived morphisms out of the third object of a distinguished triangle**
`X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, if they descend out of `X₁`, `X₂`, `X₁⟦1⟧` and `X₂⟦1⟧`. -/
theorem homDescent_of_distTriang (h₁ : D.HomDescent X₁ L₀) (h₂ : D.HomDescent X₂ L₀)
    (h₁' : D.HomDescent (X₁⟦(1 : ℤ)⟧) L₀) (h₂' : D.HomDescent (X₂⟦(1 : ℤ)⟧) L₀) :
    D.HomDescent X₃ L₀ :=
  ⟨D.exists_homComparison_eq_of_distTriang L₀ f g h hT h₂ h₁ h₁',
    D.exists_homTransition_eq_of_distTriang L₀ f g h hT h₂ h₂' h₁'⟩

end Triangle

/-- **Descent of derived morphisms out of the third object of a distinguished triangle `T`**, if
they descend out of the first two objects and their first shifts. -/
theorem homDescent_obj₃ (T : Triangle (DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace))))
    (hT : T ∈ distTriang (DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace))))
    (h₁ : D.HomDescent T.obj₁ L₀) (h₂ : D.HomDescent T.obj₂ L₀)
    (h₁' : D.HomDescent (T.obj₁⟦(1 : ℤ)⟧) L₀) (h₂' : D.HomDescent (T.obj₂⟦(1 : ℤ)⟧) L₀) :
    D.HomDescent T.obj₃ L₀ :=
  D.homDescent_of_distTriang L₀ T.mor₁ T.mor₂ T.mor₃ hT h₁ h₂ h₁' h₂'

/-- **If derived morphisms out of every shift of the first two objects of a distinguished triangle
descend, then so do those out of every shift of the third.** -/
theorem homDescent_shift_obj₃ (T : Triangle (DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace))))
    (hT : T ∈ distTriang (DerivedCategory (SheafOfModules.{u}
      (structureSheafRing D.X₀.left.toRingedSpace))))
    (h₁ : ∀ n : ℤ, D.HomDescent (T.obj₁⟦n⟧) L₀)
    (h₂ : ∀ n : ℤ, D.HomDescent (T.obj₂⟦n⟧) L₀) (n : ℤ) : D.HomDescent (T.obj₃⟦n⟧) L₀ :=
  D.homDescent_obj₃ L₀ ((CategoryTheory.shiftFunctor (Triangle _) n).obj T)
    (Triangle.shift_distinguished T hT n) (h₁ n) (h₂ n)
    (D.homDescent_of_iso_fst L₀ ((shiftFunctorAdd' _ n 1 (n + 1) rfl).app T.obj₁) (h₁ (n + 1)))
    (D.homDescent_of_iso_fst L₀ ((shiftFunctorAdd' _ n 1 (n + 1) rfl).app T.obj₂) (h₂ (n + 1)))

end Closure

end AlgebraicGeometry.RelativeDescentSituation

end
