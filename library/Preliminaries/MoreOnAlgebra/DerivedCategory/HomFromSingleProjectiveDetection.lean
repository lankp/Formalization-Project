/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/HomFromSingleProjectiveDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleNonzero
import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# Morphisms from the shifts of a projective object

Let `P` be a projective object of an abelian category. A morphism of the derived category from
`P[-j]` is zero if it is zero on `H^j`. Suppose moreover that every nonzero object receives a
nonzero morphism from `P`. Then an object of the derived category is zero if every morphism from a
shift of `P` to it is zero, and a morphism is an isomorphism if it induces bijections on the
morphisms from the shifts of `P`.

## Main results

* `DerivedCategory.eq_zero_of_homologyFunctor_map_eq_zero_of_projective`: the first statement.
* `DerivedCategory.isZero_of_forall_hom_singleFunctor_projective_eq_zero`: the second statement.
* `DerivedCategory.isIso_of_bijective_comp_singleFunctor_projective`: the third statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Pretriangulated
open HomologicalComplex

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : C) [Projective P]

omit [HasDerivedCategory C] in
variable {P} in
/-- Let `P` be projective. If the class in `H^j(D)` of a morphism from `P` to the cocycles is zero,
the morphism of complexes from `P` in degree `j` is homotopic to zero. -/
private theorem quotient_map_cochainHomFromSingleOfCycles_eq_zero {D : CochainComplex C ℤ} {j : ℤ}
    (v : P ⟶ D.cycles j) (hv : v ≫ D.homologyπ j = 0) :
    (HomotopyCategory.quotient C _).map (cochainHomFromSingleOfCycles v) = 0 := by
  have hS := ShortComplex.exact_of_g_is_cokernel (.mk _ _ (D.toCycles_comp_homologyπ (j - 1) j))
    (D.homologyIsCokernel (j - 1) j (by simp))
  let g := hS.liftFromProjective v hv
  have hg : g ≫ D.d (j - 1) j = v ≫ D.iCycles j := by
    rw [← D.toCycles_i (j - 1) j, ← assoc]
    exact congrArg (· ≫ _) (hS.liftFromProjective_comp v hv)
  rw [HomotopyCategory.quotient_map_eq_zero_iff]
  refine ⟨(CochainComplex.HomComplex.Cochain.equivHomotopy _ _).symm
    ⟨.fromSingleMk g (show j + (-1 : ℤ) = j - 1 by lia), ?_⟩⟩
  rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk g _ 0 j (by lia), hg]
  refine (CochainComplex.HomComplex.Cochain.fromSingleEquiv (show j + 0 = j by simp)).injective ?_
  simp [CochainComplex.HomComplex.Cochain.fromSingleEquiv]

variable {P} in
/-- Let `P` be projective. Every morphism of the derived category from `P` in degree `j` to a
complex is given by a morphism from `P` to the cocycles. -/
theorem exists_homFromSingleOfCycles_eq {D : CochainComplex C ℤ} {j : ℤ}
    (φ : (singleFunctor C j).obj P ⟶ Q.obj D) :
    ∃ v : P ⟶ D.cycles j, homFromSingleOfCycles v = φ := by
  have : ((CochainComplex.singleFunctor C j).obj P).IsKProjective := by
    have (n : ℤ) : Projective (((CochainComplex.singleFunctor C j).obj P).X n) :=
      inferInstanceAs (Projective (((single C (ComplexShape.up ℤ) j).obj P).X n))
    exact CochainComplex.isKProjective_of_projective _ j
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective _ _).surjective
    ((quotientCompQhIso C).hom.app _ ≫ φ ≫ (quotientCompQhIso C).inv.app D)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C _).map_surjective g
  have hf : Q.map f = φ := by
    rw [← cancel_epi ((quotientCompQhIso C).hom.app _),
      ← cancel_mono ((quotientCompQhIso C).inv.app D), assoc, assoc, ← hg]
    exact NatIso.naturality_2 (quotientCompQhIso C) f
  refine ⟨D.liftCycles ((singleObjXSelf (.up ℤ) j P).inv ≫ f.f j) (j + 1) (by simp) ?_, ?_⟩
  · rw [assoc, f.comm, single_obj_d, zero_comp, comp_zero]
  · rw [← hf, homFromSingleOfCycles]
    exact congrArg _ (from_single_hom_ext (by simp))

variable {P} in
/-- Let `P` be projective. A morphism of the derived category from `P` in degree `j` is zero if it
is zero on `H^j`. -/
theorem eq_zero_of_homologyFunctor_map_eq_zero_of_projective {j : ℤ} {K : DerivedCategory C}
    (φ : (singleFunctor C j).obj P ⟶ K) (hφ : (homologyFunctor C j).map φ = 0) : φ = 0 := by
  let e := Q.objObjPreimageIso K
  obtain ⟨v, hv⟩ := exists_homFromSingleOfCycles_eq (φ ≫ e.inv)
  have h : v ≫ (Q.objPreimage K).homologyπ j = 0 := by
    have h := homologyFunctorFactors_hom_naturality (cochainHomFromSingleOfCycles v) j
    rw [show Q.map _ = _ from hv, Functor.map_comp, hφ, zero_comp, zero_comp] at h
    have h' : homologyMap (cochainHomFromSingleOfCycles v) j = 0 :=
      (cancel_epi ((homologyFunctorFactors C j).hom.app _)).1 (h.symm.trans comp_zero.symm)
    rw [← singleObjHomologySelfIso_inv_comp_homologyMap v, h', comp_zero]
  have h0 : homFromSingleOfCycles v = 0 := by
    have hn := (quotientCompQhIso C).hom.naturality (cochainHomFromSingleOfCycles v)
    rw [homFromSingleOfCycles, ← cancel_epi ((quotientCompQhIso C).hom.app _), ← hn,
      Functor.comp_map, quotient_map_cochainHomFromSingleOfCycles_eq_zero v h]
    simp
  exact (cancel_mono e.inv).1 ((hv.symm.trans h0).trans zero_comp.symm)

/-- Let `P` be projective, and let every nonzero object receive a nonzero morphism from `P`. An
object of the derived category is zero if every morphism from a shift of `P` to it is zero. -/
theorem isZero_of_forall_hom_singleFunctor_projective_eq_zero
    (hP : ∀ F : C, ¬ IsZero F → ∃ ψ : P ⟶ F, ψ ≠ 0) (K : DerivedCategory C)
    (h : ∀ (j : ℤ) (φ : (singleFunctor C j).obj P ⟶ K), φ = 0) : IsZero K := by
  rw [isZero_iff_forall_isZero_homology]
  intro j
  by_contra hj
  obtain ⟨ψ, hψ⟩ := hP _ hj
  let D := Q.objPreimage K
  let e : Q.obj D ≅ K := Q.objObjPreimageIso K
  let α : (homologyFunctor C j).obj K ≅ D.homology j :=
    (homologyFunctor C j).mapIso e.symm ≪≫ (homologyFunctorFactors C j).app D
  let v : P ⟶ D.cycles j := Projective.factorThru (ψ ≫ α.hom) (D.homologyπ j)
  have hv : v ≫ D.homologyπ j ≠ 0 := by
    rw [Projective.factorThru_comp]
    exact fun hh ↦ hψ ((cancel_mono α.hom).1 (hh.trans zero_comp.symm))
  exact homFromSingleOfCycles_ne_zero v hv
    ((cancel_mono e.hom).1 ((h j (homFromSingleOfCycles v ≫ e.hom)).trans zero_comp.symm))

omit [Projective P] in
/-- If the composition with `f` is injective on the morphisms from the shifts of `P`, then so is
that with `f⟦1⟧`. -/
private theorem eq_zero_of_comp_shift_map_eq_zero {X Y : DerivedCategory C} (f : X ⟶ Y)
    (h : ∀ j : ℤ, Function.Injective (fun a : (singleFunctor C j).obj P ⟶ X ↦ a ≫ f)) (j : ℤ)
    (a : (singleFunctor C j).obj P ⟶ X⟦(1 : ℤ)⟧) (ha : a ≫ f⟦(1 : ℤ)⟧' = 0) : a = 0 := by
  let e := ((singleFunctors C).shiftIso (-1) (j + 1) j (by lia)).app P
  let ι := shiftFunctorCompIsoId (DerivedCategory C) (1 : ℤ) (-1) (by lia)
  have h₀ : e.inv ≫ a⟦(-1 : ℤ)⟧' ≫ ι.hom.app X = 0 := by
    apply h (j + 1)
    have hnat := ι.hom.naturality f
    simp only [Functor.comp_map, Functor.id_map] at hnat
    simp only [Category.assoc, ← hnat, ← Functor.map_comp_assoc, ha, Functor.map_zero,
      zero_comp, comp_zero]
  have h₁ : a⟦(-1 : ℤ)⟧' = 0 := by
    have : e.inv ≫ a⟦(-1 : ℤ)⟧' ≫ ι.hom.app X = e.inv ≫ 0 ≫ ι.hom.app X := by
      rwa [zero_comp, comp_zero]
    exact (cancel_mono (ι.hom.app X)).1 ((cancel_epi e.inv).1 this)
  exact (shiftFunctor (DerivedCategory C) (-1 : ℤ)).map_injective
    (h₁.trans (Functor.map_zero _ _ _).symm)

/-- Let `P` be projective, and let every nonzero object receive a nonzero morphism from `P`. A
morphism of the derived category is an isomorphism if it induces bijections on the morphisms from
the shifts of `P`. -/
theorem isIso_of_bijective_comp_singleFunctor_projective
    (hP : ∀ F : C, ¬ IsZero F → ∃ ψ : P ⟶ F, ψ ≠ 0) {X Y : DerivedCategory C} (f : X ⟶ Y)
    (h : ∀ j : ℤ, Function.Bijective (fun a : (singleFunctor C j).obj P ⟶ X ↦ a ≫ f)) :
    IsIso f := by
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g k
  apply (Triangle.isZero₃_iff_isIso₁ T hT).mp
  refine isZero_of_forall_hom_singleFunctor_projective_eq_zero P hP Z fun j a ↦ ?_
  have hak : a ≫ k = 0 := eq_zero_of_comp_shift_map_eq_zero P f (fun j ↦ (h j).1) j _ (by
    rw [Category.assoc]
    exact (congrArg (a ≫ ·) (comp_distTriang_mor_zero₃₁ T hT)).trans comp_zero)
  obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₃ T hT a hak
  obtain ⟨c, hc⟩ := (h j).surjective b
  rw [hb, ← hc, Category.assoc]
  exact (c ≫= comp_distTriang_mor_zero₁₂ T hT).trans comp_zero

end DerivedCategory
