/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Characterizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Localization.FiniteProducts
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.LocallySmallClassicalGenerator
public import Preliminaries.DerivedCategories.LocallySmallCompactEnvelope
import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
import Preliminaries.MoreOnAlgebra.DerivedCategory.ProjectiveHomology

/-!
# Compact objects of a derived category

Let `C` be an abelian category with enough injectives and exact countable products.  Its derived
category is locally small and has the coproducts of `C`.  A compact projective object of `C` in one
degree is compact in `D(C)`, and it is a weak generator if it is a separator.

## Main results

* `DCAG.Perfect.exists_sum_cofan_of_isCompactObject`: a morphism from a compact object to a
  coproduct is a finite sum of morphisms to the summands.
* `DCAG.Perfect.locallySmall_derivedCategory`, `DCAG.Perfect.hasCoproductsOfShape_derivedCategory`.
* `DCAG.Perfect.isCompactObject_derived_single`,
  `DCAG.Perfect.isWeakTriangulatedGenerator_single_of_projective_separator`: the statements on
  projective objects.
* `DCAG.Perfect.triangEnvelope_map_iff`: a triangulated equivalence preserves and reflects
  membership in the thick subcategory of one object. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped DirectSum

universe u v w

namespace DCAG.Perfect

/-! ### Compact objects of preadditive categories -/

section Preadditive

variable {C : Type*} [Category C] [Preadditive C]

/-- The map `⨁ Hom(P, E j) ⟶ Hom(P, ∐ E)` is injective. -/
theorem injective_directSumToHom (P : C) {J : Type*} [DecidableEq J] (E : J → C) [HasCoproduct E] :
    Function.Injective (DirectSum.toAddMonoid
      (fun j ↦ Preadditive.rightComp P (Sigma.ι E j))) := by
  have hp (j : J) (x : ⨁ i, (P ⟶ E i)) :
      DirectSum.toAddMonoid (fun i ↦ Preadditive.rightComp P (Sigma.ι E i)) x ≫
        Sigma.desc (Pi.single j (𝟙 (E j))) = x j := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [Preadditive.add_comp, hx, hy]
    | of i f =>
      by_cases h : i = j
      · subst i
        simp [DirectSum.toAddMonoid_of, Preadditive.rightComp]
      · simp [DirectSum.toAddMonoid_of, Preadditive.rightComp, h, Ne.symm h,
          DirectSum.of_eq_of_ne]
  exact fun x y h ↦ DFinsupp.ext fun j ↦ by rw [← hp j x, ← hp j y, h]

/-- An object `P` is compact if every morphism `P ⟶ ∐ E` is a finite sum of morphisms to the
summands. -/
private theorem isCompactObject_of_exists_sum (P : C)
    (h : ∀ (J : Type w) (E : J → C) [HasCoproduct E] (f : P ⟶ ∐ E),
      ∃ (s : Finset J) (a : ∀ j, P ⟶ E j), ∑ j ∈ s, a j ≫ Sigma.ι E j = f) :
    IsCompactObject.{w} P := by
  refine ⟨fun {J} _ E _ ↦ ⟨injective_directSumToHom _ _, fun f ↦ ?_⟩⟩
  obtain ⟨s, a, ha⟩ := h J E f
  exact ⟨∑ j ∈ s, DirectSum.of _ j (a j), by
    simpa [map_sum, DirectSum.toAddMonoid_of, Preadditive.rightComp] using ha⟩

/-- A morphism from a compact object to a coproduct is a finite sum of morphisms to the summands. -/
theorem exists_sum_cofan_of_isCompactObject (P : C) [IsCompactObject.{w} P]
    {J : Type w} {E : J → C} {S : C} (ι : ∀ j, E j ⟶ S)
    (hc : IsColimit (Cofan.mk S ι)) (f : P ⟶ S) :
    ∃ (s : Finset J) (a : ∀ j, P ⟶ E j), ∑ j ∈ s, a j ≫ ι j = f := by
  classical
  obtain ⟨x, hx⟩ := (bijective_cofanMap P inferInstance ι hc).surjective f
  refine ⟨x.support, fun j ↦ x j, ?_⟩
  rw [← hx]
  conv_rhs => rw [← DFinsupp.sum_single (f := x)]
  exact ((map_sum (cofanMap P ι) _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ cofanMap_of P ι j (x j))).symm

variable {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] (P : C)

private theorem isCompactObject_of_map_injective
    (hF : ∀ Y, Function.Injective (F.map : (P ⟶ Y) → _))
    [IsCompactObject.{w} (F.obj P)] : IsCompactObject.{w} P := by
  classical
  refine isCompactObject_of_exists_sum P fun J E _ f ↦ ?_
  have hc : IsColimit (Cofan.mk (F.obj (∐ E)) fun j ↦ F.map (Sigma.ι E j)) :=
    isColimitMapCoconeCofanMkEquiv F E (Sigma.ι E)
      (isColimitOfPreserves F (coproductIsCoproduct E))
  obtain ⟨s, a, ha⟩ := exists_sum_cofan_of_isCompactObject (F.obj P) _ hc (F.map f)
  let p (j : J) : (∐ E) ⟶ E j := Sigma.desc (Pi.single j (𝟙 (E j)))
  have hp (i j : J) : F.map (Sigma.ι E i) ≫ F.map (p j) = if h : i = j then
      eqToHom (by rw [h]) else 0 := by
    rw [← F.map_comp, Sigma.ι_comp_desc]
    split_ifs with h
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, F.map_zero]
  have hproj (j : J) (hj : j ∈ s) : F.map f ≫ F.map (p j) = a j := by
    rw [← ha, Preadditive.sum_comp, Finset.sum_eq_single_of_mem j hj fun i _ h ↦ by
      rw [Category.assoc, hp, dite_eq_right h, comp_zero], Category.assoc, hp, dite_eq_left rfl]
    simp
  refine ⟨s, fun j ↦ f ≫ p j, hF _ ?_⟩
  rw [← ha, F.map_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by simp only [F.map_comp, hproj j hj]

private theorem isCompactObject_map_of_map_surjective [HasCoproducts.{w} C] [HasCoproducts.{w} D]
    [F.EssSurj]
    (hF : ∀ Y, Function.Surjective (F.map : (P ⟶ Y) → _))
    [IsCompactObject.{w} P] : IsCompactObject.{w} (F.obj P) := by
  refine isCompactObject_of_exists_sum _ fun J E _ f ↦ ?_
  let K (j : J) := F.objPreimage (E j)
  let e (j : J) : F.obj (K j) ≅ E j := F.objObjPreimageIso (E j)
  let t : F.obj (∐ K) ≅ ∐ E := PreservesCoproduct.iso F K ≪≫ Sigma.mapIso e
  have ht (j : J) : F.map (Sigma.ι K j) ≫ t.hom = (e j).hom ≫ Sigma.ι E j := by
    simp [t, ← ι_comp_sigmaComparison_assoc, ← PreservesCoproduct.inv_hom]
  obtain ⟨g, hg⟩ := hF _ (f ≫ t.inv)
  obtain ⟨s, a, ha⟩ := exists_sum_cofan_of_isCompactObject P (Sigma.ι K)
    (coproductIsCoproduct K) g
  refine ⟨s, fun j ↦ F.map (a j) ≫ (e j).hom, ?_⟩
  rw [← cancel_mono t.inv, ← hg, ← ha, Preadditive.sum_comp, F.map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Category.assoc, F.map_comp, ← ht, Iso.hom_inv_id, Category.comp_id]

end Preadditive

/-! ### The derived category -/

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If a morphism of complexes is zero in the derived category, then it is zero on cohomology. -/
theorem homologyMap_eq_zero_of_Q_map_eq_zero {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : DerivedCategory.Q.map f = 0) (n : ℤ) : HomologicalComplex.homologyMap f n = 0 := by
  apply (cancel_epi ((DerivedCategory.homologyFunctorFactors C n).hom.app K)).1
  rw [← DerivedCategory.homologyFunctorFactors_hom_naturality, hf, Functor.map_zero, zero_comp]
  exact comp_zero.symm

/-- A projective separator of `C` in degree `0` is a weak generator of `D(C)`. -/
theorem isWeakTriangulatedGenerator_single_of_projective_separator
    (P : C) [Projective P] (hP : IsSeparator P) :
    (ObjectProperty.singleton
      ((DerivedCategory.singleFunctor C 0).obj P)).IsWeakTriangulatedGenerator := by
  intro K hK
  have hH (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor C n).obj K) := by
    refine (IsZero.iff_id_eq_zero _).2 (hP _ _ fun G hG g ↦ ?_)
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hG
    have hz (h : P ⟶ (DerivedCategory.homologyFunctor C n).obj K) : h = 0 := by
      obtain ⟨f, rfl⟩ := (single_derived_homology_bijective P K n).surjective h
      have : f = 0 := hK f ⟨(DerivedCategory.singleFunctor C 0).obj P, -n,
        (((DerivedCategory.singleFunctors C).shiftIso (-n) n 0 (by lia)).app P).symm, by simp⟩
      simp [this]
    rw [hz (g ≫ _), hz (g ≫ _)]
  have : IsIso (0 : K ⟶ K) := (DerivedCategory.isIso_iff C _).2 fun n ↦ (hH n).isIso (hH n) _
  exact (IsZero.iff_id_eq_zero K).2 ((cancel_mono (0 : K ⟶ K)).1 (by simp))

variable [EnoughInjectives C] [HasProductsOfShape ℕ C] [HasExactLimitsOfShape (Discrete ℕ) C]

/-- The derived category is locally small. -/
theorem locallySmall_derivedCategory : LocallySmall.{v} (DerivedCategory C) := by
  refine ⟨fun X Y ↦ ?_⟩
  obtain ⟨I, e, hI⟩ := DerivedCategory.exists_map_bijective_Qh C Y
  let q := HomotopyCategory.quotient C (.up ℤ)
  let K := DerivedCategory.Q.objPreimage X
  let i : DerivedCategory.Qh.obj (q.obj K) ≅ X :=
    (DerivedCategory.quotientCompQhIso C).app K ≪≫ DerivedCategory.Q.objObjPreimageIso X
  have : Small.{v} (K ⟶ I.as) := small_self _
  have : Small.{v} (q.obj K ⟶ I) := small_of_surjective (f := q.map (X := K) (Y := I.as))
    q.map_surjective
  have : Small.{v} (DerivedCategory.Qh.obj (q.obj K) ⟶ DerivedCategory.Qh.obj I) :=
    small_of_surjective (hI (q.obj K)).surjective
  exact small_of_injective (Iso.homCongr i.symm e.symm).injective

/-- The derived category has the coproducts of `C`. -/
theorem hasCoproductsOfShape_derivedCategory (J : Type*) [HasCoproductsOfShape J C] :
    HasCoproductsOfShape J (DerivedCategory C) := by
  have := DerivedCategory.preservesColimitsOfShape_discrete_Q_of_enoughInjectives C J
  refine ⟨fun F ↦ ?_⟩
  let K : Discrete J ⥤ CochainComplex C ℤ :=
    Discrete.functor fun j ↦ DerivedCategory.Q.objPreimage (F.obj ⟨j⟩)
  exact hasColimit_of_iso (F := K ⋙ DerivedCategory.Q)
    (Discrete.natIso fun j ↦ (DerivedCategory.Q.objObjPreimageIso (F.obj j)).symm)

/-- A compact projective object of `C` in degree `n` is compact in `D(C)`. -/
theorem isCompactObject_derived_single [HasCoproducts.{v} C]
    (P : C) [Projective P] [IsCompactObject.{v} P] (n : ℤ) :
    IsCompactObject.{v} ((DerivedCategory.singleFunctor C n).obj P) := by
  let U := (CochainComplex.singleFunctor C n).obj P
  have : CochainComplex.IsKProjective U := CochainComplex.isKProjective_of_projective U n
  let e : U.X n ≅ P := HomologicalComplex.singleObjXSelf (.up ℤ) n P
  have : IsCompactObject.{v} ((HomologicalComplex.eval C (.up ℤ) n).obj U) :=
    isCompactObject_of_retract ‹IsCompactObject.{v} P› e.hom e.inv e.hom_inv_id
  have : IsCompactObject.{v} U := isCompactObject_of_map_injective
    (HomologicalComplex.eval C (.up ℤ) n) _ fun _ _ _ h ↦ HomologicalComplex.from_single_hom_ext h
  have := fun J : Type v ↦ DerivedCategory.preservesColimitsOfShape_discrete_Q_of_enoughInjectives C
    J
  have : HasCoproducts.{v} (DerivedCategory C) := fun J ↦ hasCoproductsOfShape_derivedCategory J
  exact isCompactObject_map_of_map_surjective DerivedCategory.Q U
    fun Y ↦ CochainComplex.IsKProjective.Q_map_surjective U Y

end Derived

/-! ### Thick subcategories -/

/-- Let `e : C ≌ D` be a triangulated equivalence.  Then `X` is in the thick subcategory of `P` if
and only if `e(X)` is in the thick subcategory of `e(P)`. -/
theorem triangEnvelope_map_iff
    {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    [e.inverse.CommShift ℤ] [e.inverse.IsTriangulated] (P X : C) :
    (ObjectProperty.singleton (e.functor.obj P)).triangEnvelope (e.functor.obj X) ↔
      (ObjectProperty.singleton P).triangEnvelope X := by
  refine ⟨fun h ↦ ?_, triangEnvelope_singleton_le_inverseImage e.functor P X⟩
  let T := (ObjectProperty.singleton P).triangEnvelope
  have hle : (ObjectProperty.singleton (e.inverse.obj (e.functor.obj P))).triangEnvelope ≤ T :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (ObjectProperty.singleton_le_iff.2
      (T.prop_of_iso (e.unitIso.app P) (ObjectProperty.le_triangEnvelope _ _ (by simp))))
  exact T.prop_of_iso (e.unitIso.app X).symm
    (hle _ (triangEnvelope_singleton_le_inverseImage e.inverse _ _ h))

end DCAG.Perfect
