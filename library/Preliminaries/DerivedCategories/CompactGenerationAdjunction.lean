/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/CompactGenerationAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.Generators

/-!
# Compact generators and adjunctions

Let `L ⊣ R` be an adjunction of additive functors such that `L` commutes with the shifts.

## Main results

* `CategoryTheory.isCompactObject_map_of_adjunction`: if `R` preserves coproducts, then `L`
  preserves compact objects.
* `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_ofObj_map_of_reflects_isZero`,
  `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_singleton_map_of_reflects_isZero`: if
  `R` reflects zero objects, then `L` maps a weakly generating family to a weakly generating family.
* `CategoryTheory.ObjectProperty.isZero_of_isZero_obj_of_isIso_counit`: if the counit is an
  isomorphism, then `R` reflects zero objects.

## References

* [Stacks Project, Tag 07LS](https://stacks.math.columbia.edu/tag/07LS)
* [Stacks Project, Tag 09SQ](https://stacks.math.columbia.edu/tag/09SQ)
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.ObjectProperty CategoryTheory.Pretriangulated

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

/-! ### Compactness -/

section Compactness

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- Let `L ⊣ R` be an adjunction of additive functors such that `R` preserves coproducts. Then `L`
maps compact objects to compact objects. -/
lemma isCompactObject_map_of_adjunction {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    (adj : L ⊣ R) [∀ I : Type w, PreservesColimitsOfShape (Discrete I) R]
    {K : C} (hK : IsCompactObject.{w} K) : IsCompactObject.{w} (L.obj K) := by
  classical
  refine ⟨fun {I} _ A _ ↦ ?_⟩
  have hc : IsColimit (Cofan.mk (R.obj (∐ A)) fun i ↦ R.map (Limits.Sigma.ι A i)) :=
    (isColimitMapCoconeCofanMkEquiv R A (Limits.Sigma.ι A))
      (isColimitOfPreserves R (coproductIsCoproduct A))
  have hKR : Function.Bijective (cofanMap K fun i ↦ R.map (Limits.Sigma.ι A i)) :=
    bijective_cofanMap K hK _ hc
  have hEq : (cofanMap K fun i ↦ R.map (Limits.Sigma.ι A i)).comp
        (DirectSum.map fun i ↦ (adj.homAddEquiv K (A i)).toAddMonoidHom) =
      (adj.homAddEquiv K (∐ A)).toAddMonoidHom.comp (cofanMap (L.obj K) (Limits.Sigma.ι A)) := by
    refine DirectSum.addHom_ext fun i f ↦ ?_
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.map_of,
      AddEquiv.coe_toAddMonoidHom, cofanMap_of, Adjunction.homAddEquiv_apply]
    exact (adj.homEquiv_naturality_right f (Limits.Sigma.ι A i)).symm
  change Function.Bijective (cofanMap (L.obj K) (Limits.Sigma.ι A))
  refine (Function.Bijective.of_comp_iff' (adj.homAddEquiv K (∐ A)).bijective _).mp ?_
  have hcomp : (adj.homAddEquiv K (∐ A)) ∘ (cofanMap (L.obj K) (Limits.Sigma.ι A)) =
      (cofanMap K fun i ↦ R.map (Limits.Sigma.ι A i)) ∘
        (DirectSum.map fun i ↦ (adj.homAddEquiv K (A i)).toAddMonoidHom) :=
    funext fun x ↦ (DFunLike.congr_fun hEq x).symm
  rw [hcomp]
  exact hKR.comp (bijective_directSumMap _ fun i ↦ (adj.homAddEquiv K (A i)).bijective)

end Compactness

/-! ### Generation -/

namespace ObjectProperty

section Generation

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasShift D ℤ]

/-- Let `L ⊣ R` be an adjunction such that `L` commutes with the shifts. If `E` is right orthogonal
to the shifts of the objects `L(Q i)`, then `R(E)` is right orthogonal to the shifts of the objects
`Q i`. -/
theorem rightOrthogonal_shiftClosure_ofObj_map_of_adjunction {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [L.Additive] [L.CommShift ℤ] {ι : Type*} (Q : ι → C) {E : D}
    (hE : ((ofObj fun i ↦ L.obj (Q i)).shiftClosure ℤ).rightOrthogonal E) :
    ((ofObj Q).shiftClosure ℤ).rightOrthogonal (R.obj E) := by
  have : R.Additive := adj.right_adjoint_additive
  rw [rightOrthogonal_shiftClosure_ofObj_iff] at hE ⊢
  intro i a f
  set g := (adj.homEquiv ((shiftFunctor C a).obj (Q i)) E).symm f with hg
  set e := (L.commShiftIso (A := ℤ) a).app (Q i) with he
  have hzero : e.inv ≫ g = 0 := hE i a _
  have hg0 : g = 0 := by
    rw [show g = e.hom ≫ e.inv ≫ g by rw [Iso.hom_inv_id_assoc], hzero, comp_zero]
  rw [show f = adj.homEquiv ((shiftFunctor C a).obj (Q i)) E g by
      rw [hg, Equiv.apply_symm_apply], hg0, adj.homEquiv_unit, Functor.map_zero, comp_zero]

/-- Let `L ⊣ R` be an adjunction such that `L` commutes with the shifts and `R` reflects zero
objects. If the family `Q` is weakly generating, then so is the family `L(Q i)`. -/
theorem isWeakTriangulatedGenerator_ofObj_map_of_reflects_isZero {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [L.Additive] [L.CommShift ℤ] (hR : ∀ E : D, IsZero (R.obj E) → IsZero E)
    {ι : Type*} (Q : ι → C) (hQ : (ofObj Q).IsWeakTriangulatedGenerator) :
    (ofObj fun i ↦ L.obj (Q i)).IsWeakTriangulatedGenerator := fun E hE ↦
  hR E (hQ _ (rightOrthogonal_shiftClosure_ofObj_map_of_adjunction adj Q hE))

omit [HasShift C ℤ] [HasShift D ℤ] in
/-- Let `L ⊣ R` be an adjunction of additive functors whose counit is an isomorphism. If `R(E)` is
zero, then so is `E`. -/
theorem isZero_of_isZero_obj_of_isIso_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Additive]
    (hcounit : ∀ E : D, IsIso (adj.counit.app E)) (E : D) (h : IsZero (R.obj E)) : IsZero E :=
  have : IsIso (adj.counit.app E) := hcounit E
  (L.map_isZero h).of_iso (asIso (adj.counit.app E)).symm

/-- Let `L ⊣ R` be an adjunction such that `L` commutes with the shifts and `R` reflects zero
objects. If `P` is a weak generator, then so is `L(P)`. -/
theorem isWeakTriangulatedGenerator_singleton_map_of_reflects_isZero {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [L.Additive] [L.CommShift ℤ] (hR : ∀ E : D, IsZero (R.obj E) → IsZero E)
    {P : C} (hP : (singleton P).IsWeakTriangulatedGenerator) :
    (singleton (L.obj P)).IsWeakTriangulatedGenerator :=
  isWeakTriangulatedGenerator_ofObj_map_of_reflects_isZero adj hR (fun _ : Unit ↦ P) hP

end Generation

end ObjectProperty

end CategoryTheory

end
