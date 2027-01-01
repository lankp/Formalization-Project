/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorReductionMachinery/
LeftFactorTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: the common part of the two cases of a bifunctor, for a functor of complexes
with a compatible map on cochains.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Mapping cones under a functor that acts on cochains

Let `Ψ` be a functor from the cochain complexes of `B` to those of `D`, and let `T` be additive maps
from the cochains `X → Y` to the cochains `Ψ X → Ψ Y` that agree with `Ψ` on morphisms and commute
with composition and the differential.  Then `Ψ` takes the mapping cone of `φ` to that of `Ψ φ`.
If `T` also agrees with the shift, `Ψ` takes the triangle of `φ` to that of `Ψ φ`.

## Main definitions

* `CochainComplex.mappingCone.isoOfCochainMap`: `Ψ (cone φ) ≅ cone (Ψ φ)`.
* `CochainComplex.mappingCone.triangleIsoOfCochainMap`: the isomorphism of triangles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace CochainComplex.mappingCone

variable {B D : Type*} [Category B] [Category D] [Preadditive B] [Preadditive D]
  [HasBinaryBiproducts B] [HasBinaryBiproducts D]
  (Ψ : CochainComplex B ℤ ⥤ CochainComplex D ℤ)
  (T : ∀ {X Y : CochainComplex B ℤ} {n : ℤ}, Cochain X Y n →+ Cochain (Ψ.obj X) (Ψ.obj Y) n)
  (hofHom : ∀ {X Y : CochainComplex B ℤ} (f : X ⟶ Y),
    T (Cochain.ofHom f) = Cochain.ofHom (Ψ.map f))
  (hcomp : ∀ {X Y Z : CochainComplex B ℤ} {n₁ n₂ n₁₂ : ℤ} (z₁ : Cochain X Y n₁)
    (z₂ : Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂), T (z₁.comp z₂ h) = (T z₁).comp (T z₂) h)
  (hδ : ∀ {X Y : CochainComplex B ℤ} (n m : ℤ) (z : Cochain X Y n), δ n m (T z) = T (δ n m z))
  {K L : CochainComplex B ℤ} (φ : K ⟶ L)

/-- The isomorphism `Ψ (cone φ) ≅ cone (Ψ φ)` for a functor `Ψ` with a compatible map `T` on
cochains. -/
noncomputable def isoOfCochainMap : Ψ.obj (mappingCone φ) ≅ mappingCone (Ψ.map φ) where
  hom := lift (Ψ.map φ)
    (Cocycle.mk (T (fst φ).1) 2 (by norm_num) (by rw [hδ, Cocycle.δ_eq_zero, map_zero]))
    (T (snd φ)) (by
      rw [Cocycle.mk_coe, hδ, δ_snd, ← hofHom, ← hcomp, ← map_add, neg_add_cancel, map_zero])
  inv := desc (Ψ.map φ) (T (inl φ)) (Ψ.map (inr φ)) (by
    rw [hδ, δ_inl, hofHom, Functor.map_comp])
  hom_inv_id := Cochain.ofHom_injective (by
    rw [Cochain.ofHom_comp, ofHom_lift, ofHom_desc,
      liftCochain_descCochain _ _ _ _ _ _ _ _ (zero_add 0), Cocycle.mk_coe, ← hofHom, ← hcomp,
      ← hcomp, ← map_add, id, hofHom, CategoryTheory.Functor.map_id])
  inv_hom_id := Cochain.ofHom_injective (by
    rw [Cochain.ofHom_comp, ofHom_lift, ofHom_desc,
      ext_cochain_from_iff _ (-1) 0 (neg_add_cancel 1),
      ext_cochain_to_iff _ (-1) 0 (neg_add_cancel 1),
      ext_cochain_to_iff _ 0 1 (zero_add 1)]
    simp only [← Cochain.comp_assoc_of_second_is_zero_cochain, inl_descCochain, inr_descCochain,
      Cochain.comp_id]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Cochain.comp_assoc _ _ _ _ (zero_add 1) (by norm_num), liftCochain_fst, inl_fst,
        Cocycle.mk_coe, ← hcomp, inl_fst, hofHom, CategoryTheory.Functor.map_id]
    · rw [Cochain.comp_assoc_of_third_is_zero_cochain, liftCochain_snd, ← hcomp, inl_snd, inl_snd,
        map_zero]
    · rw [Cochain.comp_assoc _ _ _ _ (zero_add 1) (zero_add 1), liftCochain_fst, inr_fst,
        Cocycle.mk_coe, ← hofHom, ← hcomp, inr_fst, map_zero]
    · rw [Cochain.comp_assoc_of_third_is_zero_cochain, liftCochain_snd, inr_snd, ← hofHom, ← hcomp,
        inr_snd, hofHom, CategoryTheory.Functor.map_id])

/-- The isomorphism of cones is compatible with the inclusions of the target. -/
@[reassoc]
lemma map_inr_isoOfCochainMap_hom :
    Ψ.map (inr φ) ≫ (isoOfCochainMap Ψ T hofHom hcomp hδ φ).hom = inr (Ψ.map φ) := by
  rw [← Iso.eq_comp_inv]
  exact (inr_desc (Ψ.map φ) (T (inl φ)) _ (by rw [hδ, δ_inl, hofHom, Functor.map_comp])).symm

/-- The projection to the source after the isomorphism of cones is the image of the projection. -/
lemma isoOfCochainMap_hom_f_comp_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (isoOfCochainMap Ψ T hofHom hcomp hδ φ).hom.f p ≫ (fst (Ψ.map φ)).1.v p q hpq =
      (T (fst φ).1).v p q hpq :=
  lift_f_fst_v _ _ _ _ p q hpq

/-- The morphism `cone ψ ⟶ K⟦1⟧` of the triangle of a cone in degree `p`, after a morphism to the
cone. -/
lemma comp_homOf_rightShift_neg_fst_f {E K' L' : CochainComplex D ℤ} (ψ : K' ⟶ L')
    (g : E ⟶ mappingCone ψ) (p q : ℤ) (hpq : p + 1 = q) :
    (g ≫ Cocycle.homOf ((-fst ψ).rightShift 1 0 (zero_add 1))).f p =
      -((g.f p ≫ (fst ψ).1.v p q hpq) ≫ (K'.shiftFunctorObjXIso 1 p q hpq.symm).inv) := by
  rw [HomologicalComplex.comp_f, Cocycle.homOf_f, Cocycle.rightShift_coe,
    Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) q hpq, Cocycle.coe_neg, Cochain.neg_v,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]

/-- The isomorphism `Ψ (triangle φ) ≅ triangle (Ψ φ)` for a functor `Ψ` with a compatible map `T` on
cochains that agrees with the shift on cocycles of degree one. -/
noncomputable def triangleIsoOfCochainMap [Ψ.CommShift ℤ]
    (hshift : ∀ {X Y : CochainComplex B ℤ} (z : Cocycle X Y 1) (p q : ℤ) (hpq : p + 1 = q),
      (Ψ.map (Cocycle.homOf (z.rightShift 1 0 (zero_add 1)))).f p ≫
          ((Ψ.commShiftIso (1 : ℤ)).hom.app Y).f p =
        (T z.1).v p q hpq ≫ ((Ψ.obj Y).shiftFunctorObjXIso 1 p q hpq.symm).inv) :
    Ψ.mapTriangle.obj (triangle φ) ≅ triangle (Ψ.map φ) :=
  Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (isoOfCochainMap Ψ T hofHom hcomp hδ φ)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((map_inr_isoOfCochainMap_hom Ψ T hofHom hcomp hδ φ).trans (Category.id_comp _).symm)
    (by
      refine (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (HomologicalComplex.hom_ext _ _ fun p ↦ ?_))
      refine (hshift (-fst φ) p (p + 1) rfl).trans
        (Eq.trans ?_ (comp_homOf_rightShift_neg_fst_f _ _ p (p + 1) rfl).symm)
      rw [isoOfCochainMap_hom_f_comp_fst_v, Cocycle.coe_neg, map_neg, Cochain.neg_v,
        Preadditive.neg_comp])

end CochainComplex.mappingCone
