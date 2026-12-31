/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorReductionMachinery/
LeftFactorTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules; mapping cones by `MappingConeOfCochainMap`; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.MappingConeOfCochainMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The left-factor functor is triangulated

The functor `Tot(F(G, -))` takes the triangle of a mapping cone to one, so the functor of homotopy
categories that it gives is triangulated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]

variable [HasBinaryBiproducts (SheafOfModules (ringSheaf R))]

namespace Reduction

attribute [local implicit_reducible] Functor.map₂HomologicalComplex

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [Preadditive D]
  [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `Ψcoch` agrees with the shift on cocycles of degree one. -/
lemma Ψcoch_v_comp_shiftFunctorObjXIso_inv
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) {X Y : CochainComplex B ℤ}
    (z : CochainComplex.HomComplex.Cocycle X Y 1) (a a' : ℤ) (h : a + 1 = a') :
    letI Ψ := (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj G
    (Ψ.map (CochainComplex.HomComplex.Cocycle.homOf (z.rightShift 1 0 (zero_add 1)))).f a ≫
        ((Ψ.commShiftIso (1 : ℤ)).hom.app Y).f a =
      (Ψcoch F G z.1).v a a' h ≫
        (CochainComplex.shiftFunctorObjXIso (Ψ.obj Y) 1 a a' h.symm).inv := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  have hpq' : p + q = a := hpq
  rw [← Category.assoc, ← Category.assoc, Ψcoch_v F G _ a a' h p q hpq',
    Functor.map₂HomologicalComplex_obj_map, HomologicalComplex.ι_mapBifunctorMap,
    Functor.commShiftIso_map₂CochainComplex_hom_app]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, Category.assoc]
  rw [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f G Y F 1 p q a hpq' (q + 1) a' rfl h.symm,
    CochainComplex.HomComplex.Cocycle.homOf_f, CochainComplex.HomComplex.Cocycle.rightShift_coe,
    CochainComplex.HomComplex.Cochain.rightShift_v _ 1 0 (zero_add 1) q q (add_zero q) (q + 1) rfl,
    Functor.map_comp, Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, mul_comm p 1]
  exact Linear.comp_units_smul ..

/-- The isomorphism of the image under `Tot(F(G, -))` of the mapping cone of `φ` with the mapping
cone of the image of `φ`. -/
noncomputable def bifunctorMappingConeIso
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {K L : CochainComplex B ℤ} (φ : K ⟶ L) :
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G).obj (CochainComplex.mappingCone φ) ≅
      CochainComplex.mappingCone
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj G).map φ) :=
  CochainComplex.mappingCone.isoOfCochainMap _ (.mk' (Ψcoch F G) (Ψcoch_add F G))
    (Ψcoch_ofHom F G) (Ψcoch_comp F G) (Ψcoch_δ F G) φ

/-- The isomorphism of the image under `Tot(F(G, -))` of the triangle of the mapping cone of `φ`
with the triangle of the mapping cone of the image of `φ`. -/
noncomputable def bifunctorMapTriangleIso
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {K L : CochainComplex B ℤ} (φ : K ⟶ L) :
    letI := map₂HomologicalComplex_obj_additive F G
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G).mapTriangle.obj (CochainComplex.mappingCone.triangle φ) ≅
      CochainComplex.mappingCone.triangle
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj G).map φ) :=
  letI := map₂HomologicalComplex_obj_additive F G
  CochainComplex.mappingCone.triangleIsoOfCochainMap _ (.mk' (Ψcoch F G) (Ψcoch_add F G))
    (Ψcoch_ofHom F G) (Ψcoch_comp F G) (Ψcoch_δ F G) φ
    (Ψcoch_v_comp_shiftFunctorObjXIso_inv F G)

/-- The isomorphism of the image under `bifunctorPhi F G` of the triangle of the mapping cone of `φ`
with the triangle of the mapping cone of the image of `φ`, in the homotopy category. -/
noncomputable def bifunctorPhiMapTrianglehIso
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {K L : CochainComplex B ℤ} (φ : K ⟶ L) :
    letI := bifunctorXi F G;
    (bifunctorPhi F G).mapTriangle.obj (CochainComplex.mappingCone.triangleh φ) ≅
      CochainComplex.mappingCone.triangleh
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj G).map φ) := by
  letI := bifunctorXi F G
  letI := map₂HomologicalComplex_obj_additive F G
  letI Ψ := (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G
  haveI : NatTrans.CommShift (bifunctorPhiFactors F G).hom ℤ :=
    Quotient.liftCommShift_compatibility _ _ _ _
  exact
    ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).mapTriangleCompIso
          (bifunctorPhi F G)).symm.app
        (CochainComplex.mappingCone.triangle φ) ≪≫
      (Functor.mapTriangleIso (bifunctorPhiFactors F G)).app
          (CochainComplex.mappingCone.triangle φ) ≪≫
        (Ψ.mapTriangleCompIso (HomotopyCategory.quotient D (ComplexShape.up ℤ))).app
            (CochainComplex.mappingCone.triangle φ) ≪≫
          (HomotopyCategory.quotient D (ComplexShape.up ℤ)).mapTriangle.mapIso
            (bifunctorMapTriangleIso F G φ)

omit [HasZeroObject A] [HasBinaryBiproducts A] in
/-- The functor `K(B) ⥤ K(D)` given by `Tot(F(G, -))` is triangulated [Stacks, Tag 0G6E]. -/
@[sga "4 XVII 1.1.7" "partial", sga "4½ Etat_0 1.3.3" "partial"]
theorem bifunctorPhi_isTriangulated
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) :
    letI := bifunctorXi F G; (bifunctorPhi F G).IsTriangulated := by
  let := bifunctorXi F G
  apply Functor.IsTriangulated.mk
  rintro T ⟨K, L, φ, ⟨e⟩⟩
  exact ⟨_, _, _, ⟨(bifunctorPhi F G).mapTriangle.mapIso e ≪≫
    bifunctorPhiMapTrianglehIso F G φ⟩⟩

end Reduction

end DCAG.SheafOfModules.Tensor

end
