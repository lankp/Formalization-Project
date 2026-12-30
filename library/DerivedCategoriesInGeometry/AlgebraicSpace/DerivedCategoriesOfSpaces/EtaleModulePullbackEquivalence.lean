/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedLiftTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueing
public import Mathlib.CategoryTheory.Equivalence

/-!
# Pullback of modules along an isomorphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

/-- Étale restriction along an isomorphism of algebraic spaces is an equivalence of the module
categories, with quasi-inverse the restriction along the inverse. -/
def etaleModulePullbackEquivalence {Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y') :
    Modules.{u, u} B S hS Y'.1 Y'.2 ≌ Modules.{u, u} B S hS Y.1 Y.2 :=
  CategoryTheory.Equivalence.mk
    (etaleModulePullback.{u, u} B S hS e.hom (isEtale_of_isIso B S hS e.hom.hom))
    (etaleModulePullback.{u, u} B S hS e.inv (isEtale_of_isIso B S hS e.inv.hom))
    ((etaleModulePullbackIdIso B S hS (isEtale_of_isIso B S hS (𝟙 Y'.1))).symm ≪≫
      etaleModulePullbackCongr B S hS (isEtale_of_isIso B S hS (𝟙 Y'.1))
        (isEtale_of_isIso B S hS (e.inv ≫ e.hom).hom) e.inv_hom_id.symm ≪≫
      (etaleModulePullbackCompIso B S hS e.inv e.hom (isEtale_of_isIso B S hS e.inv.hom)
        (isEtale_of_isIso B S hS e.hom.hom) (isEtale_of_isIso B S hS (e.inv ≫ e.hom).hom)).symm)
    (etaleModulePullbackCompIso B S hS e.hom e.inv (isEtale_of_isIso B S hS e.hom.hom)
        (isEtale_of_isIso B S hS e.inv.hom) (isEtale_of_isIso B S hS (e.hom ≫ e.inv).hom) ≪≫
      etaleModulePullbackCongr B S hS (isEtale_of_isIso B S hS (e.hom ≫ e.inv).hom)
        (isEtale_of_isIso B S hS (𝟙 Y.1)) e.hom_inv_id ≪≫
      etaleModulePullbackIdIso B S hS (isEtale_of_isIso B S hS (𝟙 Y.1)))

end AlgebraicGeometry.Space
