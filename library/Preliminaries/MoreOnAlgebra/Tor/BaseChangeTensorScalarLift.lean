/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeTensorScalarLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence

/-!
# The components of the comparison of restriction of scalars with a tensor product

On a direct summand of the total tensor product, the isomorphism
`CochainComplex.DerivedTensor.restrictScalarsTensorComplexIso` is the isomorphism of the two
modules. It is a case of a formula for an additive functor applied to a total complex.

## Main results

* `HomologicalComplex₂.TotalMap.ιTotal_mapIso_trans_totalIso_hom`: the formula for total complexes.
* `CochainComplex.DerivedTensor.ι_restrictScalarsTensorComplexIso_hom`: the case of the tensor
  product.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.Tor (moduleTensorBifunctor)
open scoped TensorProduct ChangeOfRings

universe u v

namespace HomologicalComplex₂.TotalMap

/-- The degree-`n` component of `totalIso` is `totalMapf`. -/
theorem totalIso_hom_f
    {C : Type*} {D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
    (G : C ⥤ D) [G.Additive] (B : HomologicalComplex₂ C c₁ c₂) [B.HasTotal c₁₂]
    [(mapBicomplex G B).HasTotal c₁₂]
    [∀ n : I₁₂, Limits.PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G] (n : I₁₂) :
    (totalIso (c₁₂ := c₁₂) G B).hom.f n =
      totalMapf G B n := rfl

/-- On the summand of bidegree `(i₁, i₂)`, the isomorphism of total complexes that `iso` and
`totalIso` give is `iso` followed by the image of the inclusion. -/
theorem ιTotal_mapIso_trans_totalIso_hom
    {C : Type*} {D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
    (G : C ⥤ D) [G.Additive] {A : HomologicalComplex₂ D c₁ c₂} {B : HomologicalComplex₂ C c₁ c₂}
    [A.HasTotal c₁₂] [B.HasTotal c₁₂]
    [(mapBicomplex G B).HasTotal c₁₂]
    [∀ n : I₁₂, Limits.PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G]
    (iso : A ≅ mapBicomplex G B)
    (i₁ : I₁) (i₂ : I₂) (n : I₁₂) (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n) :
    A.ιTotal c₁₂ i₁ i₂ n h ≫
        (HomologicalComplex₂.total.mapIso iso c₁₂ ≪≫
          totalIso G B).hom.f n =
      (iso.hom.f i₁).f i₂ ≫ G.map (B.ιTotal c₁₂ i₁ i₂ n h) := by
  rw [Iso.trans_hom, HomologicalComplex.comp_f, ← Category.assoc,
    HomologicalComplex₂.total.mapIso_hom, HomologicalComplex₂.ιTotal_map, Category.assoc,
    totalIso_hom_f, ι_totalMapf]

end HomologicalComplex₂.TotalMap

namespace CochainComplex.DerivedTensor

/-- On the summand of bidegree `(p, q)`, `restrictScalarsTensorComplexIso` is
`restrictScalarsTensorIso` followed by the restriction of the inclusion. -/
theorem ι_restrictScalarsTensorComplexIso_hom
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (e : R ≃+* S)
    (K L : CochainComplex (ModuleCat.{max u v} S) ℤ) (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιMapBifunctor
          (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj K)
          (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj L)
          (moduleTensorBifunctor.{u, v} R) (ComplexShape.up ℤ) p q n h ≫
        (restrictScalarsTensorComplexIso e K L).hom.f n =
      (restrictScalarsTensorIso e (K.X p) (L.X q)).hom ≫
        (ModuleCat.restrictScalars e.toRingHom).map
          (HomologicalComplex.ιMapBifunctor K L (moduleTensorBifunctor.{v, u} S)
            (ComplexShape.up ℤ) p q n h) :=
  HomologicalComplex₂.TotalMap.ιTotal_mapIso_trans_totalIso_hom
    (ModuleCat.restrictScalars e.toRingHom)
    (restrictScalarsTensorBicomplexIso e K L) p q n h

end CochainComplex.DerivedTensor
