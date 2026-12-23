/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.Dualizing.DerivedTorsion
import FourierMukai.Scheme.Affine
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedSerreInducedTStructure

/-!
# The standard `t`-structure on `D_{V(I)}(A)`

For a finitely generated ideal `I` of a commutative ring `A`, the full subcategory
`D_{V(I)}(A)` of `D(A)` on the complexes with `I`-power-torsion cohomology is AxiomMath's
`Dualizing.PowerTorsionDerivedCategory A I hI` (StacksFrontier, Stacks 0A6N).  The standard
`t`-structure of `D(A)` induces one on it, because the standard truncations of an object of
`D_{V(I)}(A)` stay in `D_{V(I)}(A)`: that holds for `D_B(A)` and any weak Serre class `B`
(AxiomMath's `DerivedCategoryB.derivedCategoryB_truncLT_obj` and
`derivedCategoryB_truncGE_obj`, StacksFrontier, Stacks 06UQ), and `I`-power-torsion modules
form a Serre class.

The file also contains the triangle lemmas on the standard `t`-structure of `D(A)` that the
approximation of supported objects uses: the cone of a map between objects of `D^{≤0}` that is
an epimorphism on `H⁰` lies in `D^{≤-1}`.

## Main definitions

* `RelativeWeakApprox.Affine.powerTorsionStandardTStructure`: the standard `t`-structure of
  `D_{V(I)}(A)`.

## Main results

* `RelativeWeakApprox.Affine.powerTorsionStandardTStructure_le`: its aisles are those of `D(A)`.
* `RelativeWeakApprox.Affine.cone_mem_standard_le_neg_one_of_epi`: the cone of an `H⁰`-epimorphism
  between objects of `D^{≤0}` lies in `D^{≤-1}`.
* `RelativeWeakApprox.Affine.exists_supported_triangle_of_h0_epi`: the supported form.
-/

@[expose] public section

namespace RelativeWeakApprox.Affine

open RelativeFM
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u v

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The standard `t`-structure of `D(A)` induces a `t`-structure on `D_{V(I)}(A)`. -/
instance hasInducedTStructure_derivedPowerTorsionProperty
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (Dualizing.derivedPowerTorsionProperty.{u, u} A I hI).HasInducedTStructure
      (AffineD.standardTStructure A) := by
  have hB := WeakSerre.isWeakSerre_of_isWeakSerreClass (Dualizing.powerTorsionModuleProperty A I hI)
  refine ObjectProperty.HasInducedTStructure.mk' fun X hX n ↦ ?_
  rw [Dualizing.derivedPowerTorsionProperty_eq_derivedCategoryB] at hX ⊢
  exact ⟨DerivedCategoryB.derivedCategoryB_truncLT_obj _ hB (n + 1) X hX,
    DerivedCategoryB.derivedCategoryB_truncGE_obj _ hB n X hX⟩

/-- The standard `t`-structure on `D_{V(I)}(A)`, induced by that of `D(A)`. -/
def powerTorsionStandardTStructure (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    TStructure (Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI) :=
  (Dualizing.derivedPowerTorsionProperty A I hI).tStructure (AffineD.standardTStructure A)

/-- An object of `D_{V(I)}(A)` lies in `D^{≤n}` exactly when it does in `D(A)`. -/
@[simp] lemma powerTorsionStandardTStructure_le (A : Type u) [CommRing A] (I : Ideal A)
    (hI : I.FG) (X : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI) (n : ℤ) :
    (powerTorsionStandardTStructure A I hI).le n X = (AffineD.standardTStructure A).le n X.obj :=
  rfl

/-- A cone of a morphism `E ⟶ F` of `D(A)` between objects of `D^{≤0}` that is an epimorphism on
`H⁰` lies in `D^{≤-1}` ([Nee24, Lemma 7.6]). -/
lemma cone_mem_standard_le_neg_one_of_epi {A : Type u} [CommRing A]
    (T : Triangle (AffineD A)) (hT : T ∈ distTriang (AffineD A))
    (hE : (AffineD.standardTStructure A).le 0 T.obj₁)
    (hF : (AffineD.standardTStructure A).le 0 T.obj₂)
    [Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map T.mor₁)] :
    (AffineD.standardTStructure A).le (-1) T.obj₃ := by
  change DerivedCategory.TStructure.t.le (-1) T.obj₃
  let _ : T.obj₁.IsLE 0 :=
    (DerivedCategory.TStructure.t.le_iff_isLE T.obj₁ 0).mp hE
  let _ : T.obj₂.IsLE 0 :=
    (DerivedCategory.TStructure.t.le_iff_isLE T.obj₂ 0).mp hF
  rw [DerivedCategory.TStructure.t.le_iff_isLE]
  let _ : T.obj₃.IsLE (-1) := (DerivedCategory.isLE_iff T.obj₃ (-1)).mpr (by
    intro i hi
    have hi0 : 0 ≤ i := by omega
    have hg : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂ = 0 := by
      by_cases hi' : i = 0
      · subst i
        exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).mp
          inferInstance
      · exact (DerivedCategory.isZero_of_isLE T.obj₂ 0 i (by omega)).eq_of_src _ _
    have hd : DerivedCategory.HomologySequence.δ T i (i + 1) (by omega) = 0 :=
      (DerivedCategory.isZero_of_isLE T.obj₁ 0 (i + 1) (by omega)).eq_of_tgt _ _
    let _ : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map T.mor₂) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1)
        (by omega)).mpr hd
    let _ : Epi (0 : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂ ⟶
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃) := hg ▸ inferInstance
    exact IsZero.of_epi_zero
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₂)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj T.obj₃))
  infer_instance

/-- A morphism `E ⟶ F` of `D_{V(I)}(A)` between objects of `D^{≤0}` that is an epimorphism on `H⁰`
has a cone in `D^{≤-1}`. -/
theorem exists_supported_triangle_of_h0_epi {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG)
    {E F : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI} (f : E ⟶ F)
    (hE : (powerTorsionStandardTStructure A I hI).le 0 E)
    (hF : (powerTorsionStandardTStructure A I hI).le 0 F)
    [Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      ((Dualizing.derivedPowerTorsionProperty A I hI).ι.map f))] :
    ∃ (D : Dualizing.PowerTorsionDerivedCategory A I hI) (g : F ⟶ D)
      (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (Dualizing.PowerTorsionDerivedCategory A I hI) ∧
        (powerTorsionStandardTStructure A I hI).le (-1) D := by
  obtain ⟨D, g, h, hT⟩ := distinguished_cocone_triangle f
  refine ⟨D, g, h, hT, ?_⟩
  change (AffineD.standardTStructure A).le (-1) D.obj
  let _ : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      ((((Dualizing.derivedPowerTorsionProperty A I hI).ι).mapTriangle.obj
        (Triangle.mk f g h)).mor₁)) := by
    change Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      ((Dualizing.derivedPowerTorsionProperty A I hI).ι.map f))
    infer_instance
  exact cone_mem_standard_le_neg_one_of_epi
    ((Dualizing.derivedPowerTorsionProperty A I hI).ι.mapTriangle.obj (Triangle.mk f g h)) hT hE hF

/-- A map out of the second object of a distinguished triangle whose composite with the first map
vanishes factors through the third object (Mathlib's `Triangle.yoneda_exact₂`). -/
lemma exists_factor_through_triangle_obj₃ {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T : Triangle C) (hT : T ∈ distTriang C) {W : C} (α : T.obj₂ ⟶ W)
    (hα : T.mor₁ ≫ α = 0) :
    ∃ β : T.obj₃ ⟶ W, T.mor₂ ≫ β = α := by
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ T hT α hα
  exact ⟨β, hβ.symm⟩

end

end RelativeWeakApprox.Affine
