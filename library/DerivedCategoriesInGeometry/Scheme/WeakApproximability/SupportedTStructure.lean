/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Category.Grp.Ulift
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext

/-!
# The derived category with supports of a ring: `t`-structure and coreflectivity

For a finitely generated ideal `I` of a commutative ring `A`, the full subcategory
`D_{V(I)}(A)` of `D(A)` on the complexes with `I`-power-torsion cohomology is AxiomMath's
`Dualizing.PowerTorsionDerivedCategory A I hI` (StacksFrontier, Stacks 0A6N).  The standard
`t`-structure of `D(A)` induces one on it, because the standard truncations of an object of
`D_{V(I)}(A)` stay in `D_{V(I)}(A)`: that holds for `D_B(A)` and any weak Serre class `B`
(AxiomMath's `DerivedCategoryB.derivedCategoryB_truncLT_obj` and
`derivedCategoryB_truncGE_obj`, StacksFrontier, Stacks 06UQ), and `I`-power-torsion modules
form a Serre class.

The inclusion of `D_{V(I)}(A)` in `D(A)` is left adjoint to the local cohomology functor
`RΓ_{V(I)}` (AxiomMath's `Dualizing.localCohomologyAdjunction`, StacksFrontier, Stacks 0A6R).  Hence
it is coreflective and preserves the colimits that exist in `D_{V(I)}(A)`.

## Main definitions

* `DCAG.WeakApproximability.Affine.powerTorsionStandardTStructure`: the standard
  `t`-structure of `D_{V(I)}(A)`.

## Main results

* `DCAG.WeakApproximability.Affine.powerTorsionStandardTStructure_le`: its aisles are those
  of `D(A)`.
* `DCAG.WeakApproximability.Affine.exists_supported_triangle_of_h0_epi`: an `H⁰`-epimorphism
  between objects of `D_{V(I)}(A)` in `D^{≤0}` has a cone in `D^{≤-1}`.
* `DCAG.WeakApproximability.Affine.instCoreflectiveιDerivedPowerTorsionProperty`: the
  inclusion of `D_{V(I)}(A)` in `D(A)` is coreflective.
* `DCAG.WeakApproximability.Affine.preservesColimitsOfShape_ι_derivedPowerTorsionProperty`:
  it preserves colimits.

## References

* [Stacks Project, Tag 0A6N](https://stacks.math.columbia.edu/tag/0A6N)
* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
* [Stacks Project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
-/

@[expose] public section

namespace DCAG.WeakApproximability.Affine

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u w v

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The standard `t`-structure of `D(A)` induces a `t`-structure on `D_{V(I)}(A)`. -/
instance instHasInducedTStructureDerivedPowerTorsionProperty
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (Dualizing.derivedPowerTorsionProperty.{u, u} A I hI).HasInducedTStructure
      (DerivedCategory.TStructure.t) := by
  have hB := WeakSerre.isWeakSerre_of_isWeakSerreClass (Dualizing.powerTorsionModuleProperty A I hI)
  refine ObjectProperty.HasInducedTStructure.mk' fun X hX n ↦ ?_
  rw [Dualizing.derivedPowerTorsionProperty_eq_derivedCategoryB] at hX ⊢
  exact ⟨DerivedCategoryB.derivedCategoryB_truncLT_obj _ hB (n + 1) X hX,
    DerivedCategoryB.derivedCategoryB_truncGE_obj _ hB n X hX⟩

/-- The standard `t`-structure on `D_{V(I)}(A)`, induced by that of `D(A)`. -/
def powerTorsionStandardTStructure (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    TStructure (Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI) :=
  (Dualizing.derivedPowerTorsionProperty A I hI).tStructure (DerivedCategory.TStructure.t)

/-- An object of `D_{V(I)}(A)` lies in `D^{≤n}` exactly when it does in `D(A)`. -/
@[simp] lemma powerTorsionStandardTStructure_le (A : Type u) [CommRing A] (I : Ideal A)
    (hI : I.FG) (X : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI) (n : ℤ) :
    (powerTorsionStandardTStructure A I hI).le n X = (DerivedCategory.TStructure.t).le n X.obj :=
  rfl

/-- An object of `D_{V(I)}(A)` lies in `D^{≥n}` exactly when it does in `D(A)`. -/
@[simp] lemma powerTorsionStandardTStructure_ge (A : Type u) [CommRing A] (I : Ideal A)
    (hI : I.FG) (X : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI) (n : ℤ) :
    (powerTorsionStandardTStructure A I hI).ge n X = (DerivedCategory.TStructure.t).ge n X.obj :=
  rfl

/-- An object of `D_{V(I)}(A)` lies in `D^{≤n}` exactly when its cohomology vanishes in the degrees
above `n`. -/
lemma powerTorsionStandardTStructure_le_iff_isLE {A : Type u} [CommRing A] {I : Ideal A}
    {hI : I.FG} {X : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI} {n : ℤ} :
    (powerTorsionStandardTStructure A I hI).le n X ↔ X.obj.IsLE n :=
  DerivedCategory.TStructure.t.le_iff_isLE _ _

/-- A morphism `E ⟶ F` of `D_{V(I)}(A)` between objects of `D^{≤0}` that is an epimorphism on `H⁰`
has a cone in `D^{≤-1}` (AxiomMath's
`DCAG.PseudoCoherence.cone_isLE_of_homology_iso_and_epi`, StacksFrontier). -/
theorem exists_supported_triangle_of_h0_epi {A : Type u} [CommRing A] {I : Ideal A} {hI : I.FG}
    {E F : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI} (f : E ⟶ F)
    (hE : (powerTorsionStandardTStructure A I hI).le 0 E)
    (hF : (powerTorsionStandardTStructure A I hI).le 0 F)
    (hf : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      ((Dualizing.derivedPowerTorsionProperty A I hI).ι.map f))) :
    ∃ (D : Dualizing.PowerTorsionDerivedCategory A I hI) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (Dualizing.PowerTorsionDerivedCategory A I hI) ∧
        (powerTorsionStandardTStructure A I hI).le (-1) D := by
  obtain ⟨D, g, h, hT⟩ := distinguished_cocone_triangle f
  have hE' : E.obj.IsLE 0 := powerTorsionStandardTStructure_le_iff_isLE.1 hE
  have hF' : F.obj.IsLE 0 := powerTorsionStandardTStructure_le_iff_isLE.1 hF
  refine ⟨D, g, h, hT, powerTorsionStandardTStructure_le_iff_isLE.2 ?_⟩
  refine DCAG.PseudoCoherence.cone_isLE_of_homology_iso_and_epi
    ((Dualizing.derivedPowerTorsionProperty A I hI).ι.mapTriangle.obj (Triangle.mk f g h)) hT 0
    (fun i hi ↦ ?_) hf
  exact ⟨0, (DerivedCategory.isZero_of_isLE E.obj 0 i hi).eq_of_src _ _,
    (DerivedCategory.isZero_of_isLE F.obj 0 i hi).eq_of_src _ _⟩

/-- The inclusion of `D_{V(I)}(A)` into `D(A)` is coreflective: its right adjoint is AxiomMath's
local cohomology functor `RΓ_{V(I)}` (Stacks 0A6Q). -/
instance instCoreflectiveιDerivedPowerTorsionProperty (A : Type u) [CommRing A]
    (I : Ideal A) (hI : I.FG) :
    Coreflective (Dualizing.derivedPowerTorsionProperty.{u, u} A I hI).ι where
  R := Dualizing.localCohomologyFunctor A I hI
  adj := Dualizing.localCohomologyAdjunction A I hI

/-- The inclusion of `D_{V(I)}(A)` into `D(A)` preserves every colimit, since it is a left
adjoint. -/
theorem preservesColimitsOfShape_ι_derivedPowerTorsionProperty
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) (J : Type w) [Category.{v} J] :
    PreservesColimitsOfShape J (Dualizing.derivedPowerTorsionProperty.{u, u} A I hI).ι :=
  (Dualizing.localCohomologyAdjunction A I hI).leftAdjoint_preservesColimits
    |>.preservesColimitsOfShape

end

end DCAG.WeakApproximability.Affine
