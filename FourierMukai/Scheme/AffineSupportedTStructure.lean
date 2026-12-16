import FourierMukai.ForStacks.RingTheory.Dualizing.DerivedTorsion
import FourierMukai.Scheme.Affine
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedSerreInducedTStructure

/-!
# The standard `t`-structure on `D_{V(I)}(A)`

For a finitely generated ideal `I` of a commutative ring `A`, the full subcategory
`D_{V(I)}(A)` of `D(A)` on the complexes with `I`-power-torsion cohomology is AxiomMath's
`Dualizing.PowerTorsionDerivedCategory A I hI` (Stacks 0A6N).  The standard `t`-structure of
`D(A)` induces one on it, because the standard truncations of an object of `D_{V(I)}(A)` stay in
`D_{V(I)}(A)`: that holds for `D_B(A)` and any weak Serre class `B` (AxiomMath's
`DerivedCategoryB.derivedCategoryB_truncLT_obj` and `derivedCategoryB_truncGE_obj`, Stacks
06UQ), and `I`-power-torsion modules form a Serre class.
-/

@[expose] public section

namespace RelativeFM.Recollement.AssemblyM6

open CategoryTheory CategoryTheory.Triangulated

universe u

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

@[simp] lemma powerTorsionStandardTStructure_le (A : Type u) [CommRing A] (I : Ideal A)
    (hI : I.FG) (X : Dualizing.PowerTorsionDerivedCategory.{u, u} A I hI) (n : ℤ) :
    (powerTorsionStandardTStructure A I hI).le n X = (AffineD.standardTStructure A).le n X.obj :=
  rfl

end
end RelativeFM.Recollement.AssemblyM6

#print axioms RelativeFM.Recollement.AssemblyM6.hasInducedTStructure_derivedPowerTorsionProperty
#print axioms RelativeFM.Recollement.AssemblyM6.powerTorsionStandardTStructure
