/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/StalkEquivalence/FieldFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Valuation.ValuationRing
import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic

/-!
# The residue field of the spectrum of a field
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace AlgebraicGeometry
attribute [local instance] GeometricPoint.residueFieldAlgebra

/-- For a field `K`, the morphism from the spectrum of the residue field at the point of `Spec K` to
`Spec K` is an isomorphism. -/
theorem isIso_fromSpecResidueField_of_field (K : Type u) [Field K]
    (x : Spec (CommRingCat.of K)) :
    IsIso ((Spec (CommRingCat.of K)).fromSpecResidueField x) := by
  obtain rfl : x = (𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base
      (IsLocalRing.closedPoint K) := Subsingleton.elim _ _
  set h := (Spec (CommRingCat.of K)).descResidueField
    (Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of K))))
  have key : Spec.map h ≫ (Spec (CommRingCat.of K)).fromSpecResidueField _ = 𝟙 _ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K
      (Spec (CommRingCat.of K)) (𝟙 _)
  set ι := (Spec (CommRingCat.of K)).fromSpecResidueField
    ((𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base (IsLocalRing.closedPoint K))
  set ψ := Spec.preimage ι
  have key3 : ψ ≫ h = 𝟙 _ :=
    Spec.map_inj.mp (by rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]; exact key)
  have hcomp : ∀ a : K, h.hom (ψ.hom a) = a := fun a ↦
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K ↦ f.hom a) key3
  have hIso : IsIso h := (ConcreteCategory.isIso_iff_bijective h).mpr
    ⟨h.hom.injective, fun a ↦ ⟨ψ.hom a, hcomp a⟩⟩
  have : IsIso (Spec.map h) := inferInstance
  have : IsIso (Spec.map h ≫ ι) := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left (Spec.map h) ι

end AlgebraicGeometry
