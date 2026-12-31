/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/PseudoCoherentNakayama.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived extension of scalars preserves pseudo-coherent complexes

## Main results

* `DCAG.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj`: for a ring homomorphism
  `R ⟶ B` the functor `- ⊗ᴸ_R B` maps pseudo-coherent objects of `D(R)` to pseudo-coherent objects
  of `D(B)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CochainComplex.DerivedExtensionScalars
open scoped ZeroObject TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace DCAG.PseudoCoherence

/-- Extension of scalars is a left adjoint. -/
private theorem isLeftAdjoint_extendScalars {R : Type u} {B : Type w} [CommRing R] [CommRing B]
    (φ : R →+* B) : (ModuleCat.extendScalars.{u, w, max v u w} φ).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{max v u w, u, w} φ).isLeftAdjoint

/-- Derived extension of scalars is computed by bounded above complexes of free modules. -/
private theorem isIso_comparison_app_of_free {R : Type u} {B : Type w} [CommRing R] [CommRing B]
    {φ : R →+* B} (D : TotalDerivedExtensionScalars.{u, v, w} φ)
    (P : CochainComplex (ModuleCat.{max v u w} R) ℤ) (n : ℤ) [P.IsStrictlyLE n]
    (hP : ∀ i, Module.Free R (P.X i)) : IsIso (D.comparison.app P) :=
  have (i : ℤ) : Projective (P.X i) := have := hP i; inferInstance
  D.comparison_isIso_of_projective P n

/-- Derived extension of scalars along a ring homomorphism maps pseudo-coherent objects to
pseudo-coherent objects. -/
theorem isPseudoCoherent_totalDerivedExtensionScalars_obj
    {R : Type u} {B : Type w} [CommRing R] [CommRing B] {φ : R →+* B}
    (D : TotalDerivedExtensionScalars.{u, v, w} φ)
    {K : DerivedCategory (ModuleCat.{max v u w} R)} (hK : IsPseudoCoherent K) :
    IsPseudoCoherent (D.functor.obj K) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hK
  obtain ⟨b, hb⟩ := hE.upperBound
  have := isIso_comparison_app_of_free D E b fun i ↦ (hE.finiteFree i).2
  have := isLeftAdjoint_extendScalars.{u, v, w} φ
  let F := ModuleCat.extendScalars.{u, w, max v u w} φ
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E, ⟨⟨b, ?_⟩, fun i ↦ ?_⟩,
    ⟨(asIso (D.comparison.app E)).symm ≪≫ D.functor.mapIso e⟩⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact F.map_isZero (E.isZero_of_isStrictlyLE b i hi)
  · have := (hE.finiteFree i).1
    have := (hE.finiteFree i).2
    let : Algebra R B := φ.toAlgebra
    constructor
    · change Module.Finite B (TensorProduct R B (E.X i))
      infer_instance
    · change Module.Free B (TensorProduct R B (E.X i))
      infer_instance

end DCAG.PseudoCoherence
