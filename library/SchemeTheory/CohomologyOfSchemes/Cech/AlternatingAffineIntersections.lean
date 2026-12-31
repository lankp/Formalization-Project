/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Cech/AlternatingAffineIntersections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AlternatingCechComputesDerivedSections
public import SchemeTheory.CohomologyOfSchemes.AffineCover.Basic
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels

import Preliminaries.Tags.EgaSgaAttribute

/-!
# The alternating Čech complex of an affine covering

Let `V : I → Y.Opens` be a finite open covering of a scheme `Y` whose finite intersections are
affine and let `K` be a complex of quasi-coherent modules.  The total complex of the alternating
Čech complex of `V` with coefficients in `K` computes `RΓ(Y, K)`.

## Main results

* `DCAG.Cech.isIso_alternatingCechToDerivedComparison_of_isAffineOpen`: this statement.
* `DCAG.Cech.isQuasicoherent_homology`: the cohomology of a complex of quasi-coherent modules is
  quasi-coherent.

## References

* [Stacks Project, Tag 08C1](https://stacks.math.columbia.edu/tag/08C1)
* [Stacks Project, Tag 08C2](https://stacks.math.columbia.edu/tag/08C2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.Cech

noncomputable section

variable (Y : Scheme.{u})

/-- The cokernel of a morphism of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_cokernel_of_isQuasicoherent
    {M N : SheafOfModules.{u} Y.ringCatSheaf} (φ : M ⟶ N)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    (cokernel φ).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_cokernel φ hM hN

/-- The kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_kernel_of_isQuasicoherent
    {M N : SheafOfModules.{u} Y.ringCatSheaf} (φ : M ⟶ N)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    (kernel φ).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_kernel φ hM hN

/-- A homology object of a complex of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_homology
    (K : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ)
    (hK : ∀ q : ℤ, (K.X q).IsQuasicoherent) (q : ℤ) :
    (K.homology q).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (K.sc q).homologyIsoCokernelLift.symm <|
    isQuasicoherent_cokernel_of_isQuasicoherent Y
      (kernel.lift (K.sc q).g (K.sc q).f (K.sc q).zero) (hK _)
      (isQuasicoherent_kernel_of_isQuasicoherent Y (K.sc q).g (hK _) (hK _))

/-- Let `V` be a finite open covering of a scheme `Y` whose finite intersections are affine and let
`K` be a complex of quasi-coherent modules.  The morphism from the total complex of the alternating
Čech complex of `V` with coefficients in `K` to `RΓ(Y, K)` is an isomorphism in `D(Ab)`. -/
@[ega "III 1.4.2" "special case"]
theorem isIso_alternatingCechToDerivedComparison_of_isAffineOpen
    {I : Type u} [Finite I] (V : I → Y.Opens) (hV : (⊤ : Y.Opens) = iSup V)
    (hVaff : ∀ (p : ℕ) (s : Fin (p + 1) → I), IsAffineOpen (⨅ k, V (s k)))
    (K : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ)
    (hK : ∀ q : ℤ, (K.X q).IsQuasicoherent) :
    IsIso ((alternatingCechToDerivedComparison _ Y.ringCatSheaf V hV).app K) := by
  have key (M : SheafOfModules.{u} Y.ringCatSheaf) (_ : M.IsQuasicoherent) (W : Y.Opens)
      (hW : W ∈ Y.affineOpens) (p : ℕ) (hp : 0 < p) :
      IsZero (((_root_.SheafOfModules.evaluation Y.ringCatSheaf (op W)).rightDerived p).obj M) :=
    DCAG.Cohomology.CechAffineCover.isZero_rightDerived_evaluation_of_isAffineOpen
      Y M W hW p hp
  exact isIso_alternatingCechToDerivedComparison_of_acyclicBasis _ Y.ringCatSheaf V hV K
    Y.affineOpens Y.isBasis_affineOpens hVaff (fun W hW q ↦ key _ (hK q) W hW)
    (fun W hW q ↦ key _ (isQuasicoherent_cokernel_of_isQuasicoherent Y _ (hK _) (hK _)) W hW)
    (fun W hW q ↦ key _ (isQuasicoherent_homology Y K hK q) W hW)

end

end DCAG.Cech

end
