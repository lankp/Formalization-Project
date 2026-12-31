/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SpaltensteinCriterion/
QuasicoherentTruncationConvergence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TruncationTower
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
public import Preliminaries.CohomologyOfSheaves.ToRingedSite

/-!
# Complexes with quasi-coherent cohomology as derived limits of truncations

Let `E` be a complex of modules on a scheme with quasi-coherent cohomology.  Then `E` is the derived
limit of its truncations `τ_{≥ -n} E`, since the cohomology of quasi-coherent modules on affine
opens vanishes.

## Main results

* `isIso_to_isDerivedLimit_truncGETower`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 08D3
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
  TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.HypercohomologyEdge.evaluation_additive

variable (X : Scheme.{u})

/-- Serre vanishing, in the module-valued form. The positive-degree right derived functors
of sections over an affine open, as modules over the functions on that open, vanish on a
quasi-coherent `𝒪_X`-module ([Stacks, Tag 01XB]). -/
alias isZero_evaluationRightDerived_of_isAffineOpen :=
  isZero_rightDerived_evaluation_of_isAffineOpen

/-- Let `E` be a complex on a scheme with quasi-coherent cohomology, `L` a derived limit of the
truncations `τ_{≥ -n} E`, and `c : E ⟶ L` compatible with the maps to the truncations.  Then `c` is
an isomorphism. -/
@[stacks 08D3]
theorem isIso_to_isDerivedLimit_truncGETower
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent)
    [HasProduct fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} X.ringCatSheaf) E).obj ⟨n⟩]
    (L : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) (c : E ⟶ L)
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} X.ringCatSheaf) E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} X.ringCatSheaf) E).obj ⟨n⟩) ⟶
      L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk p (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
          (SheafOfModules.{u} X.ringCatSheaf) E).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
            (SheafOfModules.{u} X.ringCatSheaf) E).obj ⟨n⟩) (n + 1) ≫
            (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} X.ringCatSheaf) E).map
              (homOfLE (Nat.le_succ n)).op) δ ∈
      distTriang (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)))
    (hc : ∀ n : ℕ, c ≫ p ≫ Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
        (SheafOfModules.{u} X.ringCatSheaf) E).obj ⟨n⟩) n =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c :=
  DCAG.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic
    X.ringCatSheaf E (fun U ↦ U ∈ X.affineOpens)
    (TopologicalSpace.Opens.IsBasis.hasEnoughObjects X.isBasis_affineOpens)
    (fun V hV r hr q ↦
      have : ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} X.ringCatSheaf) q).obj E).IsQuasicoherent := hE q
      isZero_evaluationRightDerived_of_isAffineOpen X _ V hV r hr)
    L c p δ hL hc

end AlgebraicGeometry
