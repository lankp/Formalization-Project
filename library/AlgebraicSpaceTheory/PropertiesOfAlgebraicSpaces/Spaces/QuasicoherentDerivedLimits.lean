/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOnSites.DerivedLimit.InverseLimitOfAcyclicTower
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceAcyclicCover
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# An object with quasi-coherent cohomology is the derived limit of its truncations

## Main results

* `AlgebraicGeometry.Space.isIso_of_isDerivedLimit_truncGETower_of_hasEnoughObjects`: for an object
  `E` of `D(𝒪_X)` with quasi-coherent cohomology the map from `E` to a derived limit of the
  truncations `τ_{≥ -n} E` is an isomorphism, if affine charts cover every chart and have no higher
  cohomology with quasi-coherent coefficients.

## References

* [Stacks Project, Tag 08F6](https://stacks.math.columbia.edu/tag/08F6)
* [Stacks Project, Tag 0D6P](https://stacks.math.columbia.edu/tag/0D6P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u m g

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- Let `E` be an object of `D(𝒪_X)` with quasi-coherent cohomology sheaves. If every étale chart
has a covering by affine charts and quasi-coherent modules have no higher cohomology on affine
charts, then the map from `E` to a derived limit of the truncations `τ_{≥ -n} E` is an
isomorphism. -/
theorem isIso_of_isDerivedLimit_truncGETower_of_hasEnoughObjects
    [EnoughInjectives (Modules.{u, m} B S hS F hF)]
    (E : DerivedCategory (Modules.{u, m} B S hS F hF))
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, m} B S hS F hF) q).obj E).IsQuasicoherentOnSite)
    (hcover : (smallEtaleRingedSite B S hS F hF).J.HasEnoughObjects
      (IsAffineChart B S hS F))
    (hvanish : ∀ U : SmallEtale B S hS F, IsAffineChart B S hS F U →
      ∀ M : Modules.{u, m} B S hS F hF, M.IsQuasicoherentOnSite → ∀ p : ℕ, 0 < p →
        IsZero (((SheafOfModules.evaluation.{m}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
          (op U)).rightDerived p).obj M))
    [HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩]
    (L : DerivedCategory (Modules.{u, m} B S hS F hF))
    (c : E ⟶ L)
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk p (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
        (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
          (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) (n + 1) ≫
          (DCAG.DerivedLimit.truncGETower
            (Modules.{u, m} B S hS F hF) E).map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory (Modules.{u, m} B S hS F hF)))
    (hc : ∀ n : ℕ, c ≫ p ≫ Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c :=
  DCAG.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O) E
    (IsAffineChart B S hS F) hcover
    (fun V hV r hr i ↦ hvanish V hV _ (hE i) r hr)
    L c p δ hL hc

end AlgebraicGeometry.Space
