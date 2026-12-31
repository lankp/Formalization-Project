/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TotalDirectImage/TruncationTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.AcyclicObject
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing

/-!
# A complex with quasi-coherent cohomology is the derived limit of its truncations

Let `X` be a scheme and `E` an object of `D(𝒪_X)` with quasi-coherent cohomology sheaves. The
canonical map from `E` to a derived limit of the truncations `τ_{≥ -n} E` is an isomorphism
[Stacks, Tag 08D3].

## Main results

* `TopologicalSpace.Opens.hasEnoughObjects_of_isBasis`: a basis of opens covers every object of the
  site of opens.
* `AlgebraicGeometry.isZero_rightDerived_evaluation_of_isAffineOpen`: the higher derived functors of
  sections over an affine open vanish on quasi-coherent modules, as modules over the sections of
  `𝒪_X`.
* `AlgebraicGeometry.isIso_of_isDerivedLimit_truncGETower_of_hasEnoughObjects`: the canonical map is
  an isomorphism.
* `AlgebraicGeometry.exists_isDerivedLimit_truncGETower_of_isQuasicoherent`: `E` is a derived limit
  of its truncations.

## References

* [Stacks Project, Tag 08D3](https://stacks.math.columbia.edu/tag/08D3)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard

namespace TopologicalSpace.Opens

/-- If `B` is a basis of the opens of a space `T`, then every open of `T` is covered by members of
`B`. -/
theorem hasEnoughObjects_of_isBasis {T : Type u} [TopologicalSpace T] {B : Set (Opens T)}
    (hB : Opens.IsBasis B) :
    (Opens.grothendieckTopology T).HasEnoughObjects (· ∈ B) := by
  intro U
  refine ⟨{V : Opens T // V ∈ B ∧ V ≤ U}, fun i ↦ i.1, fun i ↦ homOfLE i.2.2, ?_,
    fun i ↦ i.2.1⟩
  refine (Opens.mem_grothendieckTopology T).2 fun x hx ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp hB) hx
  exact ⟨V, homOfLE hVU, (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨V, hV, hVU⟩, 𝟙 V, by simp⟩, hxV⟩

end TopologicalSpace.Opens

namespace AlgebraicGeometry

/-- The higher right derived functors of sections over an affine open, as modules over the sections
of the structure sheaf, vanish on a quasi-coherent module. -/
theorem isZero_rightDerived_evaluation_of_isAffineOpen (X : Scheme.{u}) (F : X.Modules)
    [F.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) (p : ℕ) (hp : 0 < p) :
    IsZero (((SheafOfModules.evaluation X.ringCatSheaf (op U)).rightDerived p).obj F) :=
  ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.subsingleton_of_isZero
    (IsZero.of_iso (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F U hU p hp)
      ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
        X.ringCatSheaf U p).app F)))

variable (X : Scheme.{u})

/-- If `E` has quasi-coherent cohomology sheaves, these are acyclic for sections over an affine
open. -/
theorem isZero_rightDerived_evaluation_homologyFunctor_of_isAffineOpen
    (E : DerivedCategory X.Modules)
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor X.Modules q).obj E).IsQuasicoherent)
    (U : X.Opens) (hU : U ∈ X.affineOpens) (p : ℕ) (hp : 0 < p) (q : ℤ) :
    IsZero (((SheafOfModules.evaluation X.ringCatSheaf (op U)).rightDerived p).obj
      ((DerivedCategory.homologyFunctor X.Modules q).obj E)) :=
  have := hE q
  isZero_rightDerived_evaluation_of_isAffineOpen X _ U hU p hp

/-- Let `E` be an object of `D(𝒪_X)` with quasi-coherent cohomology sheaves and `L` a derived limit
of the truncations `τ_{≥ -n} E`, given by a triangle on `p : L ⟶ ∏ τ_{≥ -n} E`. A map `c : E ⟶ L`
that lifts the truncation maps is an isomorphism. -/
@[stacks 08D3]
theorem isIso_of_isDerivedLimit_truncGETower_of_hasEnoughObjects
    (E : DerivedCategory X.Modules)
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor X.Modules q).obj E).IsQuasicoherent)
    [HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower X.Modules E).obj ⟨n⟩]
    (L : DerivedCategory X.Modules) (c : E ⟶ L)
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower X.Modules E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower X.Modules E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk p (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower X.Modules E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower X.Modules E).obj ⟨n⟩) (n + 1) ≫
          (DCAG.DerivedLimit.truncGETower X.Modules E).map
            (homOfLE (Nat.le_succ n)).op) δ ∈ distTriang (DerivedCategory X.Modules))
    (hc : ∀ n : ℕ, c ≫ p ≫
      Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower X.Modules E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c := by
  have := DCAG.Cohomology.HypercohomologyEdge.hasProduct_truncGETower X.ringCatSheaf E
  exact DCAG.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic
    X.ringCatSheaf E (· ∈ X.affineOpens)
    X.isBasis_affineOpens.hasEnoughObjects
    (isZero_rightDerived_evaluation_homologyFunctor_of_isAffineOpen X E hE)
    L c p δ hL hc

/-- An object of `D(𝒪_X)` with quasi-coherent cohomology sheaves is a derived limit of its
truncations `τ_{≥ -n} E`; their product exists. -/
theorem exists_isDerivedLimit_truncGETower_of_isQuasicoherent
    (E : DerivedCategory X.Modules)
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor X.Modules q).obj E).IsQuasicoherent) :
    ∃ _ : HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower X.Modules E).obj ⟨n⟩,
      IsDerivedLimit (DCAG.DerivedLimit.truncGETower X.Modules E) E := by
  have : EnoughInjectives X.Modules := IsGrothendieckAbelian.enoughInjectives
  obtain ⟨hprod, -⟩ := DerivedCategory.exists_isDerivedLimit_of_forall_isGE
    (DCAG.DerivedLimit.truncGETower X.Modules E)
    fun n ↦ ⟨-(n : ℤ), inferInstanceAs
      (((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj E).IsGE (-(n : ℤ)))⟩
  obtain ⟨δ, hδ⟩ := DCAG.InverseSystem.exists_distTriang_milnor_of_isIso
    (DCAG.DerivedLimit.truncGETower X.Modules E)
    (fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E)
    (fun n ↦ DCAG.Cohomology.HypercohomologyEdge.truncGEπ_comp_truncGETower_map E
      (homOfLE (Nat.le_succ n)).op)
    (isIso_of_isDerivedLimit_truncGETower_of_hasEnoughObjects X E hE)
  exact ⟨hprod, _, δ, hδ⟩

end AlgebraicGeometry

end
