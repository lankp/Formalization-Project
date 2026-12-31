/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/AcyclicObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.BoundedBelowObjects
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.MilnorSequence
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceAcyclicCover
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorTriangleOfTower
import Preliminaries.Tags.StacksAttribute

/-!
# Hypercohomology over an object without higher cohomology

Let `(C, O)` be a ringed site, `K` an object of the unbounded derived category of `O`-modules and
`B` a class of objects that covers the site. If the cohomology sheaves of `K` have no higher
cohomology over the members of `B`, then the edge morphism `H^q(U, K) ⟶ Γ(U, H^q(K))` is an
isomorphism for every `U` in `B` and every `q`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.isEventuallyConstantTo_truncGETower_derivedSections`: the
  inverse system `n ↦ H^q(U, τ_{≥ -n}K)` is eventually constant.
* `DCAG.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_of_acyclic_cover`: the edge
  morphism is an isomorphism.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
* [Stacks Project, Tag 0D6P](https://stacks.math.columbia.edu/tag/0D6P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

section Tower

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The morphisms `K ⟶ τ_{≥ -m}K` are compatible with the transition maps of the truncation
tower. -/
lemma truncGEπ_comp_truncGETower_map (K : DerivedCategory A) {j k : ℕᵒᵖ} (φ : j ⟶ k) :
    (DerivedCategory.TStructure.t.truncGEπ (-(j.unop : ℤ))).app K ≫
        (DCAG.DerivedLimit.truncGETower A K).map φ =
      (DerivedCategory.TStructure.t.truncGEπ (-(k.unop : ℤ))).app K := by
  refine DCAG.InverseSystem.comp_map_of_comp_map_succ
    (T := DCAG.DerivedLimit.truncGETower A K)
    (fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K) (fun n ↦ ?_) φ
  rw [DCAG.DerivedLimit.truncGETower_map_homOfLE_succ]
  exact DerivedCategory.TStructure.t.π_natTransTruncGEOfLE_app
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by lia) K

end Tower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
  [EnoughInjectives (SheafOfModules.{wModule} O)]

attribute [local instance] evaluation_additive

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)] in
/-- The objects of the truncation tower of `K` have a product in the derived category. -/
lemma hasProduct_truncGETower (K : DerivedCategory (SheafOfModules.{wModule} O)) :
    HasProduct fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K).obj ⟨n⟩ :=
  (DerivedCategory.exists_isDerivedLimit_of_forall_isGE
    (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K)
    (fun n ↦ ⟨-(n : ℤ), inferInstanceAs
      (((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj K).IsGE (-(n : ℤ)))⟩)).fst

/-- Let the cohomology sheaves of `K` have no higher cohomology over `U`. Then the transition maps
of the inverse system `n ↦ H^q(U, τ_{≥ -n}K)` with target of index `N` are isomorphisms if
`-N ≤ q`. -/
lemma isEventuallyConstantTo_truncGETower_derivedSections (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O))
    (hK : ∀ (q : ℤ) (p : ℕ), 0 < p →
      IsZero (((SheafOfModules.evaluation O (.op U)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).obj K)))
    (q : ℤ) (N : ℕ) (hN : -(N : ℤ) ≤ q) :
    ((DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K ⋙
      derivedSections O U) ⋙ DerivedCategory.homologyFunctor
        (ModuleCat.{wModule} (O.obj.obj (.op U))) q).IsEventuallyConstantTo ⟨N⟩ := by
  intro j φ
  have hjN : N ≤ j.unop := leOfHom φ.unop
  have : IsIso ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).map
      ((DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K).map φ)) := by
    have h₁ := DerivedCategory.isIso_homologyMap_truncGEπ_app (-(j.unop : ℤ)) q (by lia) K
    have h₂ := DerivedCategory.isIso_homologyMap_truncGEπ_app (-(N : ℤ)) q (by lia) K
    exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h₁ h₂ ((Functor.map_comp _ _ _).symm.trans
      (congrArg (DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).map
        (truncGEπ_comp_truncGETower_map K φ)))
  exact DCAG.NatTransSquare.isIso_map_of_isIso_app (hypercohomologyEdge O U q)
    ((DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K).map φ)
    (isIso_hypercohomologyEdge_app_truncGE O U K hK (-(j.unop : ℤ)) q)
    (isIso_hypercohomologyEdge_app_truncGE O U K hK (-(N : ℤ)) q)
    (Functor.map_isIso (SheafOfModules.evaluation O (.op U)) _)

/-- Under the hypotheses of `isIso_hypercohomologyEdge_app_of_acyclic_cover`, the morphism
`H^q(U, K) ⟶ H^q(U, τ_{≥ -N}K)` is an isomorphism if `-N < q`. -/
private lemma isIso_homologyMap_derivedSections_truncGEπ_app (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O))
    (B : ObjectProperty C) (hB : J.HasEnoughObjects B)
    (hvan : ∀ V : C, B V → ∀ p : ℕ, 0 < p → ∀ m : ℤ,
      IsZero (((SheafOfModules.evaluation O (.op V)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) m).obj K)))
    (hU : B U) (q : ℤ) (N : ℕ) (hN : -(N : ℤ) < q) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) q).map
      ((derivedSections O U).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(N : ℤ))).app K))) := by
  have hK := fun (m : ℤ) (p : ℕ) (hp : 0 < p) ↦ hvan U hU p hp m
  have := hasProduct_truncGETower O K
  obtain ⟨δ, hδ⟩ := DCAG.InverseSystem.exists_distTriang_milnor_of_isIso
    (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K)
    (fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K)
    (fun n ↦ truncGEπ_comp_truncGETower_map K (homOfLE (Nat.le_succ n)).op)
    (fun L c pr d hL hc ↦
      DCAG.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic
        O K B hB hvan L c pr d hL hc)
  obtain ⟨_, _, _, _, _, _, _, r, _, _, _, hr, hπ⟩ :=
    exists_milnor_shortExact_derivedSections O U _ K _ ⟨δ, hδ⟩ q
  have h₁ : IsIso r := hr.isIso_g_iff.mpr (isZero_cokernel_inverseSystemDifference _ N fun n hn ↦
    isIso_homologyMap_derivedSections_truncGETower_map O U K hK (q - 1) n (by lia))
  have h₂ := (isEventuallyConstantTo_truncGETower_derivedSections O U K hK q N
    (by lia)).isIso_π_of_isLimit (limit.isLimit _)
  have h := (hπ N).trans (congrArg (fun f ↦ (DerivedCategory.homologyFunctor
    (ModuleCat.{wModule} (O.obj.obj (.op U))) q).map ((derivedSections O U).map f))
      (Pi.lift_comp_π _ N))
  exact h ▸ IsIso.comp_isIso' h₁ h₂

/-- Let `B` be a class of objects that covers the site, and let the cohomology sheaves of `K` have
no higher cohomology over the members of `B`. Then the edge morphism `H^q(U, K) ⟶ Γ(U, H^q(K))` is
an isomorphism for every `U` in `B` and every `q`. -/
@[stacks 0BKZ]
theorem isIso_hypercohomologyEdge_app_of_acyclic_cover (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O))
    (B : ObjectProperty C) (hB : J.HasEnoughObjects B)
    (hvan : ∀ V : C, B V → ∀ p : ℕ, 0 < p → ∀ m : ℤ,
      IsZero (((SheafOfModules.evaluation O (.op V)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) m).obj K)))
    (hU : B U) (q : ℤ) :
    IsIso ((hypercohomologyEdge O U q).app K) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℤ) < q := ⟨(1 - q).toNat, by lia⟩
  exact (isIso_hypercohomologyEdge_app_iff_of_isIso_map O U q
    ((DerivedCategory.TStructure.t.truncGEπ (-(N : ℤ))).app K)
    (isIso_homologyMap_derivedSections_truncGEπ_app O U K B hB hvan hU q N hN)
    (DerivedCategory.isIso_homologyMap_truncGEπ_app (-(N : ℤ)) q (by lia) K)).2
    (isIso_hypercohomologyEdge_app_truncGE O U K (fun m p hp ↦ hvan U hU p hp m) (-(N : ℤ)) q)

end DCAG.Cohomology.HypercohomologyEdge

end
