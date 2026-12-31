/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartIdealSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison

/-!
# Sections of sheaves of ideals and submodules over an étale chart

Let $F$ be an algebraic space, $I$ a sheaf of ideals of $𝒪_F$ and $N$ a submodule of an $𝒪_F$-module
$M$. This file compares the ideals $I(U)^n$ and $I^n(U)$ and the submodules $I^n(U)N(U)$ and
$(I^nN)(U)$ for an étale chart $U$.

## Main definitions

* `AlgebraicGeometry.Space.chartSectionIdeal`: the ideal $I(U)$ of $𝒪_F(U)$.
* `AlgebraicGeometry.Space.chartIdealPow`: the ideal $I^n(U)$ of $𝒪_F(U)$.
* `AlgebraicGeometry.Space.chartSubmodule`: the submodule $N(U)$ of $M(U)$.

## Main results

* `AlgebraicGeometry.Space.mem_idealPowSmul_of_sieve`,
  `AlgebraicGeometry.Space.exists_sieve_of_mem_idealPowSmul`: a section of $M$ belongs to $I^nN$ if
  and only if it lies in $I^n(Y)N(Y)$ for the members $Y$ of a covering sieve.
* `AlgebraicGeometry.Space.pow_chartSectionIdeal_le_chartIdealPow`,
  `AlgebraicGeometry.Space.pow_chartSectionIdeal_smul_top_le_chartSubmodule`: $I(U)^n ⊆ I^n(U)$ and
  $I(U)^nM(U) ⊆ (I^nM)(U)$.
-/

@[expose] public section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The structure sheaf of the small étale site of an algebraic space, as a sheaf of commutative
rings. -/
abbrev siteStructure : CategoryTheory.Sheaf (SmallEtale.topology B S hS F) CommRingCat.{u} :=
  (smallEtaleRingedSite B S hS F hF).O

/-! ### The ideal of sections of a sheaf of ideals -/

/-- The ideal $I(U)$ of $𝒪_F(U)$, for a sheaf of ideals $I$ and an étale chart $U$. -/
noncomputable def chartSectionIdeal (I : IdealSheaves B S hS F hF)
    (U : SmallEtale B S hS F) : Ideal (chartRing B S hS F hF U) :=
  I.obj (op U)

/-- The ideal $I^n(U)$ of $𝒪_F(U)$, for a sheaf of ideals $I$ and an étale chart $U$. -/
noncomputable def chartIdealPow (I : IdealSheaves B S hS F hF) (n : ℕ)
    (U : SmallEtale B S hS F) : Ideal (chartRing B S hS F hF U) :=
  (DCAG.Sites.idealPow (O := siteStructure B S hS F hF) I n).obj (op U)

/-- $I(U)^n ⊆ I^n(U)$. -/
theorem pow_chartSectionIdeal_le_chartIdealPow (I : IdealSheaves B S hS F hF) (n : ℕ)
    (U : SmallEtale B S hS F) :
    chartSectionIdeal B S hS F hF I U ^ n ≤ chartIdealPow B S hS F hF I n U :=
  fun _ ha ↦ DCAG.Sites.mem_idealPow_of_mem_pow I n ha

/-- Restriction along a morphism of étale charts $Y → X$ sends $I(X)^n$ to $I(Y)^n$. -/
theorem chartRestrict_mem_pow_chartSectionIdeal (I : IdealSheaves B S hS F hF)
    {X Y : SmallEtale B S hS F} (f : Y ⟶ X) (n : ℕ)
    {r : chartRing B S hS F hF X} (hr : r ∈ chartSectionIdeal B S hS F hF I X ^ n) :
    chartRestrict (hF := hF) f r ∈ chartSectionIdeal B S hS F hF I Y ^ n := by
  have h1 : Ideal.map (chartRestrict (hF := hF) f) (chartSectionIdeal B S hS F hF I X)
      ≤ chartSectionIdeal B S hS F hF I Y :=
    Ideal.map_le_iff_le_comap.2 fun _ ha ↦ I.map_mem f.op ha
  have h2 := Ideal.pow_right_mono h1 n
  rw [← Ideal.map_pow] at h2
  exact h2 (Ideal.mem_map_of_mem _ hr)

/-! ### The sections of a submodule of an `𝒪_F`-module -/

/-- The submodule $N(U)$ of $M(U)$, for a submodule $N$ of an $𝒪_F$-module $M$ and an étale chart
$U$. -/
noncomputable def chartSubmodule {M : Modules.{u, m} B S hS F hF} (N : M.Submodule)
    (U : SmallEtale B S hS F) : Submodule (chartRing B S hS F hF U) (M.val.obj (op U)) :=
  N.obj (op U)

/-- Restriction along a morphism of étale charts $V → U$ sends $N(U)$ to $N(V)$. -/
theorem chartRestrictLinear_mem_chartSubmodule {M : Modules.{u, m} B S hS F hF}
    (N : M.Submodule) {U V : SmallEtale B S hS F} (φ : V ⟶ U) {x : M.val.obj (op U)}
    (hx : x ∈ chartSubmodule B S hS F hF N U) :
    chartRestrictLinear M φ x ∈ chartSubmodule B S hS F hF N V :=
  N.map_mem φ.op hx

/-- $I(U)^b M(U) ⊆ (I^b M)(U)$. -/
theorem pow_chartSectionIdeal_smul_top_le_chartSubmodule (I : IdealSheaves B S hS F hF) (b : ℕ)
    {M : Modules.{u, m} B S hS F hF} (U : SmallEtale B S hS F) :
    chartSectionIdeal B S hS F hF I U ^ b •
        (⊤ : Submodule (chartRing B S hS F hF U) (M.val.obj (op U)))
      ≤ chartSubmodule B S hS F hF (idealPowSubmodule I b M) U :=
  Submodule.smul_le.2 fun _ hs mm _ ↦ smul_mem_idealPowSubmodule_of_mem_pow I b hs mm

/-- Restriction along a morphism of étale charts $Y → X$ sends $I(X)^n M(X)$ to $I(Y)^n M(Y)$. -/
theorem map_mem_pow_chartSectionIdeal_smul_top (I : IdealSheaves B S hS F hF)
    (M : Modules.{u, m} B S hS F hF) {X Y : SmallEtale B S hS F} (f : Y ⟶ X)
    (n : ℕ) {x : M.val.obj (op X)}
    (hx : x ∈ chartSectionIdeal B S hS F hF I X ^ n •
      (⊤ : Submodule (chartRing B S hS F hF X) (M.val.obj (op X)))) :
    chartRestrictLinear M f x ∈ chartSectionIdeal B S hS F hF I Y ^ n •
      (⊤ : Submodule (chartRing B S hS F hF Y) (M.val.obj (op Y))) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun y z hy hz ↦ ?_)
  · rw [chartRestrictLinear_smul M]
    exact Submodule.smul_mem_smul
      (chartRestrict_mem_pow_chartSectionIdeal B S hS F hF I f n hr) Submodule.mem_top
  · rw [map_add]
    exact Submodule.add_mem _ hy hz

/-! ### Sections of $I^n N$ -/

/-- The product of $I^n$ and $N$ as presheaves has the sections $I^n(U) N(U)$ over $U$. -/
theorem presheafIdealSmul_obj_eq (I : IdealSheaves B S hS F hF) (n : ℕ)
    {M : Modules.{u, m} B S hS F hF} (N : M.Submodule) (U : SmallEtale B S hS F) :
    chartIdealPow B S hS F hF I n U • chartSubmodule B S hS F hF N U
      = (DCAG.Sites.presheafIdealSmul (O := siteStructure B S hS F hF) (M := M)
        (DCAG.Sites.idealPow (O := siteStructure B S hS F hF) I n)
        N.toSubmodule).obj (op U) :=
  (DCAG.Sites.presheafIdealSmul_obj (O := siteStructure B S hS F hF) (M := M)
    (DCAG.Sites.idealPow (O := siteStructure B S hS F hF) I n) N.toSubmodule (op U)).symm

/-- Restriction along a morphism of étale charts $V → U$ sends $I^n(U) N(U)$ to $I^n(V) N(V)$. -/
theorem chartRestrictLinear_mem_chartIdealPow_smul (I : IdealSheaves B S hS F hF) (n : ℕ)
    {M : Modules.{u, m} B S hS F hF} (N : M.Submodule) {U V : SmallEtale B S hS F} (φ : V ⟶ U)
    {x : M.val.obj (op U)}
    (hx : x ∈ chartIdealPow B S hS F hF I n U • chartSubmodule B S hS F hF N U) :
    chartRestrictLinear M φ x
      ∈ chartIdealPow B S hS F hF I n V • chartSubmodule B S hS F hF N V := by
  refine Submodule.smul_induction_on hx (fun r hr y hy ↦ ?_) (fun y z hy hz ↦ ?_)
  · rw [chartRestrictLinear_smul M]
    exact Submodule.smul_mem_smul
      ((DCAG.Sites.idealPow (O := siteStructure B S hS F hF) I n).map_mem φ.op hr)
      (chartRestrictLinear_mem_chartSubmodule B S hS F hF N φ hy)
  · rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- A section of $M$ that lies in $I^n(Y) N(Y)$ for each member $Y$ of a covering sieve is a section
of $I^n N$. -/
theorem mem_idealPowSmul_of_sieve (I : IdealSheaves B S hS F hF) (n : ℕ)
    {M : Modules.{u, m} B S hS F hF} (N : M.Submodule) {U : SmallEtale B S hS F}
    {x : M.val.obj (op U)} {Sv : Sieve U} (hSv : Sv ∈ SmallEtale.topology B S hS F U)
    (hx : ∀ ⦃Y : SmallEtale B S hS F⦄ (f : Y ⟶ U), Sv f → chartRestrictLinear M f x
      ∈ chartIdealPow B S hS F hF I n Y • chartSubmodule B S hS F hF N Y) :
    x ∈ (DCAG.Sites.idealPowSmul I n N).obj (op U) :=
  DCAG.SheafOfModules.mem_sheafifySubmodule_of_mem (S := Sv) hSv fun _ f hf ↦
    (presheafIdealSmul_obj_eq B S hS F hF I n N _).le (hx f hf)

/-- A section of $I^n N$ lies in $I^n(Y) N(Y)$ for each member $Y$ of some covering sieve. -/
theorem exists_sieve_of_mem_idealPowSmul (I : IdealSheaves B S hS F hF) (n : ℕ)
    {M : Modules.{u, m} B S hS F hF} (N : M.Submodule) {U : SmallEtale B S hS F}
    {x : M.val.obj (op U)} (hx : x ∈ (DCAG.Sites.idealPowSmul I n N).obj (op U)) :
    ∃ Sv : Sieve U, Sv ∈ SmallEtale.topology B S hS F U ∧
      ∀ ⦃Y : SmallEtale B S hS F⦄ (f : Y ⟶ U), Sv f → chartRestrictLinear M f x
        ∈ chartIdealPow B S hS F hF I n Y • chartSubmodule B S hS F hF N Y := by
  obtain ⟨Sv, hSv, h⟩ := DCAG.SheafOfModules.exists_sieve_of_mem_sheafifySubmodule hx
  refine ⟨Sv, hSv, fun {Y} f hf ↦ ?_⟩
  exact (presheafIdealSmul_obj_eq B S hS F hF I n N Y).ge (h f hf)

end AlgebraicGeometry.Space

end
