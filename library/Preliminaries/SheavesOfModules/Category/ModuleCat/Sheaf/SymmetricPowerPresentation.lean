/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerStalk

/-!
# Epimorphisms of modules and finite families of germs

## Main definitions

* `SheafOfModules.SymPresentation.valHom`: a morphism of sheaves of modules as a morphism of
  presheaves of modules over the presheaf of commutative rings.

## Main results

* `SheafOfModules.SymPresentation.epi_iff_surjective_stalkMapL`: a morphism of sheaves of modules is
  an epimorphism if and only if it is surjective on stalks.
* `SheafOfModules.SymPresentation.exists_common_germ`: finitely many germs at `x` are the germs of
  sections over one neighbourhood of `x`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace CategoryTheory.Sheaf

universe u

namespace SheafOfModules.SymPresentation

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}

/-! ### Stalk maps, and germs of a finite family of stalk elements -/

variable {N₁ N₂ : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}

/-- A morphism of sheaves of modules as a morphism of presheaves of modules over the presheaf of
commutative rings. -/
noncomputable abbrev valHom (f : N₁ ⟶ N₂) :
    (PresheafOfModules.restrictScalars
        (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))).obj N₁.val ⟶
      (PresheafOfModules.restrictScalars
        (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))).obj N₂.val :=
  (PresheafOfModules.restrictScalars
    (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))).map
      ((SheafOfModules.forget (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).map f)

/-- A morphism of sheaves of modules is an epimorphism if and only if it is surjective on stalks. -/
theorem epi_iff_surjective_stalkMapL (f : N₁ ⟶ N₂) :
    Epi f ↔ ∀ x : ↥X, Function.Surjective (PresheafOfModules.stalkMapL x (valHom f)) :=
  (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap f).trans
    (forall_congr' fun x ↦ by
      exact ⟨fun h t ↦ by obtain ⟨w, hw⟩ := h t; exact ⟨w, hw⟩,
        fun h t ↦ by obtain ⟨w, hw⟩ := h t; exact ⟨w, hw⟩⟩)

/-- Finitely many germs at `x` are the germs of sections over one neighbourhood of `x`. -/
theorem exists_common_germ (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : ↥X) (n : ℕ)
    (m : Fin n → ↑(TopCat.Presheaf.stalk P x)) :
    ∃ (U : Opens ↥X) (hx : x ∈ U) (s : Fin n → P.obj (op U)),
      ∀ i, TopCat.Presheaf.germ P U x hx (s i) = m i := by
  choose U hU t ht using fun i : Fin n ↦ TopCat.Presheaf.exists_germ_eq P (m i)
  have hW : x ∈ (⨅ i, U i : Opens ↥X) := by
    have h : x ∈ (↑(⨅ i, U i) : Set ↥X) := by
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.2 hU
    exact h
  refine ⟨⨅ i, U i, hW, fun i ↦ P.map (homOfLE (iInf_le U i)).op (t i), fun i ↦ ?_⟩
  exact (TopCat.Presheaf.germ_res_apply P (homOfLE (iInf_le U i)) x hW (t i)).trans (ht i)

end SheafOfModules.SymPresentation

end
