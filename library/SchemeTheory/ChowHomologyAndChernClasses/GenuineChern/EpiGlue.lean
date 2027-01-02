/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/GenuineChern/EpiGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso

/-!
# Quotients of a module that agree locally

Let `q₁ : F ⟶ L₁` be an epimorphism and `q₂ : F ⟶ L₂` a morphism of modules on a scheme `Y`. If `q₂`
factors through `q₁` on an open cover of `Y`, then it does so on `Y`, uniquely.

## Main results

* `DCAG.Chow.GenuineChern.existsUnique_comp_eq_of_pullback`: a morphism out of `F` factors through
  an epimorphism out of `F` as soon as it does so locally.
* `DCAG.Chow.GenuineChern.isIso_of_epi_of_isInvertible`: a surjection between two invertible modules
  on a scheme is an isomorphism.
* `DCAG.Chow.GenuineChern.existsUnique_iso_of_pullback`: two invertible quotients of one module that
  agree locally are isomorphic, by a unique isomorphism over the module.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.Chow.GenuineChern

variable {Y : Scheme.{u}} {F L₁ L₂ : Y.Modules} {I : Type v} {Z : I → Scheme.{u}}
  (j : ∀ i, Z i ⟶ Y) [∀ i, IsOpenImmersion (j i)] (hj : ⨆ i, (j i).opensRange = ⊤)

include hj in
/-- A morphism out of `F` factors through an epimorphism out of `F` as soon as it does so
locally. -/
theorem existsUnique_comp_eq_of_pullback (q₁ : F ⟶ L₁) [Epi q₁] (q₂ : F ⟶ L₂)
    (h : ∀ i, ∃ ψ : (Scheme.Modules.pullback (j i)).obj L₁ ⟶
        (Scheme.Modules.pullback (j i)).obj L₂,
      (Scheme.Modules.pullback (j i)).map q₁ ≫ ψ = (Scheme.Modules.pullback (j i)).map q₂) :
    ∃! φ : L₁ ⟶ L₂, q₁ ≫ φ = q₂ := by
  have hz : kernel.ι q₁ ≫ q₂ = 0 := by
    refine DCAG.Descent.hom_ext_of_pullback_map_eq j hj fun i ↦ ?_
    obtain ⟨ψ, hψ⟩ := h i
    rw [Functor.map_comp, Functor.map_zero, ← hψ, ← Category.assoc, ← Functor.map_comp,
      kernel.condition, Functor.map_zero, zero_comp]
  exact ⟨Abelian.epiDesc q₁ q₂ hz, Abelian.comp_epiDesc q₁ q₂ hz,
    fun φ hφ ↦ (cancel_epi q₁).1 (hφ.trans (Abelian.comp_epiDesc q₁ q₂ hz).symm)⟩

/-- A surjection between two invertible modules on a scheme is an isomorphism. -/
theorem isIso_of_epi_of_isInvertible {M N : Y.Modules} (φ : M ⟶ N) [hφ : Epi φ]
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M)
    (hN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N) :
    IsIso φ := by
  have hMs : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M := hM
  have hNs : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N := hN
  exact @DCAG.SheafOfModules.isIso_of_epi_of_isInvertible Y.toRingedSpace M N φ hφ hMs hNs

/-- A unique factorization of an epimorphism `q₂` onto an invertible module through a morphism `q₁`
to an invertible module is a unique isomorphism. -/
private theorem existsUnique_iso_of_existsUnique_comp_eq (q₁ : F ⟶ L₁) (q₂ : F ⟶ L₂)
    [Epi q₂]
    (h₁ : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L₁)
    (h₂ : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L₂)
    (h : ∃! φ : L₁ ⟶ L₂, q₁ ≫ φ = q₂) : ∃! φ : L₁ ≅ L₂, q₁ ≫ φ.hom = q₂ := by
  obtain ⟨φ, hφ, huniq⟩ := h
  have : Epi φ := by
    have : Epi (q₁ ≫ φ) := by rw [hφ]; infer_instance
    exact epi_of_epi q₁ φ
  have : IsIso φ := isIso_of_epi_of_isInvertible φ h₁ h₂
  exact ⟨asIso φ, hφ, fun ψ hψ ↦ Iso.ext (huniq ψ.hom hψ)⟩

include hj in
/-- Two invertible quotients of one module that agree locally are isomorphic, by a unique
isomorphism over the module. -/
theorem existsUnique_iso_of_pullback (q₁ : F ⟶ L₁) [Epi q₁] (q₂ : F ⟶ L₂) [Epi q₂]
    (h₁ : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L₁)
    (h₂ : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L₂)
    (h : ∀ i, ∃ ψ : (Scheme.Modules.pullback (j i)).obj L₁ ⟶
        (Scheme.Modules.pullback (j i)).obj L₂,
      (Scheme.Modules.pullback (j i)).map q₁ ≫ ψ = (Scheme.Modules.pullback (j i)).map q₂) :
    ∃! φ : L₁ ≅ L₂, q₁ ≫ φ.hom = q₂ :=
  existsUnique_iso_of_existsUnique_comp_eq q₁ q₂ h₁ h₂
    (existsUnique_comp_eq_of_pullback j hj q₁ q₂ h)

end DCAG.Chow.GenuineChern
