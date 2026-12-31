/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/GabberSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CardinalGeneratedColimit.Basic

/-!
# Sections lie in submodules with few generators

## Main results

* `DCAG.AlgebraicGeometry.Coherator.exists_isCardinalGenerated_mem`: every local section of a
  quasi-coherent module on `X` lies in a quasi-coherent submodule with at most `cardinalBound X`
  local generators; part of [Stacks, Tag 077N].

## References

* [Stacks Project, Tag 077N](https://stacks.math.columbia.edu/tag/077N)
-/

public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.GabberColimit
open DCAG.AlgebraicGeometry.CardinalGeneration

universe u

namespace DCAG.AlgebraicGeometry.Coherator

variable {X : Scheme.{u}}

/-- Every local section of a quasi-coherent module `F` lies in the image of a monomorphism from a
quasi-coherent module with at most `cardinalBound X` local generators. -/
theorem exists_isCardinalGenerated_mem (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (s : Γ(F, U)) :
    ∃ G : X.Modules, G.IsQuasicoherent ∧
      SheafOfModules.IsCardinalGenerated (R := X.ringCatSheaf) G (cardinalBound X) ∧
      ∃ φ : G ⟶ F, Mono φ ∧ s ∈ Set.range (φ.app U) := by
  have hκ : Cardinal.aleph0 ≤ cardinalBound X := aleph0_le_cardinalBound X
  have hXκ : Cardinal.mk X.affineOpens ≤ cardinalBound X := mk_affineOpens_le_cardinalBound X
  have hSsub : ∀ V : X.affineOpens,
      {y | ∃ h : V.1 ≤ U, F.presheaf.map (homOfLE h).op s = y}.Subsingleton := by
    rintro V y ⟨h1, rfl⟩ z ⟨h2, rfl⟩
    rfl
  obtain ⟨T, hST, hTκ, hTcompat⟩ := exists_bounded_compatible_family F hκ hXκ
    (fun V ↦ {y | ∃ h : V.1 ≤ U, F.presheaf.map (homOfLE h).op s = y})
    fun V ↦ ((hSsub V).finite.lt_aleph0.le).trans hκ
  set N : ∀ V : X.affineOpens, Submodule Γ(X, V.1) Γ(F, V.1) :=
    fun V ↦ Submodule.span Γ(X, V.1) (T V) with hNdef
  have hN : IsCompatible F N := isCompatible_span F T hTcompat
  refine ⟨compatibleModule F N hN, isQuasicoherent_sheafSubmodule F N hN,
    isCardinalGenerated_sheafSubmodule F _ T hTκ hN, compatibleModuleι F N hN, inferInstance,
    mkSection F N hN s fun W h ↦ ?_, rfl⟩
  exact Submodule.subset_span (hST W ⟨h, rfl⟩)

end DCAG.AlgebraicGeometry.Coherator
