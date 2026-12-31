/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic

/-!
# Isomorphisms of quasi-coherent modules on an affine open cover

A morphism of quasi-coherent modules is an isomorphism as soon as it is bijective on the sections
over the members of an affine open cover.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_of_forall_exists_bijective`: the statement.

## References

* [Stacks, Tag 01I8]

## Tags

quasi-coherent module, affine open cover
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A morphism of quasi-coherent modules on a scheme is an isomorphism if every point has an affine
open neighborhood on whose sections it is bijective.  On an affine scheme this is AxiomMath's
`AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ` ([Stacks, Tag 01I8]). -/
theorem isIso_of_forall_exists_bijective {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (φ : M ⟶ N)
    (h : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 ∧
      Function.Bijective (φ.val.app (op W.1)).hom) : IsIso φ := by
  choose W hxW hW using h
  have (x : X) : IsOpenImmersion (W x).2.fromSpec := (W x).2.isOpenImmersion_fromSpec
  refine DCAG.Duality.QcqsGeneration.isIso_of_isIso_restrictFunctor φ (fun x ↦ (W x).2.fromSpec)
    (fun x ↦ ?_) fun x ↦ ?_
  · have : x ∈ Set.range (W x).2.fromSpec := (W x).2.range_fromSpec ▸ hxW x
    exact ⟨x, this⟩
  · refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ _ ?_
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    have hb : Function.Bijective (φ.val.app (op ((W x).2.fromSpec ''ᵁ ⊤))).hom := by
      rw [(W x).2.fromSpec_image_top]; exact hW x
    exact hb

end AlgebraicGeometry.Scheme.Modules
