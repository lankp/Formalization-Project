/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/CompletionMorphismsAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic

/-!
# Global sections of morphisms to an affine scheme

## Main results

* `AlgebraicGeometry.Scheme.appTop_SpecMap_comp_isoSpec_inv`: the map on global sections of the
  morphism `Spec R ⟶ Z` to an affine scheme that is given by a ring homomorphism `Γ(Z, ⊤) ⟶ R`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Let `Z` be an affine scheme and `φ : Γ(Z, ⊤) ⟶ R` a ring homomorphism.  On global sections, the
morphism `Spec R ⟶ Z` given by `φ` is `φ` followed by the isomorphism of `R` with the global
functions on `Spec R`. -/
theorem appTop_SpecMap_comp_isoSpec_inv {Z : Scheme.{u}} [IsAffine Z] {R : CommRingCat.{u}}
    (φ : Γ(Z, ⊤) ⟶ R) :
    (Spec.map φ ≫ Z.isoSpec.inv).appTop = φ ≫ (Scheme.ΓSpecIso R).inv := by
  rw [Scheme.Hom.comp_appTop, DCAG.RelativeSpec.isoSpec_inv_appTop, Scheme.ΓSpecIso_inv_naturality]

end AlgebraicGeometry.Scheme

end
