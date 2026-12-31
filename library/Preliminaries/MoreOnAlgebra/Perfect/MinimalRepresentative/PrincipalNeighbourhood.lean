/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/MinimalRepresentative/PrincipalNeighbourhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
import all Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
import all Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing

/-!
# Minimal representatives on a principal neighbourhood of a prime

The minimal free model over the local ring at a prime `p` descends to a principal neighbourhood of
`p`: a perfect object has there a bounded free representative whose ranks are the dimensions of
the cohomology of its derived fibre at `p` (`exists_away_bounded_free_complex_representing`,
[stacks 0BCD]), and a bounded below pseudo-coherent object whose derived fibre at `p` has no
cohomology below `a` is perfect there, with such a representative concentrated in degrees `≥ a`
(`exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`, [stacks 0BYP]). Both
have general forms, suffixed `_of_datum`, for arbitrary total derived extension-of-scalars data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

open scoped TensorProduct ChangeOfRings

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars carries the standard finite free module to the standard finite free
module of the same rank: base change of the standard basis is a basis. -/
theorem extendScalars_standard_free_iso {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) :
    Nonempty ((ModuleCat.extendScalars.{u, u, max v u} φ).obj
        (ModuleCat.of A (ULift.{v} (Fin n → A))) ≅
      ModuleCat.of B (ULift.{v} (Fin n → B))) := by
  let M := ModuleCat.of A (ULift.{v} (Fin n → A))
  let b : Module.Basis (Fin n) A M := (Pi.basisFun A (Fin n)).map ULift.moduleEquiv.symm
  let : Algebra A B := φ.toAlgebra
  have heq : (inferInstance : Module A B) = Module.compHom B φ :=
    Module.ext' _ _ (by intro r s; rfl)
  cases heq
  exact ⟨((Algebra.TensorProduct.basis B b).equivFun.trans
    ULift.moduleEquiv.symm).toModuleIso⟩

end DCAG.Perfect
