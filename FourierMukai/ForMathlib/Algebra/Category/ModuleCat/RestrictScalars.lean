/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Restriction of scalars

For a surjective ring homomorphism $f \colon R \to S$, the $R$-module $S$ is $R/\ker f$.
Finiteness of a module is preserved by restriction of scalars along an isomorphism of rings.

## Main definitions

* `ModuleCat.restrictScalarsSelfIsoQuotientKer`: for a surjective ring homomorphism
  $f \colon R \to S$, the $R$-module $S$ is $R/\ker f$.

## Main results

* `ModuleCat.finite_restrictScalars_of_ringEquiv`: finiteness is preserved by restriction of
  scalars along an isomorphism of rings.

## Tags

restriction of scalars, quotient
-/

universe v u

open CategoryTheory

namespace ModuleCat

section Quotient

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- For a surjective ring homomorphism $f \colon R \to S$, the $R$-module $S$ is isomorphic to
$R/\ker f$ (`Ideal.quotientKerAlgEquivOfSurjective`). -/
noncomputable def restrictScalarsSelfIsoQuotientKer (hf : Function.Surjective f) :
    (restrictScalars f).obj (of S S) ≅ of R (R ⧸ RingHom.ker f) :=
  letI := f.toAlgebra
  (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hf).symm.toLinearEquiv.toModuleIso

end Quotient

section RingEquiv

variable {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)

/-- A finite module over $S$ is finite over $R$ when its scalars are restricted along an
isomorphism of rings $R \cong S$.  AxiomMath has this statement as
`ModuleCat.moduleFinite_restrictScalars_of_ringEquiv`, in a module on étale cohomology. -/
theorem finite_restrictScalars_of_ringEquiv (M : ModuleCat.{v} S) [Module.Finite S M] :
    Module.Finite R ((restrictScalars e.toRingHom).obj M) :=
  let f : M →ₛₗ[e.symm.toRingHom] (restrictScalars e.toRingHom).obj M :=
    { toFun := id
      map_add' _ _ := rfl
      map_smul' s m := congrArg (fun t : S ↦ (t • m : M)) (e.apply_symm_apply s).symm }
  have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  .of_surjective f Function.surjective_id

end RingEquiv

end ModuleCat
