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
Isomorphisms of modules over three rings $R \to A \to B$ compose to an isomorphism over $R$.

## Main definitions

* `ModuleCat.restrictScalarsSelfIsoQuotientKer`: for a surjective ring homomorphism
  $f \colon R \to S$, the $R$-module $S$ is $R/\ker f$.
* `ModuleCat.linearEquivOfIsoRestrictScalars`: linear isomorphisms $P \cong M \cong N \cong Q$ over
  $R$, $A$ and $B$, for ring maps $R \to A \to B$, as an $R$-linear isomorphism $P \cong Q$.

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

section Semilinear

variable {R A B : Type u} [Ring R] [Ring A] [Ring B] (β : R →+* A) (γ : A →+* B)
  {σ : R →+* B} (h : σ = γ.comp β) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
  {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module B Q]

/-- Let $\beta \colon R \to A$ and $\gamma \colon A \to B$ be ring maps with composition
$\sigma$, $M$ an $A$-module and $N$ a $B$-module.  An $R$-linear isomorphism $P \cong M$, an
$A$-linear isomorphism $M \cong N$ and a $B$-linear isomorphism $N \cong Q$ compose to an
$R$-linear isomorphism $P \cong Q$, where $R$ acts on $Q$ through $\sigma$. -/
noncomputable def linearEquivOfIsoRestrictScalars (e : P ≃ₗ[R] (restrictScalars β).obj M)
    (g : M ≅ (restrictScalars γ).obj N) (e' : N ≃ₗ[B] Q) :
    letI := Module.compHom Q σ
    P ≃ₗ[R] Q :=
  letI := Module.compHom Q σ
  { (e.toEquiv.trans g.toLinearEquiv.toEquiv).trans e'.toEquiv with
    map_add' x y := (congrArg (fun m ↦ e' (g.hom m)) (e.map_add x y)).trans
      ((congrArg e' (g.hom.hom.map_add (e x) (e y))).trans (e'.map_add _ _))
    map_smul' c x := by
      subst h
      exact (congrArg (fun m ↦ e' (g.hom m)) (e.map_smul c x)).trans
        ((congrArg e' (g.hom.hom.map_smul (β c) (e x))).trans (e'.map_smul _ _)) }

@[simp]
theorem linearEquivOfIsoRestrictScalars_apply (e : P ≃ₗ[R] (restrictScalars β).obj M)
    (g : M ≅ (restrictScalars γ).obj N) (e' : N ≃ₗ[B] Q) (x : P) :
    letI := Module.compHom Q σ
    linearEquivOfIsoRestrictScalars β γ h e g e' x = e' (g.hom.hom (e x)) :=
  rfl

end Semilinear

end ModuleCat
