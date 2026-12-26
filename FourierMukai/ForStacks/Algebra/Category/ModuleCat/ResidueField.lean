/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsUlift

/-!
# The residue field of a local ring as a module, under change of rings

For a prime ideal $\mathfrak{p}$ of a commutative ring $R$, the $R_{\mathfrak{p}}$-module
$(R/\mathfrak{p}) \otimes_R R_{\mathfrak{p}}$ is the residue field of $R_{\mathfrak{p}}$, and an
isomorphism of local rings identifies the residue fields as modules.

## Main definitions

* `ModuleCat.extendScalarsQuotientIsoResidueField`: $(R/\mathfrak{p}) \otimes_R R_{\mathfrak{p}}
  \cong \kappa(R_{\mathfrak{p}})$.
* `ModuleCat.residueFieldIsoRestrictScalars`: $\kappa(A) \cong \kappa(B)$ as modules over $A$, for
  an isomorphism of local rings $A \cong B$.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace ModuleCat

/-- For a prime ideal $\mathfrak{p}$ of a commutative ring $R$, the isomorphism of
$R_{\mathfrak{p}}$-modules $(R/\mathfrak{p}) \otimes_R R_{\mathfrak{p}} \cong
R_{\mathfrak{p}}/\mathfrak{p}R_{\mathfrak{p}}$, the residue field of $R_{\mathfrak{p}}$. -/
def extendScalarsQuotientIsoResidueField {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    (extendScalars.{u, u, u} (algebraMap R (Localization.AtPrime p))).obj (of R (R ⧸ p)) ≅
      of (Localization.AtPrime p) (IsLocalRing.ResidueField (Localization.AtPrime p)) :=
  LinearEquiv.toModuleIso ((extendScalarsAlgebraEquiv (of R (R ⧸ p))).trans
    ((Ideal.quotMapEquivTensorQuot (Localization.AtPrime p) (I := p)).symm.trans
      (Submodule.quotEquivOfEq _ _ (Localization.AtPrime.map_eq_maximalIdeal (I := p)))))

/-- For an isomorphism of local rings $e \colon A \cong B$, the isomorphism of $A$-modules
$\kappa(A) \cong \kappa(B)$, where $A$ acts on $\kappa(B)$ through $e$. -/
def residueFieldIsoRestrictScalars {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) :
    of A (IsLocalRing.ResidueField A) ≅
      (restrictScalars e.toRingHom).obj (of B (IsLocalRing.ResidueField B)) :=
  letI : Module A (IsLocalRing.ResidueField B) := Module.compHom _ e.toRingHom
  LinearEquiv.toModuleIso (X₂ := IsLocalRing.ResidueField B)
    { IsLocalRing.ResidueField.mapEquiv e with
      map_smul' := fun a z ↦ by
        obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective z
        exact (congrArg (IsLocalRing.residue B) (map_mul e a z)).trans (map_mul _ _ _) }

end ModuleCat
