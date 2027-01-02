/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedTensorMap.Defs

/-!
# The composition of integral transforms is natural in the kernels

## Main definitions

* `AlgebraicGeometry.fourierMukaiMap`: the morphism $\Phi_K(M) \to \Phi_L(N)$ which $M \to N$ and
  $K \to L$ induce.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X Y Z W : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- The morphism $\Phi_K(M) \to \Phi_L(N)$ which morphisms $m \colon M \to N$ and
$u \colon K \to L$ induce. -/
noncomputable def fourierMukaiMap {M N : DerivedCategory X.Modules} (m : M ⟶ N)
    {K L : DerivedCategory (pullback f g).Modules} (u : K ⟶ L) :
    (fourierMukai f g K).obj M ⟶ (fourierMukai f g L).obj N :=
  (derivedPushforward (pullback.snd f g)).map
    (dtenMap ((derivedPullback (pullback.fst f g)).map m) u)

end AlgebraicGeometry
