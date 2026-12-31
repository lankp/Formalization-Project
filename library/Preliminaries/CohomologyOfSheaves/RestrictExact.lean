/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of modules along an open immersion of schemes is exact

## Main results

* `AlgebraicGeometry.Scheme.Modules.restrictFunctor_additive` and
  `AlgebraicGeometry.Scheme.Modules.restrictFunctor_preservesFiniteLimits`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- Restriction of modules along an open immersion is additive. -/
instance restrictFunctor_additive : (restrictFunctor f).Additive :=
  letI : PreservesBinaryBiproducts (restrictFunctor f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction of modules along an open immersion is left exact. -/
instance restrictFunctor_preservesFiniteLimits : PreservesFiniteLimits (restrictFunctor f) :=
  have : PreservesLimitsOfSize.{0, 0} (toPresheaf Y) := preservesLimitsOfSize_shrink _
  have : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ Ab.{u}).obj f.opensFunctor.op) := inferInstance
  have e : restrictFunctor f ⋙ toPresheaf X ≅
      toPresheaf Y ⋙ (Functor.whiskeringLeft _ _ _).obj f.opensFunctor.op := Iso.refl _
  have : PreservesFiniteLimits (restrictFunctor f ⋙ toPresheaf X) :=
    preservesFiniteLimits_of_natIso e.symm
  preservesFiniteLimits_of_reflects_of_preserves _ (toPresheaf X)

end AlgebraicGeometry.Scheme.Modules

end
