/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/EtaleCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Étale and surjective morphisms of the site are stable under base change

## Main results

* `AlgebraicGeometry.FormalSpace.inverseImage_etale_isStableUnderBaseChange`,
  `AlgebraicGeometry.FormalSpace.inverseImage_surjective_isStableUnderBaseChange`: the morphisms of
  the big fppf site of `S` whose morphisms of schemes are étale, or surjective, are stable under
  base change.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.FormalSpace

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphisms of the big fppf site of `S` with an étale morphism of schemes are stable under
base change. -/
instance inverseImage_etale_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun hs hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Etale.{u}) (hs.map (BigFppfOver.toScheme B S hS)) hg⟩

/-- The morphisms of the big fppf site of `S` with a surjective morphism of schemes are stable under
base change. -/
instance inverseImage_surjective_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun hs hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Surjective.{u}) (hs.map (BigFppfOver.toScheme B S hS)) hg⟩

end AlgebraicGeometry.FormalSpace

end
