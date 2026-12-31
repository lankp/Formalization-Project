/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Properties of morphisms étale local on source and target

## Main definitions

* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget`: a property of morphisms of schemes is étale
  local on source and target.

## References

* [Stacks Project, Tag 04QZ](https://stacks.math.columbia.edu/tag/04QZ)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- A property of morphisms of schemes is étale local on source and target if it is preserved by
precomposition with étale morphisms and by étale base change, and holds for a morphism as soon as it
holds in étale neighbourhoods of every point of the source. -/
@[stacks 04QZ]
structure IsEtaleLocalOnSourceAndTarget (P : MorphismProperty Scheme.{u}) : Prop where
  /-- The property is preserved by precomposition with étale morphisms. -/
  precomp : P.RespectsLeft (@Etale : MorphismProperty Scheme.{u})
  /-- The property is preserved by base change along étale morphisms. -/
  pullbackSnd_of_etale : ∀ {X Y Y' : Scheme.{u}} (f : X ⟶ Y), P f →
    ∀ (g : Y' ⟶ Y), Etale g → P (pullback.snd f g)
  /-- A morphism has the property if and only if every point of the source has étale neighbourhoods
  in source and target on which it holds. -/
  iff_forall_exists_etale_neighborhood : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    P f ↔ ∀ x : X,
      ∃ (U V : Scheme.{u}) (a : U ⟶ X) (b : V ⟶ Y) (h : U ⟶ V) (u : U),
        Etale a ∧ Etale b ∧ a.base u = x ∧ h ≫ b = a ≫ f ∧ P h

end AlgebraicGeometry
