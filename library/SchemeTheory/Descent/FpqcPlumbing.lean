/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcPlumbing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso

/-!
# Surjective flat morphisms and fpqc descent

Stability properties of flat morphisms and of surjective flat morphisms, in the form used for fpqc
descent.

## Main results

* `DCAG.Descent.flat_isZariskiLocalAtSource`: flatness is Zariski local on the source.
* `DCAG.Descent.isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact`: surjective flat
  quasi-compact morphisms are stable under base change.
* `DCAG.Descent.isLocalIso_inf_surjective_le_surjective_inf_flat`: a surjective local isomorphism is
  flat.

## References

* [Stacks Project, Tag 02KP](https://stacks.math.columbia.edu/tag/02KP)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry

universe u

namespace DCAG.Descent

/-- Flatness is Zariski local on the source. See also [SGA, 4 IV 8.5.5]. -/
lemma flat_isZariskiLocalAtSource :
    IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)

/-- Surjective flat morphisms are stable under base change. -/
lemma isStableUnderBaseChange_surjective_inf_flat :
    MorphismProperty.IsStableUnderBaseChange (C := Scheme.{u}) (@Surjective ⊓ @Flat) := .inf

/-- Surjective flat morphisms are stable under composition. -/
lemma isStableUnderComposition_surjective_inf_flat :
    MorphismProperty.IsStableUnderComposition (C := Scheme.{u}) (@Surjective ⊓ @Flat) :=
  have := instIsMultiplicativeSchemeSurjective.{u}.toIsStableUnderComposition
  .inf

/-- Surjective flat quasi-compact morphisms are stable under base change. See also
[EGA, I 6.6.4]. -/
lemma isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.IsStableUnderBaseChange (C := Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  have := isStableUnderBaseChange_surjective_inf_flat.{u}
  .inf

/-- A surjective local isomorphism is surjective and flat. -/
lemma isLocalIso_inf_surjective_le_surjective_inf_flat :
    (@IsLocalIso ⊓ @Surjective : MorphismProperty Scheme.{u}) ≤
      (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}) := by
  have := flat_isZariskiLocalAtSource.{u}
  have := Flat.instIsMultiplicativeScheme.{u}.toContainsIdentities
  intro X Y f hf
  exact ⟨hf.2, IsLocalIso.le_of_isZariskiLocalAtSource @Flat _ _ f hf.1⟩

end DCAG.Descent
