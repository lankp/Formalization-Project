/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Basic

/-!
# Characterizations of properties étale local on the source and target

For a property of morphisms of schemes that is étale local on both source and target,
membership can be tested on étale diagrams, on an étale cover of either scheme, or on
successive étale covers of both schemes.

## Main definitions

There are no new definitions.

## Main results

* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_forall_etale_diagrams`: testing every
  étale diagram.
* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_exists_surjective_etale_diagram`:
  testing one diagram with a surjective source map.

## Implementation notes

The neighbourhood characterization is already given by the field
`AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_forall_exists_etale_neighborhood`, which
is registered below. The remaining characterizations are stated separately as equivalences
with the original property. An étale covering is represented by Mathlib's
`AlgebraicGeometry.Scheme.Cover AlgebraicGeometry.Scheme.etalePrecoverage`; the pullback is
oriented so that its first projection maps to the target cover member.

## References

* [Stacks Project, Tag 04R1](https://stacks.math.columbia.edu/tag/04R1)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

namespace IsEtaleLocalOnSourceAndTarget

add_to_stacks 04R1 "part (b)"
  AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_forall_exists_etale_neighborhood

variable {P : MorphismProperty Scheme.{u}} {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A property étale local on source and target holds iff it holds in every commuting square
whose vertical maps are étale. -/
@[stacks 04R1 "part (c)"]
theorem iff_forall_etale_diagrams (hP : IsEtaleLocalOnSourceAndTarget P) :
    P f ↔
      ∀ {U V : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ Y) (h : U ⟶ V),
        Etale a → Etale b → h ≫ b = a ≫ f → P h := by
  constructor
  · intro hf U V a b h ha hb hcomm
    apply of_comp_etale hP h b hb
    simpa [hcomm] using hP.precomp.precomp a ha f hf
  · exact fun h => h (𝟙 X) (𝟙 Y) f inferInstance inferInstance (by simp)

/-- It suffices to test one commuting étale square whose map to the source is surjective. -/
@[stacks 04R1 "part (d)"]
theorem iff_exists_surjective_etale_diagram (hP : IsEtaleLocalOnSourceAndTarget P) :
    P f ↔
      ∃ (U V : Scheme.{u}) (a : U ⟶ X) (b : V ⟶ Y) (h : U ⟶ V),
        Etale a ∧ Etale b ∧ Function.Surjective a.base ∧
          h ≫ b = a ≫ f ∧ P h := by
  constructor
  · intro hf
    exact ⟨X, Y, 𝟙 X, 𝟙 Y, f, inferInstance, inferInstance,
      fun y => ⟨y, rfl⟩, by simp, hf⟩
  · rintro ⟨U, V, a, b, h, ha, hb, hsurj, hcomm, hh⟩
    have hfa : P (a ≫ f) := by
      rw [← hcomm]
      exact postcomp_of_etale P hP h hh b hb
    let 𝒰 : X.Cover.{u} Scheme.etalePrecoverage :=
      Scheme.Cover.mkOfCovers PUnit.{u + 1} (fun _ => U) (fun _ => a)
        (fun x => ⟨PUnit.unit, hsurj x⟩)
    exact (isLocalAtSource_etalePrecoverage P hP).of_zeroHypercover 𝒰 fun _ => hfa

end IsEtaleLocalOnSourceAndTarget

end AlgebraicGeometry
