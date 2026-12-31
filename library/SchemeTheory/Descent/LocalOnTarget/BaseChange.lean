/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnTarget/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Base change of a property that is étale local on the target

## Main results

* `AlgebraicGeometry.pullbackSnd_of_etale`: a property that is étale local on the target is stable
  under étale base change.

## References

* [Stacks Project, Tag 04QU](https://stacks.math.columbia.edu/tag/04QU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If `P` is local on the target for a precoverage that contains the coverings by morphisms in `Q`,
and `Q` contains the identities, then `P` is stable under base change along morphisms in `Q`. -/
private theorem pullbackSnd_of_precoverage
    {Q : MorphismProperty Scheme.{u}} {K : Precoverage Scheme.{u}}
    (hK : Scheme.precoverage Q ≤ K)
    (hid : ∀ {Y : Scheme.{u}}, Q (𝟙 Y))
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtTarget K]
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hf : P f) (hg : Q g) : P (pullback.snd f g) := by
  let Z : Bool → Scheme.{u} := fun | false => Y' | true => Y
  let m : ∀ b, Z b ⟶ Y | false => g | true => 𝟙 Y
  have hR : Presieve.ofArrows Z m ∈ Scheme.precoverage Q Y := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun y ↦ ⟨true, y, by simp [m, Z]⟩, fun b ↦ ?_⟩
    cases b <;> first | exact hg | exact hid
  exact (inferInstance : P.IsLocalAtTarget K).pullbackSnd (hK Y hR) ⟨false⟩ hf

/-- A property of morphisms of schemes that is étale local on the target is stable under étale base
change. -/
@[stacks 04QU "étale case"]
theorem pullbackSnd_of_etale (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtTarget Scheme.etalePrecoverage]
    {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hf : P f) (hg : Etale g) : P (pullback.snd f g) :=
  pullbackSnd_of_precoverage (P := P) (Q := @Etale) (K := Scheme.etalePrecoverage)
    le_rfl (fun {_} ↦ inferInstance) f g hf hg

end AlgebraicGeometry
