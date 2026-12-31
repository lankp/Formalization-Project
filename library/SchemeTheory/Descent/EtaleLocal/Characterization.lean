/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Basic

/-!
# Characterizations of properties that are étale local on source and target

## Main results

* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_forall_etale_diagrams`: `f` has the property
  if and only if it holds in all étale squares over `f`.
* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_exists_surjective_etale_diagram`: one square
  with a surjective morphism to the source is enough.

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

/-- Let `P` be étale local on source and target. A morphism `f` has `P` if and only if `h` has `P`
in every commutative square from `h` to `f` with étale vertical morphisms. -/
@[stacks 04R1 "part (c)"]
theorem iff_forall_etale_diagrams (hP : IsEtaleLocalOnSourceAndTarget P) :
    P f ↔
      ∀ {U V : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ Y) (h : U ⟶ V),
        Etale a → Etale b → h ≫ b = a ≫ f → P h := by
  constructor
  · intro hf U V a b h ha hb hcomm
    apply of_comp_etale hP h b hb
    simpa [hcomm] using hP.precomp.precomp a ha f hf
  · exact fun h ↦ h (𝟙 X) (𝟙 Y) f inferInstance inferInstance (by simp)

/-- Let `P` be étale local on source and target. A morphism `f` has `P` if and only if `h` has `P`
in some commutative square from `h` to `f` with étale vertical morphisms, the one to the source of
`f` being surjective. -/
@[stacks 04R1 "part (d)"]
theorem iff_exists_surjective_etale_diagram (hP : IsEtaleLocalOnSourceAndTarget P) :
    P f ↔
      ∃ (U V : Scheme.{u}) (a : U ⟶ X) (b : V ⟶ Y) (h : U ⟶ V),
        Etale a ∧ Etale b ∧ Function.Surjective a.base ∧
          h ≫ b = a ≫ f ∧ P h := by
  constructor
  · intro hf
    exact ⟨X, Y, 𝟙 X, 𝟙 Y, f, inferInstance, inferInstance,
      fun y ↦ ⟨y, rfl⟩, by simp, hf⟩
  · rintro ⟨U, V, a, b, h, ha, hb, hsurj, hcomm, hh⟩
    have hfa : P (a ≫ f) := by
      rw [← hcomm]
      exact postcomp_of_etale P hP h hh b hb
    let 𝒰 : X.Cover.{u} Scheme.etalePrecoverage :=
      Scheme.Cover.mkOfCovers PUnit.{u + 1} (fun _ ↦ U) (fun _ ↦ a)
        (fun x ↦ ⟨PUnit.unit, hsurj x⟩)
    exact (isLocalAtSource_etalePrecoverage P hP).of_zeroHypercover 𝒰 fun _ ↦ hfa

end IsEtaleLocalOnSourceAndTarget

end AlgebraicGeometry
