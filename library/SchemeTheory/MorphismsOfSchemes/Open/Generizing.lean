/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Open/Generizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Specialization
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Specialization.Lifting

/-!
# Open morphisms lift generalizations

## Main results

* `AlgebraicGeometry.liftsGeneralizations_of_isOpenMap`: this statement.

## References

* [Stacks Project, Tag 040F](https://stacks.math.columbia.edu/tag/040F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry

/-- An open morphism of schemes lifts generalizations of points ([Stacks, Tag 040F]). -/
@[stacks 040F "open morphisms", ega "IV 1.10.3" "a) ⇒ b)", ega "IV 2.3.5" "partial"]
lemma liftsGeneralizations_of_isOpenMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsOpenMap f) : LiftsGeneralizations f := by
  rw [liftsGeneralizations_iff_generalizingMap]
  wlog hY : ∃ R, Y = Spec R
  · change (topologically GeneralizingMap) f
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := topologically GeneralizingMap)
      Y.affineCover]
    intro i
    dsimp only [Scheme.Cover.pullbackHom]
    exact this _ (IsZariskiLocalAtTarget.of_isPullback (P := topologically IsOpenMap)
      (iY := Y.affineCover.f i) (IsPullback.of_hasPullback ..) hf) ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ S, X = Spec S
  · change (topologically GeneralizingMap) f
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := topologically GeneralizingMap)
      X.affineCover]
    intro i
    refine this R (X.affineCover.f i ≫ f) ?_ ⟨_, rfl⟩
    exact IsZariskiLocalAtSource.comp (P := topologically IsOpenMap) hf _
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have hgd : φ.hom.SatisfiesGoingDown := isOpenMap_comap_satisfiesGoingDown φ.hom hf
  intro x y hyx
  obtain ⟨q, hqle, hover⟩ := hgd y (PrimeSpectrum.comap φ.hom x)
    ((PrimeSpectrum.le_iff_specializes _ _).mpr hyx) x rfl
  exact ⟨q, (PrimeSpectrum.le_iff_specializes _ _).mp hqle, hover⟩

end AlgebraicGeometry
