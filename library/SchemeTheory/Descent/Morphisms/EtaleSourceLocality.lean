/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleSourceLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.TopologiesOnSchemes.Fpqc.StandardRefinement

/-!
# Properties that are étale local on the source

A property of morphisms of schemes that is Zariski local on the source and the target and kept by
precomposition with étale morphisms is étale local on the source if it descends along surjective
étale morphisms of affine schemes.

## Main results

* `AlgebraicGeometry.exists_finite_affine_etale_refinement`: an étale covering of an affine scheme
  has a finite affine refinement by open immersions.
* `AlgebraicGeometry.isLocalAtSource_etale_of_affine_descent`: the statement above.

## References

* [Stacks Project, Tag 0218](https://stacks.math.columbia.edu/tag/0218)
* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- An étale covering of an affine scheme has a finite refinement by affine schemes that are open in
members of the covering. -/
theorem exists_finite_affine_etale_refinement {T : Scheme.{u}} [IsAffine T]
    (U : T.Cover.{v} (Scheme.precoverage (@Etale.{u}))) :
    ∃ (V : T.AffineCover.{u} (@Etale.{u}))
        (refinement : V.cover.toPreZeroHypercover.Hom U.toPreZeroHypercover),
      Finite V.I₀ ∧ ∀ j, IsOpenImmersion (refinement.h₀ j) := by
  have (i : U.I₀) : Etale (U.f i) := U.map_prop i
  have : Scheme.JointlySurjective (Scheme.precoverage (@Etale.{u})) :=
    Scheme.instJointlySurjectivePrecoverage ..
  have : MorphismProperty.RespectsLeft (@Etale.{u}) (@IsOpenImmersion.{u}) :=
    ⟨fun _ _ _ _ ↦ inferInstance⟩
  have : QuasiCompactCover U.toPreZeroHypercover := .of_isOpenMap fun i ↦ (U.f i).isOpenMap
  obtain ⟨V, r, _, hr⟩ := QuasiCompactCover.exists_hom U
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V.I₀
  let e' : ULift.{u} (Fin n) ≃ V.I₀ := Equiv.ulift.trans e.symm
  let r' : (V.reindex e').cover.toPreZeroHypercover.Hom U.toPreZeroHypercover :=
    { s₀ j := r.s₀ (e' j)
      h₀ j := r.h₀ (e' j)
      w₀ j := r.w₀ (e' j) }
  exact ⟨V.reindex e', r', inferInstanceAs (Finite (ULift.{u} (Fin n))), fun j ↦ hr (e' j)⟩

/-- A property that is Zariski local on the source and the target, is kept by precomposition with
étale morphisms, and descends along surjective étale morphisms of affine schemes is étale local on
the source. -/
@[stacks 036H "étale case"]
theorem isLocalAtSource_etale_of_affine_descent (P : MorphismProperty Scheme.{u})
    [P.RespectsLeft (@Etale.{u})] [IsZariskiLocalAtSource P] [IsZariskiLocalAtTarget P]
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Etale g → P (g ≫ f) → P f) :
    P.IsLocalAtSource Scheme.etalePrecoverage := by
  have := precoverage_isStableUnderBaseChange (@Etale.{u})
  have h : P.IsLocalAtSource (Scheme.precoverage (@Etale.{u})) := by
    refine isLocalAtSource_of_affineCriterion (P := P) (Q := @Etale.{u})
      (K := Scheme.precoverage (@Etale.{u})) (fun U i ↦ ?_) (fun {X Y} _ _ f U hU ↦ ?_)
    · exact ((Scheme.presieve₀_mem_precoverage_iff U.toPreZeroHypercover).mp U.mem₀).2 i
    · let U' : X.Cover (Scheme.precoverage (@Etale.{u})) :=
        { __ := U.toPreZeroHypercover, mem₀ := U.mem₀ }
      obtain ⟨V, r, hfinite, hopen⟩ := exists_finite_affine_etale_refinement U'
      have : Finite V.I₀ := hfinite
      exact affine_descent_of_refinement P f U' V r hopen hU hAffine
        (sigmaDesc_of_hasRingHomProperty (Q := @Etale.{u}) V.f V.map_prop)
  exact h

end AlgebraicGeometry
