/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherentImage/ChowProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import SchemeTheory.MorphismsOfSchemes.Closure.DenseOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion

/-!
# Projective modifications from Chow's lemma

Let `f : X ⟶ S` be proper over a Noetherian scheme.  Then there is a surjective projective
`π : Y ⟶ X`, an isomorphism over a dense open of `X`, with `Y` projective over `S`.  The same holds
for the closed subschemes of `X`.

## Main results

* `AlgebraicGeometry.ProperCoherentImage.isProjectiveMorphism_of_isImmersion_projectiveSpaceOver`: a
  proper scheme with an immersion in projective space is projective.
* `AlgebraicGeometry.ProperCoherentImage.exists_isProjectiveMorphism_chowModification`,
  `AlgebraicGeometry.ProperCoherentImage.exists_isProjectiveMorphism_chowModification_subscheme`:
  the modification.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0200, 0201, 02O5
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- An affine locally Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_isAffine_of_isLocallyNoetherian (S : Scheme.{u}) [IsAffine S]
    [IsLocallyNoetherian S] : IsNoetherian S :=
  ⟨⟩

/-- A proper scheme over `S` with an immersion in `ℙⁿ_S` over `S` is projective over `S`. -/
@[stacks 0201 "(1), for a proper scheme with an immersion in a projective space"]
theorem isProjectiveMorphism_of_isImmersion_projectiveSpaceOver {Y S : Scheme.{u}} {n : ℕ}
    (i : Y ⟶ projectiveSpaceOver n S) [IsImmersion i] {g : Y ⟶ S} [IsProper g]
    (hi : i ≫ (projectiveSpaceOver n S ↘ S) = g) : IsProjectiveMorphism g := by
  have hproj : IsProper (projectiveSpaceOver n S ↘ S) := isProper_projectiveSpaceOver n S
  have hcomp : IsProper (i ≫ (projectiveSpaceOver n S ↘ S)) := by rw [hi]; infer_instance
  have : IsProper i := IsProper.of_comp i (projectiveSpaceOver n S ↘ S)
  exact ⟨n, i, isClosedImmersion_of_isImmersion_of_isProper i, hi⟩

/-- **Chow's lemma** for a proper morphism `f : X ⟶ S` with `S` Noetherian: there is a proper
surjective `π : Y ⟶ X`, an isomorphism over a dense open, such that `π` and `π ≫ f` are projective.
-/
theorem exists_isProjectiveMorphism_chowModification {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProper f] :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X) (U : X.Opens), IsProper π ∧ Surjective π ∧
      IsProjectiveMorphism π ∧ IsProjectiveMorphism (π ≫ f) ∧ Dense (U : Set X) ∧
        IsIso (π ∣_ U) := by
  obtain ⟨n, Y, π, i₀, U, hπ, hπs, hi, hcomm₀, hdense, hiso⟩ := hasDenseChowModification f
  let i : Y ⟶ projectiveSpaceOver n S := i₀
  have hcomm : π ≫ f = i ≫ (projectiveSpaceOver n S ↘ S) := hcomm₀
  have : IsProper π := hπ
  have : IsImmersion i := hi
  have : IsProper (π ≫ f) := inferInstance
  refine ⟨Y, π, U, hπ, hπs, ?_, ?_, hdense, hiso⟩
  · have hlift : IsImmersion (pullback.lift i π hcomm.symm ≫
        (projectiveSpaceOverBaseChangeIso n f).hom) := by
      have hfst : IsImmersion (pullback.lift i π hcomm.symm ≫
          pullback.fst (projectiveSpaceOver n S ↘ S) f) := by
        rw [pullback.lift_fst]; exact hi
      have hmid : IsImmersion (pullback.lift i π hcomm.symm) :=
        IsImmersion.of_comp _ (pullback.fst (projectiveSpaceOver n S ↘ S) f)
      infer_instance
    have hover : (pullback.lift i π hcomm.symm ≫ (projectiveSpaceOverBaseChangeIso n f).hom) ≫
        (projectiveSpaceOver n X ↘ X) = π := by
      rw [Category.assoc, projectiveSpaceOverBaseChangeIso_hom_over, pullback.lift_snd]
    exact isProjectiveMorphism_of_isImmersion_projectiveSpaceOver _ hover
  · exact isProjectiveMorphism_of_isImmersion_projectiveSpaceOver i hcomm.symm

namespace ProperCoherentImage

/-- Let `f : X ⟶ S` be proper over an affine locally Noetherian scheme and `j : Z ⟶ X` a closed
immersion.  Then there is a proper surjective `π : Y ⟶ Z`, an isomorphism over a dense open, such
that `π` and `π ≫ j ≫ f` are projective. -/
theorem exists_isProjectiveMorphism_chowModification_subscheme {X S Z : Scheme.{u}} (f : X ⟶ S)
    [IsAffine S] [IsLocallyNoetherian S] [IsProper f] (j : Z ⟶ X) [IsClosedImmersion j] :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Z) (U : Z.Opens), IsProper π ∧ Surjective π ∧
      IsProjectiveMorphism π ∧ IsProjectiveMorphism (π ≫ j ≫ f) ∧ Dense (U : Set Z) ∧
        IsIso (π ∣_ U) := by
  have : IsNoetherian S := isNoetherian_of_isAffine_of_isLocallyNoetherian S
  have : IsProper (j ≫ f) := inferInstance
  exact exists_isProjectiveMorphism_chowModification (j ≫ f)

end ProperCoherentImage

end AlgebraicGeometry
