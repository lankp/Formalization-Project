/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/SyntomicIntoSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.FibreInput
public import SchemeTheory.Divisors.Gluing
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties

/-!
# Syntomic schemes in smooth schemes

## Main results

* `DCAG.AlgebraicGeometry.isRegularImmersion_of_syntomic_of_smooth`: an immersion over `S` of a
  syntomic scheme into a smooth scheme is regular.
* `DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_of_smooth`: an immersion between smooth
  schemes over `S` is regular.

## References

* [Stacks Project, Lemma 31.22.6 (Tag 067T)](https://stacks.math.columbia.edu/tag/067T)
* [Stacks Project, Lemma 31.22.7 (Tag 067U)](https://stacks.math.columbia.edu/tag/067U)
* [Stacks Project, Lemma 31.22.8 (Tag 063W)](https://stacks.math.columbia.edu/tag/063W)
* [Stacks Project, Lemma 29.30.5 (Tag 01VD)](https://stacks.math.columbia.edu/tag/01VD)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry RingTheory.Sequence
open DCAG.RingTheory.SpreadingOut
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

section Immersion

variable {Y X S : Scheme.{u}} (i : Y ⟶ X) (f : X ⟶ S)

/-- The comparison of the structure map of `Z` over the base with the one of `Y`. -/
theorem appLE_comp_app {S Y Z : Scheme.{u}} (g : Y ⟶ S) (j : Z ⟶ Y) {W : S.Opens}
    {U : Y.Opens} (hUW : U ≤ g ⁻¹ᵁ W) :
    (j ≫ g).appLE W (j ⁻¹ᵁ U) (fun _ hz ↦ hUW hz) = g.appLE W U hUW ≫ j.app U := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

/-- If `j` is a closed immersion into a scheme smooth over `S` whose source is syntomic over `S`,
then its defining ideal sheaf is regular. -/
private theorem isRegularIdealSheaf_definingIdealOfHom_of_syntomic (j : Y ⟶ X) (g : X ⟶ S)
    [IsClosedImmersion j] [Smooth g] (h : Syntomic (j ≫ g)) :
    IsRegularIdealSheaf X.toRingedSpace (definingIdealOfHom j) := by
  have : Flat (j ≫ g) := AlgebraicGeometry.flat h
  have : LocallyOfFinitePresentation (j ≫ g) := AlgebraicGeometry.locallyOfFinitePresentation h
  refine isRegularIdealSheaf_definingIdealOfHom_of_isRegular_fibre g j ?_ ?_
  all_goals
    -- the common chart setup: the algebra structures and the comparison map `j.app U`
    intro W hW U hU hUW
    let _ : Algebra Γ(S, W) Γ(X, U) := (g.appLE W U hUW).hom.toAlgebra
    let _ : Algebra Γ(S, W) Γ(Y, j ⁻¹ᵁ U) :=
      ((j ≫ g).appLE W (j ⁻¹ᵁ U) (fun _ hz ↦ hUW hz)).hom.toAlgebra
    let φ : Γ(X, U) →ₐ[Γ(S, W)] Γ(Y, j ⁻¹ᵁ U) :=
      { (j.app U).hom with
        commutes' := fun t ↦ by
          rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
            appLE_comp_app g j hUW, CommRingCat.hom_comp]
          rfl }
  · -- the defining ideal is finitely generated over a chart
    have : Algebra.FinitePresentation Γ(S, W) Γ(X, U) := g.finitePresentation_appLE hW hU hUW
    have : Algebra.FinitePresentation Γ(S, W) Γ(Y, j ⁻¹ᵁ U) :=
      (j ≫ g).finitePresentation_appLE hW (hU.preimage j) (fun _ hz ↦ hUW hz)
    exact Algebra.FinitePresentation.ker_fG_of_surjective φ (j.app_surjective U hU)
  · -- the fibre input at a chart
    intro q hq hIq
    have hsm : Algebra.Smooth Γ(S, W) Γ(X, U) := (g.smooth_appLE hW hU hUW).toAlgebra
    have htfae := ((syntomic_tfae (j ≫ g)).out 1 2).mp h
    have hsy : Algebra.Syntomic Γ(S, W) Γ(Y, j ⁻¹ᵁ U) :=
      htfae (j ⁻¹ᵁ U) (hU.preimage j) W hW (fun _ hz ↦ hUW hz)
    obtain ⟨r, fs, hfI, -, hreg, hsup⟩ := exists_isRegular_fibre_of_smooth_of_syntomic φ
      (Scheme.Hom.app_surjective j U hU) q hIq
    exact ⟨r, fs, hfI, hreg, hsup⟩

/-- Let `i : Y ⟶ X` be an immersion and `f : X ⟶ S` a smooth morphism such that the structure
morphism `i ≫ f` of `Y` over `S` is syntomic. Then `i` is a regular immersion. -/
@[stacks 067T, sga "6 VII 1.10" "more general"]
theorem isRegularImmersion_of_syntomic_of_smooth [IsImmersion i] [Smooth f]
    (h : Syntomic (i ≫ f)) : IsRegularImmersion i :=
  isRegularIdealSheaf_definingIdealOfHom_of_syntomic i.liftCoborder (i.coborderRange.ι ≫ f)
    (by rwa [← Category.assoc, i.liftCoborder_ι])

/-- An immersion between schemes smooth over `S` is a regular immersion. -/
@[stacks 067U,
  sga "6 VII 1.10",
  sga "1 II 4.16" "X smooth ⇒ i regular",
  sga "6 VIII 1.1" "more general",
  sga "6 VIII 1.3" "more general",
  sga "6 VIII 1.8" "partial, special case",
  sga "6 VIII 2.4" "special case"]
theorem isRegularImmersion_of_smooth_of_smooth [IsImmersion i] [Smooth f] [Smooth (i ≫ f)] :
    IsRegularImmersion i :=
  isRegularImmersion_of_syntomic_of_smooth i f (syntomic_of_smooth (i ≫ f))

end Immersion

end DCAG.AlgebraicGeometry

end
