/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.ChartDescent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective

/-!
# The twists on the charts of the relative `Proj`

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded
algebra `𝒜`.  For an open `U` of `S`, write `𝒜(U)` for its graded ring of sections.  For affine
opens `W ≤ W'`, the sheaf `𝒪(n)` on `Proj 𝒜(W')` restricts to `𝒪(n)` on `Proj 𝒜(W)`: the map of
sections is bijective over every open in the image of `Proj 𝒜(W)`.  This is
`DCAG.RelativeProj.Situation.bijective_sectionsMap_of_basicOpen` for the graded modules `𝒜(U)(n)`.

## Main results

* `DCAG.RelativeProj.Situation.bijective_fibreMap_gradedSectionRestriction`: the statement at a
  point.
* `DCAG.RelativeProj.Situation.bijective_sectionsMap_gradedSectionRestriction`: the statement on
  sections.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjTwistComparison DCAG.GradedLocalization

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- For a basic open `D(g)` of an affine open `V`, the map `𝒜(V) → 𝒜(D(g))` is a degreewise
localization of the modules with degrees shifted by `n`. -/
private theorem isAwayDegreewiseModule_restrict (n : ℤ) {V : s.base.Opens} (hV : IsAffineOpen V)
    (g : Γ(s.base, V)) :
    IsAwayDegreewiseModule
      (gradedSectionRestriction s (s.base.basicOpen g) V (s.base.basicOpen_le g))
      (twistGrading (S := s.sectionRing V) (s.sectionRingGrading V) n)
      (twistGrading (S := s.sectionRing (s.base.basicOpen g))
        (s.sectionRingGrading (s.base.basicOpen g)) n)
      (gradedSectionRestriction s (s.base.basicOpen g) V
        (s.base.basicOpen_le g)).toRingHom.toSemilinearMap (s.sectionRingBaseMap V g) :=
  isAwayDegreewiseModule_twistGrading _ (isAwayDegreewise_basicOpen s g hV) n

/-- Restriction from `W` to `U` is restriction to `V` followed by restriction to `U`. -/
private theorem gradedSectionRestriction_trans {U V W : s.base.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (z : s.sectionRing W) :
    (gradedSectionRestriction s U W (hUV.trans hVW)).toRingHom.toSemilinearMap z =
      (gradedSectionRestriction s U V hUV).toRingHom.toSemilinearMap
        ((gradedSectionRestriction s V W hVW).toRingHom.toSemilinearMap z) :=
  DFunLike.congr_fun (gradedSectionRestriction_comp s U V W hUV hVW) z

/-- For affine opens `W ≤ W'`, the map `𝒜(W') → 𝒜(W)` induces bijections of the local rings at the
points of `Proj 𝒜(W)`. -/
theorem bijective_fibreMap_gradedSectionRestriction {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (y : ProjectiveSpectrum (s.sectionRingGrading W)) :
    Function.Bijective (fibreMap (gradedSectionRestriction s W W' h)
      (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW') y) := by
  rw [fibreMap_eq_module]
  exact bijective_fibreMap_of_basicOpen s (M := fun U ↦ s.sectionRing U)
    (μ := fun U ↦ Submodule ℤ (s.sectionRing U)) (fun U ↦ twistGrading (s.sectionRingGrading U) 0)
    (fun h ↦ (gradedSectionRestriction s _ _ h).toRingHom.toSemilinearMap)
    (gradedSectionRestriction_trans s) (isAwayDegreewiseModule_restrict s 0) h hW hW' y

/-- For affine opens `W ≤ W'`, the map of sections of `𝒪(n)` given by `𝒜(W') → 𝒜(W)` is bijective
over every open of `Proj 𝒜(W')` contained in the image of `Proj 𝒜(W)`. -/
theorem bijective_sectionsMap_gradedSectionRestriction {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (n : ℤ)
    (U : Opens (ProjectiveSpectrum.top (s.sectionRingGrading W')))
    (hU : ∀ x : U, ∃ y : ProjectiveSpectrum (s.sectionRingGrading W),
      ProjectiveSpectrum.comapFun (gradedSectionRestriction s W W' h)
        (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW') y = x.1) :
    Function.Bijective (sectionsMap (gradedSectionRestriction s W W' h)
      (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW') n U) := by
  refine (congrArg Function.Bijective (sectionsMap_eq_module _ _ n U)).mpr ?_
  exact bijective_sectionsMap_of_basicOpen s (M := fun U ↦ s.sectionRing U)
    (μ := fun U ↦ Submodule ℤ (s.sectionRing U)) (fun U ↦ twistGrading (s.sectionRingGrading U) n)
    (fun h ↦ (gradedSectionRestriction s _ _ h).toRingHom.toSemilinearMap)
    (gradedSectionRestriction_trans s) (isAwayDegreewiseModule_restrict s n)
    (fun _ _ _ hz ↦ map_mem_integerGrading _ hz) h hW hW' U hU

end DCAG.RelativeProj.Situation
