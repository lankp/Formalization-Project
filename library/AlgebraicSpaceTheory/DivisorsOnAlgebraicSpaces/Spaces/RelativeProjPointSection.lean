/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesAlgebraicSpace

/-!
# The section of the relative Proj at a point

Let `Q ⟶ X` be presented as a relative Proj over the scheme points of `X`.  A point `T' ⟶ Q` over
`T' ⟶ T ⟶ X` is the same as a morphism over `T` from `T'` to the relative Proj on `T`.

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjPoints.sectionOfPoint`: this morphism.

## Main results

* `AlgebraicGeometry.Space.RelativeProjPoints.sectionOfPoint_restrict`: restriction of the point.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.sectionOfPoint_eq_comp_projComparison`: change
  of the scheme point of `X`.

## References

* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {πQ : Q ⟶ X}

namespace RelativeProjPoints

variable (d : RelativeProjPoints B S hS πQ)

/-- Let `u : T' ⟶ Q` be a point of the relative Proj over `f ∘ r`.  The morphism from `T'` to the
relative Proj of the graded algebra at `f : T ⟶ X` that belongs to `u`. -/
def sectionOfPoint (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) {T' : BigFppfOver B S hS}
    (r : T' ⟶ T) (u : yoneda.obj T' ⟶ Q) (hu : u ≫ πQ = yoneda.map r ≫ f) :
    (BigFppfOver.toScheme B S hS).obj T' ⟶ (relativeProj (d.algebra T f)).scheme :=
  (d.pointEquivProjOver T f r ⟨u, hu⟩).1

/-- The section of the restriction of `u` along `r'` is the composite of `r'` with the section of
`u`. -/
theorem sectionOfPoint_restrict (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' T'' : BigFppfOver B S hS} (r : T' ⟶ T) (r' : T'' ⟶ T') (u : yoneda.obj T' ⟶ Q)
    (hu : u ≫ πQ = yoneda.map r ≫ f)
    (hu' : (yoneda.map r' ≫ u) ≫ πQ = yoneda.map (r' ≫ r) ≫ f) :
    d.sectionOfPoint T f (r' ≫ r) (yoneda.map r' ≫ u) hu' =
      (BigFppfOver.toScheme B S hS).map r' ≫ d.sectionOfPoint T f r u hu :=
  d.pointEquivProjOver_natural T f r r' ⟨u, hu⟩

/-- The lemma `sectionOfPoint_restrict` for a morphism `r''` equal to the composite. -/
theorem sectionOfPoint_restrict' (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' T'' : BigFppfOver B S hS} (r : T' ⟶ T) (r' : T'' ⟶ T') (r'' : T'' ⟶ T)
    (hr : r'' = r' ≫ r) (u : yoneda.obj T' ⟶ Q) (hu : u ≫ πQ = yoneda.map r ≫ f)
    (hu' : (yoneda.map r' ≫ u) ≫ πQ = yoneda.map r'' ≫ f) :
    d.sectionOfPoint T f r'' (yoneda.map r' ≫ u) hu' =
      (BigFppfOver.toScheme B S hS).map r' ≫ d.sectionOfPoint T f r u hu := by
  subst hr
  exact d.sectionOfPoint_restrict T f r r' u hu hu'

end RelativeProjPoints

namespace GradedAlgebraRestriction

variable {Â : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
      SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T)}
    (ρ : GradedAlgebraRestriction (GradedAlgebraPoints.ofQuasicoherentFamily Â))
    (hc : ∀ (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X),
      B.Contains (relativeProj (Â T f)).scheme)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)

/-- Let `u` be a point of the functor of quadruples over `f ∘ r`.  Its section of the relative Proj
at `f` is its section of the relative Proj at `f ∘ r`, followed by `projComparison`. -/
theorem sectionOfPoint_eq_comp_projComparison (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (r : T' ⟶ T) (u : yoneda.obj T' ⟶ ρ.quadrupleSpace hc hX)
    (hu : u ≫ ρ.quadrupleSpaceπ hc hX = yoneda.map r ≫ f)
    (hu' : u ≫ ρ.quadrupleSpaceπ hc hX = yoneda.map (𝟙 T') ≫ (yoneda.map r ≫ f)) :
    (ρ.quadrupleRelativeProjPoints hc hX).sectionOfPoint T f r u hu =
      (ρ.quadrupleRelativeProjPoints hc hX).sectionOfPoint T' (yoneda.map r ≫ f) (𝟙 T') u hu' ≫
        (BigFppfOver.toScheme B S hS).map (ρ.projComparison hc f r) := by
  have h1 := ((ρ.quadrupleRelativeProjPoints hc hX).pointEquivOver T' (yoneda.map r ≫ f) (𝟙 T')
    ⟨u, hu'⟩).2
  have h2 := (ρ.quadrupleRelativeProjPoints hc hX).map_pointEquivOver T' (yoneda.map r ≫ f)
    (𝟙 T') ⟨u, hu'⟩
  set s' := ((ρ.quadrupleRelativeProjPoints hc hX).pointEquivOver T' (yoneda.map r ≫ f) (𝟙 T')
    ⟨u, hu'⟩).1 with hs'
  have hs : (s' ≫ ρ.projComparison hc f r) ≫
      (ρ.quadrupleRelativeProjPoints hc hX).fibreHom T f = r :=
    (Category.assoc _ _ _).trans ((congrArg (s' ≫ ·)
      ((ρ.relativeProjPoints hc).fibreComparison_comp_fibreHom T f r)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) h1).trans (Category.id_comp r))))
  have key : (ρ.quadrupleRelativeProjPoints hc hX).pointEquivOver T f r ⟨u, hu⟩ =
      ⟨s' ≫ ρ.projComparison hc f r, hs⟩ := by
    rw [← Equiv.eq_symm_apply]
    apply Subtype.ext
    change u = yoneda.map (s' ≫ ρ.projComparison hc f r) ≫ ρ.projToQuadrupleSpace hc hX f
    exact h2.symm.trans (((congrArg (yoneda.map s' ≫ ·)
      (ρ.projToQuadrupleSpace_comp hc hX f r)).symm.trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ ρ.projToQuadrupleSpace hc hX f) (Functor.map_comp _ _ _).symm))
  change (BigFppfOver.toScheme B S hS).map
      ((ρ.quadrupleRelativeProjPoints hc hX).pointEquivOver T f r ⟨u, hu⟩).1 ≫ 𝟙 _ =
    ((BigFppfOver.toScheme B S hS).map s' ≫ 𝟙 _) ≫ _
  rw [key, Category.comp_id, Category.comp_id]
  exact (BigFppfOver.toScheme B S hS).map_comp _ _

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
