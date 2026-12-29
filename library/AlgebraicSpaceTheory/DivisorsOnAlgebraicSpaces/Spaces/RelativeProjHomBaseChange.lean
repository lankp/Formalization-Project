/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjHomBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjFunctoriality
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesBaseChangeProj
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjCongrChart

/-!
# The data of Tag 07ZG at the scheme points of the base are compatible with base change

Let `ρ_A` and `ρ_B` be restriction data of Stacks 084A for two families `T ↦ A_T`, `T ↦ B_T` of
quasi-coherent graded algebras on the scheme points of an algebraic space `X`, and let `α` be a
family of homomorphisms `α_T : A_T ⟶ B_T` commuting with the restriction isomorphisms
`(f ∘ τ)^*A ≅ τ^*(f^*A)` of the two data. Write `P` and `Q` for the functors of quadruples of
Stacks 084A, with their identifications `Proj_T(A_T) = T ×_X P` of Stacks 084B.

This file proves that the open `U(α_T)` and the morphism `r_{α_T}` of Tag 07ZG are compatible with
base change in the test object, through the comparisons of the third assertion of Stacks 084B:
the comparison `Proj_{T'}(B_{T'}) ⟶ Proj_T(B_T)` over `τ : T' ⟶ T` carries `U(α_{T'})` into the
inverse image of `U(α_T)` exactly, and intertwines `r_{α_{T'}}` with `r_{α_T}`. Read on points
this is the compatibility asked of `AlgebraicGeometry.Space.RelativeProjHomPoints`, which is
therefore constructed here from `α` alone:
`AlgebraicGeometry.Space.GradedAlgebraRestriction.homPoints`.

The proof is the one the canonicity of the identifications of Stacks 084B makes available: the
comparison is the identification `Proj_{T'}((f ∘ τ)^*A) ≅ Proj_{T'}(τ^*(f^*A))` induced by the
restriction datum followed by the base-change morphism of Tag 01O3
(`AlgebraicGeometry.Space.GradedAlgebraRestriction.toScheme_map_projComparison`), and Tag 07ZG is
compatible with both (`…RelativeProjQcohSheaf.relativeProjCongr_preimage_relativeMapDomain`,
`…RelativeProjMap.baseChangeHom_preimage_relativeMapDomain` and their companions for the
morphism).

## Main results

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.relativeMapHom_comp_projComparison`: the
  comparisons intertwine `r_{α_{T'}}` and `r_{α_T}`.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.sectionOfPoint_eq_comp_projComparison`: the
  section of `Proj_T(B_T)` attached to a point of `Q` over `f ∘ τ` is the section of
  `Proj_{T'}(B_{T'})` attached to it followed by the comparison.

## References

* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist
open DCAG.AlgebraicGeometry.RelativeProjMap

universe u

/-! ### Tag 07ZG along a restriction isomorphism followed by a base change -/

namespace AlgebraicGeometry.Space

namespace GradedAlgebraRestriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

set_option synthInstance.maxHeartbeats 400000 in
-- discrete limits of presheaves on the big fppf site are not found within the default budget
/-- Products of presheaves on the big fppf site over `S` (instance search times out without this
shortcut). -/
private instance (priority := high) hasLimitsOfShape_discrete_relativeProjHomBaseChange
    (J : Type) : HasLimitsOfShape (Discrete J) ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  inferInstance

/-! ### The section attached to a point, over a restricted point of the base -/

section Section

variable {Â : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
      SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T)}
    (ρ : GradedAlgebraRestriction (GradedAlgebraPoints.ofQuasicoherentFamily Â))
    (hc : ∀ (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X),
      B.Contains (relativeProj (Â T f)).scheme)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)

/-- **The section attached to a point, read over a restricted point of the base.** A point `u` of
the functor of quadruples over `f ∘ r` has a section of `Proj_T(f^*A)` over `r` and a section of
`Proj_{T'}((f ∘ r)^*A)` over the identity; the first is the second followed by the comparison
morphism of the third assertion of Stacks 084B. -/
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

end Section

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
