/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LocallyPrincipalChartDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafSections
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.PrincipalIdealFaithfullyFlatDescent
public import SchemeTheory.PropertiesOfSchemes.FreeSections

/-!
# The ideal of a locally principal closed subspace on an affine étale chart

Let `Z` be a closed subspace of an algebraic space `X`.  If one section generates the ideal sheaf of
`Z` locally on the small étale site over an affine étale chart, then it generates the ideal of `Z`
on that chart, by faithfully flat descent.

## Main results

* `AlgebraicGeometry.Space.mem_span_singleton_of_forall_chartAppTop`: membership in a principal
  ideal of functions on an affine étale chart is étale local.
* `AlgebraicGeometry.Space.definingIdealAt_eq_span_of_generatesLocally`: a section that generates
  the ideal sheaf locally generates the ideal on the chart.
* `AlgebraicGeometry.Space.exists_eq_span_definingIdealAt_of_generatingSections`: the same for a
  family of generating sections with one member.

## References

* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 05AY](https://stacks.math.columbia.edu/tag/05AY)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `a` and `t` be functions on an affine étale chart `W`.  If `t` is a multiple of `a` after
pullback along every arrow of a covering sieve of `W`, then `t` is a multiple of `a`. -/
theorem mem_span_singleton_of_forall_chartAppTop
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : SmallEtale B S hS F)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W)))
    (a t : Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W), ⊤))
    (R : Sieve W) (hR : R ∈ SmallEtale.topology B S hS F W)
    (hmem : ∀ (W' : SmallEtale B S hS F) (g : W' ⟶ W), R g →
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g)).appTop.hom t ∈
        Ideal.span {((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map g)).appTop.hom a}) :
    t ∈ Ideal.span ({a} : Set Γ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W), ⊤)) := by
  classical
  obtain ⟨n, z, φ, haff, hmemR, -, hetale⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hW hR
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W)) := hW
  have _ : ∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (z i))) := haff
  let alg : ∀ i, Algebra Γ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS F).obj W), ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (z i)), ⊤) :=
    fun i ↦ (((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS F).map (φ i))).appTop.hom).toAlgebra
  have halg : ∀ i, algebraMap Γ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS F).obj W), ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (z i)), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (φ i))).appTop.hom := fun _ ↦ rfl
  have hff : Module.FaithfullyFlat Γ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS F).obj W), ⊤)
      (∀ i, Γ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS F).obj (z i)), ⊤)) :=
    AlgebraicGeometry.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage
      (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (φ i)))
      (Scheme.etalePrecoverage_le_fppfPrecoverage _ hetale) halg
  refine DCAG.Divisors.mem_span_singleton_of_map_mem_span_singleton
    (∀ i, Γ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (z i)), ⊤)) ?_
  choose c hc using fun i ↦ Ideal.mem_span_singleton'.1 (hmem (z i) (φ i) (hmemR i))
  exact Ideal.mem_span_singleton'.2 ⟨fun i ↦ c i, funext fun i ↦ hc i⟩

variable (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-- The function on the scheme of the chart `W` that a section over `W` of the ideal sheaf of `Z`
is. -/
abbrev definingIdealFun {W : SmallEtale B S hS X.1}
    (t : ToType (((definingIdealSheaf B S hS X Z).toSheafOfModules).val.obj (op W))) :
    Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W), ⊤) := t.1

/-- If one section over an affine étale chart `W` generates the ideal sheaf of `Z` locally over `W`,
then it generates the ideal of `Z` on `W`. -/
theorem definingIdealAt_eq_span_of_generatesLocally
    (W : SmallEtale B S hS X.1)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left))
    {I : Type u} [Fintype I] [Unique I]
    (s : I → ToType (((definingIdealSheaf B S hS X Z).toSheafOfModules).val.obj (op W)))
    (hGL : DCAG.SheafOfModules.GeneratesLocally (SmallEtale.topology B S hS X.1)
      ((definingIdealSheaf B S hS X Z).toSheafOfModules).val s) :
    definingIdealAt B S hS X Z (op W) =
      Ideal.span {definingIdealFun B S hS X Z (s default)} := by
  refine le_antisymm (fun t ht ↦ ?_)
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (s default).2))
  obtain ⟨R, hR, hcoef⟩ := hGL W (𝟙 W) ⟨t, ht⟩
  refine mem_span_singleton_of_forall_chartAppTop B S hS W hW
    (definingIdealFun B S hS X Z (s default)) t R hR fun W' g hg ↦ ?_
  obtain ⟨c, hc⟩ := hcoef W' g hg
  rw [Fintype.sum_unique, Category.comp_id] at hc
  exact Ideal.mem_span_singleton'.2 ⟨c default, congrArg Subtype.val hc⟩

/-- If the ideal sheaf of `Z` has a family of generating sections with one member over an affine
étale chart, then the ideal of `Z` on that chart is principal. -/
theorem exists_eq_span_definingIdealAt_of_generatingSections
    (W : SmallEtale B S hS X.1)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left))
    (σ : (((definingIdealSheaf B S hS X Z).toSheafOfModules).over W).GeneratingSections)
    (e : σ.I ≃ Fin 1) :
    ∃ a ∈ definingIdealAt B S hS X Z (op W),
      definingIdealAt B S hS X Z (op W) = Ideal.span {a} := by
  let _ : Unique σ.I := Equiv.unique e
  let _ : Fintype σ.I := Fintype.ofEquiv _ e.symm
  refine ⟨_, ?_, definingIdealAt_eq_span_of_generatesLocally B S hS X Z W hW _
    (DCAG.SheafOfModules.generatesLocally_of_epi W σ.π)⟩
  exact Subtype.property _

end AlgebraicGeometry.Space

end
