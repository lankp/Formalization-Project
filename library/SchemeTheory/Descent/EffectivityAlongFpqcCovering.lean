/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EffectivityAlongFpqcCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.CanonicalDatumAlongRefinement
public import SchemeTheory.Descent.Germs.PullbackCompatibility
public import SchemeTheory.Descent.PullbackFullyFaithful.SourceFullyFaithful
public import SchemeTheory.TopologiesOnSchemes.Fpqc.DisjointUnion
public import SchemeTheory.TopologiesOnSchemes.Fpqc.StandardRefinement

/-!
# Effectivity of descent data along a refinement by an fpqc covering

Let `U` be a refinement of a family `V` of morphisms of schemes with target `S`.  If `U` is an fpqc
covering, the pullback of descent data from `V` to `U` is fully faithful, and a descent datum is
effective if its pullback is effective.  No condition on `V` is needed.

## Main results

* `AlgebraicGeometry.DescentData.pullbackFunctor_fullyFaithful_of_fpqcRefiningFamily`: full
  faithfulness.
* `AlgebraicGeometry.DescentData.isFamilyEffective_of_refinement_of_fpqcRefiningFamily`: descent of
  effectivity.
* `AlgebraicGeometry.DescentData.isFamilyEffective_of_finiteAffineFlat`: over an affine base,
  effectivity for finite flat coverings by affine schemes implies effectivity for fpqc coverings.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 023X](https://stacks.math.columbia.edu/tag/023X)
* [Stacks Project, Tag 02VZ](https://stacks.math.columbia.edu/tag/02VZ)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 040I](https://stacks.math.columbia.edu/tag/040I)
* [Stacks Project, Tag 040K](https://stacks.math.columbia.edu/tag/040K)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

namespace DescentData

open MorphismOfSchemeFamilies

variable {S : Scheme.{u}} {U V : PreZeroHypercover.{u} S}

/-- The morphism between the coproducts of two families induced by a refinement lies over the
base. -/
lemma coproductHom_comp_sigmaDesc (α : U.HomOver V (𝟙 S)) :
    (ofRefinement α).coproductHom ≫ Sigma.desc V.f = Sigma.desc U.f := by
  simpa using (ofRefinement α).coproductHom_comp

/-- If the family `U` is an fpqc covering and refines `V`, the pullback of descent data from `V`
to `U` is fully faithful. -/
theorem pullbackFunctor_fullyFaithful_of_fpqcRefiningFamily (α : U.HomOver V (𝟙 S))
    (hU : Presieve.ofArrows U.X U.f ∈ Scheme.fpqcPrecoverage S) :
    Nonempty (MorphismOfSchemeFamilies.pullbackFunctor
      (ofRefinement α)).functor.FullyFaithful := by
  have hsingle : Presieve.singleton (Sigma.desc U.f) ∈ Scheme.fpqcPrecoverage S :=
    (ofArrows_mem_fpqcPrecoverage_iff_singleton_sigmaDesc_mem U.X U.f).mp hU
  obtain ⟨hG⟩ := pullbackFunctor_fullyFaithful_of_source_fpqc (Sigma.desc U.f)
    (Sigma.desc V.f) (ofRefinement α).coproductHom (coproductHom_comp_sigmaDesc α) hsingle
  have hcomp : ((familyCoproductEquivalence V.f).equivalence.functor ⋙
      (pullbackFunctor (Sigma.desc V.f) (Sigma.desc U.f) (𝟙 S)
        (ofRefinement α).coproductHom
        (ofRefinement α).coproductHom_comp).functor).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful _).comp hG
  exact ⟨Functor.FullyFaithful.ofCompFaithful
    (hcomp.ofIso (pullbackCompatibility (ofRefinement α)).iso)⟩

/-- If the family `U` is an fpqc covering and refines `V`, a descent datum relative to `V` whose
pullback to `U` is effective is effective. -/
theorem isFamilyEffective_of_refinement_of_fpqcRefiningFamily (α : U.HomOver V (𝟙 S))
    (hU : Presieve.ofArrows U.X U.f ∈ Scheme.fpqcPrecoverage S) {D : DescentData V.f}
    (h : ((MorphismOfSchemeFamilies.pullbackFunctor
      (ofRefinement α)).functor.obj D).IsFamilyEffective) :
    D.IsFamilyEffective :=
  have ⟨hff⟩ := pullbackFunctor_fullyFaithful_of_fpqcRefiningFamily α hU
  isFamilyEffective_of_pullback_of_refinement α hff h

/-- Let `P` be a property of morphisms stable under base change and `S` an affine scheme. If all
descent data with components in `P` for finite flat fpqc coverings of `S` by affine schemes are
effective, so are those for every fpqc covering of `S`. -/
theorem isFamilyEffective_of_finiteAffineFlat {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [IsAffine S]
    (h𝒰 : Presieve.ofArrows V.X V.f ∈ Scheme.fpqcPrecoverage S)
    (H : ∀ 𝒱 : PreZeroHypercover.{u} S, Finite 𝒱.I₀ → (∀ k, IsAffine (𝒱.X k)) →
      (∀ k, Flat (𝒱.f k)) → Presieve.ofArrows 𝒱.X 𝒱.f ∈ Scheme.fpqcPrecoverage S →
      ∀ E : DescentData 𝒱.f, (∀ k, P (E.obj k).hom) → E.IsFamilyEffective)
    (D : DescentData V.f) (hP : ∀ i, P (D.obj i).hom) :
    D.IsFamilyEffective := by
  obtain ⟨𝒱, φ, hfin, hfpqc, -⟩ :=
    exists_finite_affineCover_flat_hom_of_mem_fpqcPrecoverage V h𝒰
  let W : PreZeroHypercover.{u} S := 𝒱.cover.toPreZeroHypercover
  let α : W.HomOver V (𝟙 S) := (PreZeroHypercover.homOverIdEquivHom W V).symm φ
  refine isFamilyEffective_of_refinement_of_fpqcRefiningFamily α hfpqc
    (H W hfin (fun k ↦ show IsAffine (Spec (𝒱.X k)) from inferInstance)
      (fun k ↦ show Flat (𝒱.f k) from 𝒱.map_prop k) hfpqc _ fun k ↦ ?_)
  rw [(MorphismOfSchemeFamilies.pullbackFunctor (ofRefinement α)).obj_eq D]
  exact MorphismProperty.baseChange_obj (α.h₀ k) (D.obj (α.s₀ k)) (hP _)

end DescentData

end AlgebraicGeometry

end

end
