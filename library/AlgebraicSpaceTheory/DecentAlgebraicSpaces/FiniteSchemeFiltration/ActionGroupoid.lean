/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FiniteSchemeFiltration/ActionGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Proper.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import Preliminaries.SetTheory.Coverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.SchemeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.FiberPower
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.BoundedPointFibres
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import SchemeTheory.ConstructionsOfSchemes.SigmaPoints
public import SchemeTheory.MorphismsOfSchemes.FiniteCoproduct
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat

/-!
# The action relation of a finite group

Let a finite group `G` act on a scheme `U` over `S`. The two projections of the action relation
`∐_G U ⟶ U` are finite locally free. On the big fppf site of `S`, an action that is free on the
morphisms from nonempty schemes acts nontrivially on fixed residue fields, so that its action
relation is an étale equivalence relation.

## Main results

* `AlgebraicGeometry.Space.isFiniteLocallyFree_actionRelationSource`,
  `AlgebraicGeometry.Space.isFiniteLocallyFree_actionRelationTarget`: the projections are finite
  locally free
* `AlgebraicGeometry.Space.actsNontriviallyOnFixedResidueFields_of_injective`: free actions on the
  big fppf site

## References

* [Stacks Project, Tag 02Z2](https://stacks.math.columbia.edu/tag/02Z2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u v

namespace AlgebraicGeometry.Space

section Relation

variable {S : Scheme.{u}} (U : Over S) (G : Type v) [Small.{u} G]

/-- The source map of the action relation is the identity on each copy of `U`. -/
theorem ι_comp_actionRelationSource (g : G) : Sigma.ι (fun _ : G ↦ U) g ≫ actionRelationSource U G =
    𝟙 U :=
  Sigma.ι_comp_desc _ _

/-- The target map of the action relation is the action of `g` on the copy of `U` with the index
`g`. -/
theorem ι_comp_actionRelationTarget [Group G] (a : G →* Aut U) (g : G) :
    Sigma.ι (fun _ : G ↦ U) g ≫ actionRelationTarget U G a = (a g).asIso.hom :=
  Sigma.ι_comp_desc _ _

/-- Each copy of `U` is an open subscheme of the action relation. -/
theorem isOpenImmersion_ι_actionRelationScheme (g : G) :
    _root_.AlgebraicGeometry.IsOpenImmersion (Sigma.ι (fun _ : G ↦ U) g).left := by
  rw [← Over.forget_map, ← actionRelationUnderlyingIso_inv_ι]
  infer_instance

/-- Every point of the action relation lies in one of the copies of `U`. -/
theorem exists_ι_actionRelationScheme_eq (x : (actionRelationScheme U G).left) :
    ∃ (g : G) (y : U.left), (Sigma.ι (fun _ : G ↦ U) g).left y = x := by
  obtain ⟨g, y, hy⟩ := exists_sigmaι_eq (fun _ : G ↦ U.left)
    ((actionRelationUnderlyingIso U G).hom x)
  refine ⟨g, y, ?_⟩
  have h := congrArg (fun k ↦ k y) (actionRelationUnderlyingIso_inv_ι U G g)
  rw [Scheme.Hom.comp_apply, hy, Scheme.hom_inv_apply] at h
  exact h.symm

/-- A morphism from the action relation of a finite group that is an isomorphism on each copy of `U`
is finite locally free. -/
private theorem isFiniteLocallyFree_left_of_isIso [Finite G] {Y : Over S}
    (f : actionRelationScheme U G ⟶ Y)
    (hf : ∀ g, IsIso (Sigma.ι (fun _ : G ↦ U) g ≫ f)) : IsFiniteLocallyFree f.left := by
  have (g : G) : IsIso (Sigma.ι (fun _ : G ↦ U) g ≫ f).left :=
    have := hf g
    inferInstanceAs (IsIso ((Over.forget S).map (Sigma.ι (fun _ : G ↦ U) g ≫ f)))
  have h : (actionRelationUnderlyingIso U G).inv ≫ f.left =
      Sigma.desc fun g ↦ (Sigma.ι (fun _ : G ↦ U) g ≫ f).left :=
    Sigma.hom_ext _ _ fun g ↦ by
      rw [← Category.assoc, actionRelationUnderlyingIso_inv_ι, Sigma.ι_comp_desc, Over.comp_left,
        Over.forget_map]
  refine (MorphismProperty.cancel_left_of_respectsIso @IsFiniteLocallyFree.{u}
    (actionRelationUnderlyingIso U G).inv f.left).1 ?_
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
  rw [h, isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
  exact ⟨inferInstance, inferInstance, IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance⟩

/-- The source map of the action relation of a finite group is finite locally free. -/
theorem isFiniteLocallyFree_actionRelationSource [Finite G] : IsFiniteLocallyFree
    (actionRelationSource U G).left :=
  isFiniteLocallyFree_left_of_isIso U G _ fun g ↦ by
    rw [ι_comp_actionRelationSource]
    infer_instance

/-- The target map of the action relation of a finite group is finite locally free. -/
theorem isFiniteLocallyFree_actionRelationTarget [Group G] [Finite G] (a : G →* Aut U) :
    IsFiniteLocallyFree (actionRelationTarget U G a).left :=
  isFiniteLocallyFree_left_of_isIso U G _ fun g ↦ by
    rw [ι_comp_actionRelationTarget]
    infer_instance

end Relation

/-- Let a group act on a scheme `U` of the big fppf site of `S`, freely on the morphisms from
nonempty schemes to `U`. Then every element different from `1` that fixes a point acts nontrivially
on the residue field of that point. -/
theorem actsNontriviallyOnFixedResidueFields_of_injective (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (U : BigFppfOver B S hS) (G : Type v) [Group G] (a : G →* Aut U)
    (hfree : ∀ (T : BigFppfOver B S hS) (g : T ⟶ U), Nonempty
      ((BigFppfOver.toScheme B S hS).obj T) →
      Function.Injective fun σ ↦ g ≫ (a σ).asIso.hom) :
    ActsNontriviallyOnFixedResidueFields ((Over.post B.inclusion).obj U) G
      (((Over.post B.inclusion).mapAut U).comp a) := by
  intro σ x hx hσ hres
  let Y : Scheme.{u} := (BigFppfOver.toScheme B S hS).obj U
  have hk : B.Contains (Spec (Y.residueField x)) :=
    Scheme.size_lt_of_mono_quasiCompact (Y.fromSpecResidueField x) U.left.property
  let z : B.obj hk ⟶ U.left := ⟨Y.fromSpecResidueField x⟩
  let T : BigFppfOver B S hS := Over.mk (z ≫ U.hom)
  let g : T ⟶ U := Over.homMk z
  have hfixed : Y.fromSpecResidueField x ≫ (BigFppfOver.toScheme B S hS).map (a σ).asIso.hom =
      Y.fromSpecResidueField x := by
    have hmap := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField
      (f := (((Over.post B.inclusion).mapAut U).comp a σ).asIso.hom.left) x
    rw [hres] at hmap
    exact hmap.symm.trans (Y.residueFieldCongr_fromSpecResidueField hx)
  have hg : g ≫ (a σ).asIso.hom = g := (BigFppfOver.toScheme B S hS).map_injective hfixed
  refine hσ (hfree T g (inferInstanceAs (Nonempty (Spec (Y.residueField x)))) (hg.trans ?_))
  simp only [map_one]
  exact (Category.comp_id g).symm

end AlgebraicGeometry.Space

end
