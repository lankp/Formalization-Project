/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct

/-!
# Coproducts in the big fppf site and their representable sheaves

A big fppf site contains the disjoint union of a family of its schemes if the index type is
countable, or more generally of cardinality below the cofinality of the size cutoff.  The sheaf
represented by a coproduct in the big fppf site of `S` is the coproduct of the represented sheaves.

## Main definitions

* `AlgebraicGeometry.BigFppfSite.AdmitsCoproductIndex`: the condition on the index type.
* `AlgebraicGeometry.BigFppfOver.sigmaObj`, `AlgebraicGeometry.BigFppfOver.sigmaIncl`: the disjoint
  union in the big fppf site of `S`, and its inclusions.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_sigma`: the site contains the disjoint union.
* `AlgebraicGeometry.BigFppfOver.isColimitSigmaCofan`: the disjoint union is a coproduct in the
  site.
* `AlgebraicGeometry.BigFppfOver.isColimitYonedaCofan`: the sheaf represented by a coproduct is
  the coproduct of the represented sheaves.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u v

namespace AlgebraicGeometry

/-- The disjoint union of a family of schemes of the big fppf site `B` indexed by the `u`-small
type `I` lies in `B`, since the cardinality of `I` is below the cofinality of the cutoff of `B`. -/
class BigFppfSite.AdmitsCoproductIndex (B : BigFppfSite.{u}) (I : Type v)
    [Small.{u} I] : Prop where
  /-- The cardinality of the index type is below the cofinality of the cutoff. -/
  mk_shrink_lt_cutoff_cof : #(Shrink.{u} I) < B.cutoff.ord.cof

/-- Countable index types satisfy `AlgebraicGeometry.BigFppfSite.AdmitsCoproductIndex`. -/
instance BigFppfSite.admitsCoproductIndex_of_countable (B : BigFppfSite.{u}) (I : Type v)
    [Small.{u} I] [Countable I] : B.AdmitsCoproductIndex I :=
  have _ : Countable (Shrink.{u} I) := (equivShrink.{u} I).symm.injective.countable
  ⟨Cardinal.mk_le_aleph0.trans_lt B.aleph0_lt_cutoff_cof⟩

/-- A big fppf site contains the disjoint union of a family of its schemes, if the cardinality of
the index type is below the cofinality of the cutoff. -/
theorem BigFppfSite.contains_sigma (B : BigFppfSite.{u}) {I : Type v} [Small.{u} I]
    [h : B.AdmitsCoproductIndex I] (X : I → Scheme.{u}) (hX : ∀ i, B.Contains (X i)) :
    B.Contains (∐ X) := by
  have hI : #(Shrink.{u} I) < B.cutoff.ord.cof := h.mk_shrink_lt_cutoff_cof
  let Y : Shrink.{u} I → Scheme.{u} := fun k ↦ X ((equivShrink.{u} I).symm k)
  have hcut : max (max ℵ₀ #(Shrink.{u} I)) (⨆ k, (Y k).size) < B.cutoff :=
    max_lt (max_lt B.aleph0_lt_cutoff (hI.trans_le (Ordinal.cof_ord_le _)))
      (Cardinal.iSup_lt_of_lt_cof_ord hI fun k ↦ hX _)
  have hY : (∐ Y).size ≤ max (max ℵ₀ #(Shrink.{u} I)) (⨆ k, (Y k).size) :=
    schemeSize_coproduct_le Y _ ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
      fun k ↦ (le_ciSup Cardinal.bddAbove_of_small k).trans (le_max_right _ _)
  have e : (∐ X) ≅ ∐ Y :=
    Sigma.whiskerEquiv (equivShrink.{u} I) fun i ↦ eqToIso (by simp [Y])
  change (∐ X).size < B.cutoff
  rw [Scheme.size_congr e]
  exact hY.trans_lt hcut

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {I : Type v} [Small.{u} I] [B.AdmitsCoproductIndex I] (U : I → BigFppfOver B S hS)

/-- The big fppf site contains the disjoint union of the schemes `U i`. -/
theorem contains_sigma_toScheme :
    B.Contains (∐ fun i ↦ (toScheme B S hS).obj (U i)) :=
  B.contains_sigma _ fun i ↦ (U i).left.property

/-- The disjoint union of objects `U i` of the big fppf site of `S`. -/
noncomputable def sigmaObj : BigFppfOver B S hS :=
  Over.mk (B.inclusion.preimage (X := B.obj (contains_sigma_toScheme B S hS U))
    (Y := B.obj hS) (Sigma.desc fun i ↦ B.inclusion.map (U i).hom))

/-- The inclusion of `U i` into the disjoint union of objects `U i` of the big fppf site of `S`. -/
noncomputable def sigmaIncl (i : I) : U i ⟶ sigmaObj B S hS U :=
  Over.homMk (B.inclusion.preimage (X := (U i).left)
    (Y := B.obj (contains_sigma_toScheme B S hS U))
    (Sigma.ι (fun i ↦ (toScheme B S hS).obj (U i)) i)) (by
    apply B.inclusion.map_injective
    change B.inclusion.map (B.inclusion.preimage (X := (U i).left)
        (Y := B.obj (contains_sigma_toScheme B S hS U))
        (Sigma.ι (fun i ↦ (toScheme B S hS).obj (U i)) i) ≫
      B.inclusion.preimage (X := B.obj (contains_sigma_toScheme B S hS U)) (Y := B.obj hS)
        (Sigma.desc fun i ↦ B.inclusion.map (U i).hom)) = _
    rw [Functor.map_comp, B.inclusion.map_preimage, B.inclusion.map_preimage]
    exact Sigma.ι_comp_desc _ i)

/-- The inclusion of `U i` into the disjoint union, as a morphism of schemes. -/
theorem toScheme_map_sigmaIncl (i : I) :
    (toScheme B S hS).map (sigmaIncl B S hS U i) =
      Sigma.ι (fun i ↦ (toScheme B S hS).obj (U i)) i :=
  B.inclusion.map_preimage _

/-- The disjoint union of objects `U i` of the big fppf site of `S`, as a cofan. -/
noncomputable def sigmaCofan : Cofan U := Cofan.mk (sigmaObj B S hS U) (sigmaIncl B S hS U)

/-- The disjoint union of objects `U i` of the big fppf site of `S` is their coproduct in the site.
-/
noncomputable def isColimitSigmaCofan : IsColimit (sigmaCofan B S hS U) :=
  let h := coproductIsCoproduct fun i ↦ (toScheme B S hS).obj (U i)
  let d (t : Cofan U) : (sigmaObj B S hS U).left ⟶ t.pt.left :=
    B.inclusion.preimage (h.desc (Cofan.mk _ fun i ↦ (toScheme B S hS).map (t.inj i)))
  have hom_ext {Z : B.Schemes} {f g : (sigmaObj B S hS U).left ⟶ Z}
      (hfg : ∀ i, (sigmaIncl B S hS U i).left ≫ f = (sigmaIncl B S hS U i).left ≫ g) : f = g :=
    B.inclusion.map_injective (Cofan.IsColimit.hom_ext h _ _ fun i ↦ by
      refine ((congrArg (· ≫ _) (toScheme_map_sigmaIncl B S hS U i)).symm.trans ?_).trans
        (congrArg (· ≫ _) (toScheme_map_sigmaIncl B S hS U i))
      exact (B.inclusion.map_comp _ _).symm.trans
        ((congrArg B.inclusion.map (hfg i)).trans (B.inclusion.map_comp _ _)))
  have fac (t : Cofan U) (i : I) : (sigmaIncl B S hS U i).left ≫ d t = (t.inj i).left :=
    B.inclusion.map_injective ((B.inclusion.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (toScheme_map_sigmaIncl B S hS U i) (B.inclusion.map_preimage _)).trans
        (Cofan.IsColimit.fac h _ i)))
  Cofan.IsColimit.mk _
    (fun t ↦ Over.homMk (d t) (hom_ext fun i ↦
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.pt.hom) (fac t i)).trans
        ((Over.w (t.inj i)).trans (Over.w (sigmaIncl B S hS U i)).symm))))
    (fun t i ↦ Over.OverMorphism.ext (fac t i))
    fun t m hm ↦ Over.OverMorphism.ext (hom_ext fun i ↦
      (congrArg CommaMorphism.left (hm i)).trans (fac t i).symm)

omit [Small.{u} I] [B.AdmitsCoproductIndex I] in
/-- Let `V` be the coproduct of objects `U i` in the big fppf site of `S`.  Then the sheaf
represented by `V` is the coproduct of the sheaves represented by the `U i`. -/
noncomputable def isColimitYonedaCofan {V : BigFppfOver B S hS} (j : ∀ i, U i ⟶ V)
    (hV : IsColimit (Cofan.mk V j)) :
    IsColimit (Cofan.mk ((BigFppfOver.topology B S hS).yoneda.obj V)
      fun i ↦ (BigFppfOver.topology B S hS).yoneda.map (j i)) :=
  have hoi := isOpenImmersion_toScheme_map_cofan hV
  have (i : I) : Mono ((Cofan.mk V j).inj i) :=
    (toScheme B S hS).mono_of_mono_map (inferInstanceAs (Mono ((toScheme B S hS).map (j i))))
  (BigFppfOver.topology B S hS).isColimitCofanMkYoneda U (c := Cofan.mk V j)
    (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS j hoi fun x ↦
      Set.mem_iUnion.1 ((iUnion_range_toScheme_map_cofan hV).symm ▸ Set.mem_univ x))
    (bot_mem_topology_of_isInitial B S hS) fun {i i'} hii' Y a b hab ↦ by
      have hY : IsEmpty ((toScheme B S hS).obj Y) := ⟨fun y ↦
        ne_toScheme_map_cofan hV hii' ((toScheme B S hS).map a y) ((toScheme B S hS).map b y) (by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp,
            ← Functor.map_comp]
          exact congrArg (fun f ↦ (toScheme B S hS).map f y) hab)⟩
      exact ⟨Over.isInitialOfIsInitialLeft (Y := Y)
        (BigFppfSite.isInitialOfInclusion B (isInitial_iff_isEmpty.2 hY).some)⟩

end BigFppfOver

end AlgebraicGeometry
