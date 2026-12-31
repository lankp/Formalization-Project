/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleIsoCongr
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeCostructuredArrow
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceFinitePresentation

/-!
# Modules on an algebraic space over a larger base

Let `g : T ⟶ S` be a morphism of the site, `X` an algebraic space over `T` and `Λ X` the
same space over `S`.  The étale charts of `X` and of `Λ X` are the same schemes.  So the small étale
sites are equivalent, with their topologies and structure sheaves, and so are the categories of
modules.

## Main definitions

* `Space.SmallEtale.relocalize`: the equivalence of the small étale sites.
* `Space.relocalizeModulesEquivalence`: the equivalence of `Mod(𝒪_X)` and `Mod(𝒪_(Λ X))`.

## Main results

* `Space.isEtaleChart_relocalizeChart_iff`: a chart of `X` is étale if and only if the one of `Λ X`
  is.
* `Space.isFinitePresentation_relocalizeModulesEquivalence_functor`,
  `Space.isFinitePresentation_relocalizeModulesEquivalence_inverse`: both functors preserve finite
  presentation.

## Implementation notes

The inverse of `Space.relocalizeModulesEquivalence` is the direct image along
`SmallEtale.relocalize`.  Its functor is isomorphic to the direct image along the inverse of
`SmallEtale.relocalize` (`Space.relocalizeModulesEquivalenceSymmFunctorIso`).

## References

* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS) (X : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u)

/-- The functor `Over.map g` does not change whether a morphism is étale. -/
private lemma etale_overMap_iff {a b : BigFppfOver B T hT} (k : a ⟶ b) :
    MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) ((Over.map g).map k) ↔
      MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B T hT) k :=
  Iff.rfl

private instance : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).RespectsIso := by
  have : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact MorphismProperty.RespectsIso.inverseImage _ _

/-- A chart of `X` is étale if and only if the corresponding chart of `Λ X` is. -/
theorem isEtaleChart_relocalizeChart_iff (hX : IsAlgebraicSpace B T hT X)
    (A : CostructuredArrow yoneda X) :
    IsEtaleChart B S hS ((OverShriek.relocalizePresheafFunctor g).obj X)
        ((OverShriek.relocalizeChart g X).obj A) ↔ IsEtaleChart B T hT X A := by
  change MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))
      (yonedaEquiv.symm (OverShriek.relocalizeChartSection g X A)) ↔ _
  rw [OverShriek.relocalizeChart_hom, ← OverShriek.relocalizeYonedaFactorIso_hom]
  refine (MorphismProperty.cancel_left_of_respectsIso _ _ _).trans
    ⟨OverShriek.presheaf_of_presheaf_map_relocalize g (fun k ↦ (etale_overMap_iff B hT hS g k).1)
      (Functor.relativelyRepresentable.diag_iff.mp hX.diagonal_representable A.hom),
    OverShriek.presheaf_map_relocalize g (fun k ↦ (etale_overMap_iff B hT hS g k).2)⟩

namespace SmallEtale

variable (hX : IsAlgebraicSpace B T hT X)

/-- The equivalence of the small étale sites of `X` and of `Λ X`. -/
noncomputable def relocalize :
    SmallEtale B T hT X ≌ SmallEtale B S hS ((OverShriek.relocalizePresheafFunctor g).obj X) :=
  Equivalence.congrFullSubcategory (OverShriek.relocalizeChartEquivalence g X)
    (funext fun A ↦ propext (isEtaleChart_relocalizeChart_iff B hT hS g X hX A))

/-- An equivalence of small étale sites which preserves covering families is cover preserving. -/
private theorem coverPreserving_of_isCovering {T' S' : Scheme.{u}} {hT' : B.Contains T'}
    {hS' : B.Contains S'}
    {Y : (BigFppfOver B T' hT')ᵒᵖ ⥤ Type u} {Z : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u}
    (F : SmallEtale B T' hT' Y ⥤ SmallEtale B S' hS' Z) [F.IsEquivalence]
    (hF : ∀ {A} (E : PreZeroHypercover.{u + 1} A), IsCovering B T' hT' Y ⟨A, E⟩ →
      IsCovering B S' hS' Z ⟨F.obj A, E.map F⟩) :
    CoverPreserving (topology B T' hT' Y) (topology B S' hS' Z) F := by
  refine coverPreserving_of_generators F (precoverage B T' hT' Y) _ ?_
  intro A R hR
  obtain ⟨E, rfl, hE⟩ := (mem_precoverage_iff B T' hT' Y).mp hR
  rw [← Sieve.generate_map_eq_functorPushforward]
  refine Precoverage.generate_mem_toGrothendieck ?_
  refine (mem_precoverage_iff B S' hS' Z).2 ⟨E.map F, ?_, hF E hE⟩
  simp [PreZeroHypercover.presieve₀_map]

/-- The equivalence is cover preserving. -/
theorem relocalize_functor_coverPreserving :
    CoverPreserving (topology B T hT X) (topology B S hS _)
      (relocalize B hT hS g X hX).functor :=
  coverPreserving_of_isCovering B _ fun _ ↦ id

/-- The inverse is cover preserving. -/
theorem relocalize_inverse_coverPreserving :
    CoverPreserving (topology B S hS _) (topology B T hT X)
      (relocalize B hT hS g X hX).inverse :=
  coverPreserving_of_isCovering B _ fun _ ↦ id

/-- The inverse is cocontinuous. -/
instance relocalize_inverse_isCocontinuous :
    (relocalize B hT hS g X hX).inverse.IsCocontinuous (topology B S hS _) (topology B T hT X) :=
  (((relocalize B hT hS g X hX).symm).toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
    (relocalize_functor_coverPreserving B hT hS g X hX)

/-- The equivalence is cocontinuous. -/
instance relocalize_functor_isCocontinuous :
    (relocalize B hT hS g X hX).functor.IsCocontinuous (topology B T hT X) (topology B S hS _) :=
  ((relocalize B hT hS g X hX).toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
    (relocalize_inverse_coverPreserving B hT hS g X hX)

/-- The equivalence is continuous. -/
instance relocalize_functor_isContinuous :
    (relocalize B hT hS g X hX).functor.IsContinuous (topology B T hT X) (topology B S hS _) :=
  Functor.isContinuous_iff_coverPreserving.2 (relocalize_functor_coverPreserving B hT hS g X hX)

/-- The inverse is continuous. -/
instance relocalize_inverse_isContinuous :
    (relocalize B hT hS g X hX).inverse.IsContinuous (topology B S hS _) (topology B T hT X) :=
  Functor.isContinuous_iff_coverPreserving.2 (relocalize_inverse_coverPreserving B hT hS g X hX)

/-- The equivalence is a dense subsite. -/
instance relocalize_functor_isDenseSubsite :
    (relocalize B hT hS g X hX).functor.IsDenseSubsite (topology B T hT X) (topology B S hS _) :=
  Equivalence.isDenseSubsite_functor_of_isCocontinuous _ _ (relocalize B hT hS g X hX)

/-- The inverse is a dense subsite. -/
instance relocalize_inverse_isDenseSubsite :
    (relocalize B hT hS g X hX).inverse.IsDenseSubsite (topology B S hS _) (topology B T hT X) :=
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _ (relocalize B hT hS g X hX)

end SmallEtale

variable (hX : IsAlgebraicSpace B T hT X)

include hX in
/-- `Λ X` is an algebraic space over `S`. -/
theorem isAlgebraicSpace_relocalize' :
    IsAlgebraicSpace B S hS ((OverShriek.relocalizePresheafFunctor g).obj X) :=
  isAlgebraicSpace_relocalize B (B.obj hT) (B.obj hS) g X hX

/-- The structure sheaf of `Λ X`, a sheaf of rings for the small étale topology. -/
noncomputable abbrev relocalizeRingSheaf :
    Sheaf (SmallEtale.topology B S hS ((OverShriek.relocalizePresheafFunctor g).obj X))
      RingCat.{u} :=
  (DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS _ (isAlgebraicSpace_relocalize' B hT hS g X hX)).O)

/-- The equivalence of `Mod(𝒪_X)` and `Mod(𝒪_(Λ X))`. -/
noncomputable def relocalizeModulesEquivalence :
    Modules.{u, u} B T hT X hX ≌
      Modules.{u, u} B S hS ((OverShriek.relocalizePresheafFunctor g).obj X)
        (isAlgebraicSpace_relocalize' B hT hS g X hX) :=
  (DCAG.SheafOfModules.reindexEquivalence (J' := SmallEtale.topology B T hT X)
    (SmallEtale.relocalize B hT hS g X hX) (relocalizeRingSheaf B hT hS g X hX)).symm

/-- `Type u` has the limits of the direct image along the inverse. -/
instance hasLimitsOfShape_structuredArrow_relocalize_inverse
    (W : (SmallEtale B T hT X)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow W (SmallEtale.relocalize B hT hS g X hX).inverse.op)
      (Type u) :=
  have : EssentiallySmall.{u}
      (StructuredArrow W (SmallEtale.relocalize B hT hS g X hX).inverse.op) := inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The inverse is a morphism of sites. -/
instance relocalize_inverse_isMorphismOfSites :
    IsMorphismOfSites.{u} (SmallEtale.relocalize B hT hS g X hX).inverse
      (SmallEtale.topology B S hS _) (SmallEtale.topology B T hT X) :=
  IsMorphismOfSites.ofIsDenseSubsite _

/-- The inverse equivalence preserves finite presentation. -/
theorem isFinitePresentation_relocalizeModulesEquivalence_inverse
    (M : Modules.{u, u} B S hS ((OverShriek.relocalizePresheafFunctor g).obj X)
      (isAlgebraicSpace_relocalize' B hT hS g X hX)) (hM : M.IsFinitePresentation) :
    ((relocalizeModulesEquivalence B hT hS g X hX).inverse.obj M).IsFinitePresentation :=
  DCAG.SheafOfModules.isFinitePresentation_reindexEquivalence_functor_obj
    (SmallEtale.topology B T hT X)
    (SmallEtale.relocalize B hT hS g X hX) (structureSheaf B S hS _
      (isAlgebraicSpace_relocalize' B hT hS g X hX)) M hM

/-- The structure sheaf maps the unit of the equivalence to the identity. -/
theorem structurePresheaf_map_relocalize_unitInv (U : SmallEtale B T hT X) :
    (structurePresheaf B T hT X).map ((SmallEtale.relocalize B hT hS g X hX).unitInv.app U).op =
      𝟙 _ := by
  change Scheme.Γ.map (𝟙 _).op = 𝟙 _
  rw [op_id, Scheme.Γ.map_id]

/-- The functor of the symmetric equivalence is continuous. -/
instance relocalize_symm_functor_isContinuous :
    (SmallEtale.relocalize B hT hS g X hX).symm.functor.IsContinuous
      (SmallEtale.topology B S hS _) (SmallEtale.topology B T hT X) :=
  inferInstanceAs ((SmallEtale.relocalize B hT hS g X hX).inverse.IsContinuous _ _)

/-- The inverse of the symmetric equivalence is continuous. -/
instance relocalize_symm_inverse_isContinuous :
    (SmallEtale.relocalize B hT hS g X hX).symm.inverse.IsContinuous
      (SmallEtale.topology B T hT X) (SmallEtale.topology B S hS _) :=
  inferInstanceAs ((SmallEtale.relocalize B hT hS g X hX).functor.IsContinuous _ _)

/-- The inverse of the symmetric equivalence is a dense subsite. -/
instance relocalize_symm_inverse_isDenseSubsite :
    (SmallEtale.relocalize B hT hS g X hX).symm.inverse.IsDenseSubsite
      (SmallEtale.topology B T hT X) (SmallEtale.topology B S hS _) :=
  inferInstanceAs ((SmallEtale.relocalize B hT hS g X hX).functor.IsDenseSubsite _ _)

/-- The structure sheaf of `X`, a sheaf of rings for the small étale topology. -/
noncomputable abbrev relocalizeBaseRingSheaf :
    Sheaf (SmallEtale.topology B T hT X) RingCat.{u} :=
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B T hT X hX).O)

/-- The morphism of sheaves of rings of the symmetric equivalence is the identity. -/
theorem reindexBackSharp_relocalize_symm :
    DCAG.SheafOfModules.reindexBackSharp (J := SmallEtale.topology B T hT X)
        (J' := SmallEtale.topology B S hS _) (SmallEtale.relocalize B hT hS g X hX).symm
        (relocalizeBaseRingSheaf B hT X hX) = 𝟙 (relocalizeBaseRingSheaf B hT X hX) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
  change (forget₂ CommRingCat RingCat).map ((structurePresheaf B T hT X).map
    ((SmallEtale.relocalize B hT hS g X hX).unitInv.app U.unop).op) = 𝟙 _
  rw [structurePresheaf_map_relocalize_unitInv]
  exact (forget₂ CommRingCat RingCat).map_id _

/-- The equivalence of `Mod(𝒪_X)` and `Mod(𝒪_(Λ X))` whose functor is the direct image along the
inverse of `SmallEtale.relocalize`. -/
noncomputable def relocalizeModulesEquivalenceSymm :
    Modules.{u, u} B T hT X hX ≌
      Modules.{u, u} B S hS ((OverShriek.relocalizePresheafFunctor g).obj X)
        (isAlgebraicSpace_relocalize' B hT hS g X hX) :=
  DCAG.SheafOfModules.reindexEquivalence (J' := SmallEtale.topology B S hS _)
    (SmallEtale.relocalize B hT hS g X hX).symm (relocalizeBaseRingSheaf B hT X hX)

/-- The two equivalences have the same inverse. -/
theorem relocalizeModulesEquivalenceSymm_inverse :
    (relocalizeModulesEquivalenceSymm B hT hS g X hX).inverse =
      (relocalizeModulesEquivalence B hT hS g X hX).inverse := by
  exact congrArg (fun φ ↦ SheafOfModules.pushforward φ)
    (reindexBackSharp_relocalize_symm B hT hS g X hX)

/-- The two equivalences have isomorphic functors. -/
noncomputable def relocalizeModulesEquivalenceSymmFunctorIso :
    (relocalizeModulesEquivalenceSymm B hT hS g X hX).functor ≅
      (relocalizeModulesEquivalence B hT hS g X hX).functor :=
  Adjunction.leftAdjointUniq (relocalizeModulesEquivalenceSymm B hT hS g X hX).toAdjunction
    ((relocalizeModulesEquivalence B hT hS g X hX).toAdjunction.ofNatIsoRight
      (eqToIso (relocalizeModulesEquivalenceSymm_inverse B hT hS g X hX).symm))

/-- `Type u` has the limits of the direct image along the equivalence. -/
instance hasLimitsOfShape_structuredArrow_relocalize_functor
    (W : (SmallEtale B S hS ((OverShriek.relocalizePresheafFunctor g).obj X))ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow W (SmallEtale.relocalize B hT hS g X hX).symm.inverse.op)
      (Type u) :=
  have : EssentiallySmall.{u}
      (StructuredArrow W (SmallEtale.relocalize B hT hS g X hX).symm.inverse.op) := inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The inverse of the symmetric equivalence is a morphism of sites. -/
instance relocalize_symm_inverse_isMorphismOfSites :
    IsMorphismOfSites.{u} (SmallEtale.relocalize B hT hS g X hX).symm.inverse
      (SmallEtale.topology B T hT X) (SmallEtale.topology B S hS _) :=
  IsMorphismOfSites.ofIsDenseSubsite _

/-- The equivalence preserves finite presentation. -/
theorem isFinitePresentation_relocalizeModulesEquivalence_functor
    (N : Modules.{u, u} B T hT X hX) (hN : N.IsFinitePresentation) :
    ((relocalizeModulesEquivalence B hT hS g X hX).functor.obj N).IsFinitePresentation :=
  DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso
    ((relocalizeModulesEquivalenceSymmFunctorIso B hT hS g X hX).app N)
    (DCAG.SheafOfModules.isFinitePresentation_reindexEquivalence_functor_obj
      (SmallEtale.topology B S hS _)
      (SmallEtale.relocalize B hT hS g X hX).symm (structureSheaf B T hT X hX) N hN)

end AlgebraicGeometry.Space
