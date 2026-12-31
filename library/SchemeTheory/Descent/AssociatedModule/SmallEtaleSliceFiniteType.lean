/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleSliceFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeOnASlice
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSiteInternalHom

/-!
# Descent of finite type along `S_étale ⟶ S_Zar` over an open

Let `S` be a scheme, `V` an open of `S` and `𝓕` a sheaf of `𝒪_S`-modules. If the associated module
of `𝓕` on the small étale site is of finite type over `V`, then `𝓕` is of finite type over `V`.

## Main results

* `AlgebraicGeometry.SmallEtale.exists_opens_generates_of_isFiniteType_over_associatedModule`: every
  point of `V` has a neighbourhood `W ≤ V` over which finitely many sections generate `𝓕`.
* `AlgebraicGeometry.SmallEtale.isFiniteType_over_of_isFiniteType_over_associatedModule`: the
  restriction of `𝓕` to `V` is of finite type.

## References

* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
* [Stacks Project, Tag 08HD](https://stacks.math.columbia.edu/tag/08HD)
* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u d d'

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A slice of the small étale site of `S` is essentially `u`-small. -/
instance essentiallySmall_smallEtaleOver (X : SmallEtale B S hS) :
    EssentiallySmall.{u} (Over X) :=
  (essentiallySmall_congr (CostructuredArrow.toOver (𝟭 (SmallEtale B S hS)) X).asEquivalence).mp
    inferInstance

/-- Abelian presheaves on an iterated slice of the small étale site of `S` have a left exact
sheafification. -/
instance hasSheafify_smallEtaleOverOver (X : SmallEtale B S hS) (W : Over X) :
    HasSheafify (((topology B S hS).over X).over W) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The weak equivalences of abelian presheaves on an iterated slice of the small étale site of
`S` are the locally bijective morphisms. -/
instance wEqualsLocallyBijective_smallEtaleOverOver (X : SmallEtale B S hS) (W : Over X) :
    (((topology B S hS).over X).over W).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- Suppose that the associated module of `𝓕` is of finite type over the open `V` of `S`. Then
every point of `V` has an open neighbourhood `W ≤ V` over which finitely many sections generate
`𝓕`. -/
theorem exists_opens_generates_of_isFiniteType_over_associatedModule (V : S.Opens)
    (𝓕 : SheafOfModules.{u} S.ringCatSheaf)
    (h : SheafOfModules.IsFiniteType
      (((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕).over
        ((opensToSmallEtale B S hS).obj V)))
    (x : ↥S) (hx : x ∈ V) :
    ∃ W : S.Opens, W ≤ V ∧ x ∈ W ∧ ∃ (m : ℕ) (r : Fin m → 𝓕.val.obj (op W)),
      PresheafOfModules.Generates (Opens.grothendieckTopology ↥S) 𝓕.val r := by
  obtain ⟨T, hT, hTgen⟩ :=
    DCAG.SheafOfModules.exists_covering_sieve_finite_generators_of_isFiniteType_over
      (structureSheaf B S hS)
      ((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕)
      ((opensToSmallEtale B S hS).obj V) h
  obtain ⟨Z, g, hg, w, hwx⟩ := exists_mem_arrows_mem_range B S hS hT
    (⟨x, hx⟩ : (toScheme B S hS).obj ((opensToSmallEtale B S hS).obj V))
  obtain ⟨σ, hσ⟩ := hTgen g hg
  obtain ⟨n, s, hs⟩ := DCAG.SheafOfModules.exists_generates_of_hasFiniteGlobalGenerators_over
    ((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕) Z
    (DCAG.SheafOfModules.hasFiniteGlobalGenerators_of_generatingSections _ σ hσ)
  obtain ⟨Z', c, ⟨w', hw'⟩, m, r, hr⟩ := exists_imageOpen_generates B S hS 𝓕 Z s hs w
  have hZZ : Z'.obj.hom.hom.base w' = x := by
    have e1 : Z'.obj.hom.hom.base w'
        = Z.obj.hom.hom.base ((toScheme B S hS).map c w') :=
      congrArg (fun h : Z'.obj.left ⟶ _ ↦ h.hom.base w') (Over.w c.hom).symm
    rw [e1, hw', BigEtaleOver.hom_hom_eq B S hS g.hom]
    exact congrArg Subtype.val hwx
  refine ⟨imageOpen B S hS Z', ?_, ⟨w', hZZ⟩, m, r, hr⟩
  calc imageOpen B S hS Z' ≤ imageOpen B S hS Z := imageOpen_le_imageOpen B S hS c
    _ ≤ imageOpen B S hS ((opensToSmallEtale B S hS).obj V) := imageOpen_le_imageOpen B S hS g
    _ = V := imageOpen_opensObj B S hS V

/-- If the associated module of `𝓕` is of finite type over the open `V` of `S`, then the
restriction of `𝓕` to `V` is of finite type. -/
theorem isFiniteType_over_of_isFiniteType_over_associatedModule (V : S.Opens)
    (𝓕 : SheafOfModules.{u} S.ringCatSheaf)
    (h : SheafOfModules.IsFiniteType
      (((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕).over
        ((opensToSmallEtale B S hS).obj V))) :
    SheafOfModules.IsFiniteType (𝓕.over V) := by
  classical
  let I := {W : S.Opens // W ≤ V ∧ ∃ (m : ℕ) (r : Fin m → 𝓕.val.obj (op W)),
    PresheafOfModules.Generates (Opens.grothendieckTopology ↥S) 𝓕.val r}
  refine DCAG.SheafOfModules.isFiniteType_over_of_locally_finite_generators S.ringCatSheaf 𝓕 V
    (I := I) (fun i ↦ i.1) (fun i ↦ homOfLE i.2.1) ?_ ?_
  · rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨W, hWV, hxW, m, r, hr⟩ :=
      exists_opens_generates_of_isFiniteType_over_associatedModule B S hS V 𝓕 h x hx
    refine ⟨W, homOfLE hWV, ?_, hxW⟩
    exact Sieve.ofArrows_mk _ _ (⟨W, hWV, m, r, hr⟩ : I)
  · intro i
    obtain ⟨m, r, hr⟩ := i.2.2
    exact DCAG.SheafOfModules.exists_isFiniteType_generatingSections_of_generates 𝓕 r hr

end AlgebraicGeometry.SmallEtale

end
