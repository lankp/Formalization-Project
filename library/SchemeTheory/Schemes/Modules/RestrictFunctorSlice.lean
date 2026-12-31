/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeIsoModel
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomSliceTransport

/-!
# Restriction along an open immersion as restriction to a slice

For an open immersion $j \colon U \to X$ of schemes, restriction of modules from $X$ to $U$ is
restriction to the slice of the site of $X$ at the open subset $j(U)$, followed by the equivalence
of ringed sites between this slice and $U$.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.opensEquivalenceOver`: the equivalence between the open subsets
  of $U$ and those of $X$ contained in $j(U)$.
* `AlgebraicGeometry.Scheme.Hom.restrictTransport`: restriction to the slice, followed by the
  equivalence.
* `AlgebraicGeometry.Scheme.Hom.restrictTransportDerivedSheafHomIso`: the isomorphism
  $R\mathcal{H}om(E, F)|_U \cong R\mathcal{H}om(E|_U, F|_U)$.

## Main results

* `AlgebraicGeometry.Scheme.Hom.restrictTransport_eq`: `restrictTransport` is
  `AlgebraicGeometry.Scheme.Modules.restrictFunctor`.

## References

* [Stacks, Tag 08DL]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules (ringedSite)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- For an open immersion $j \colon U \to X$, the open subsets of $U$ are the open subsets of $X$
contained in $j(U)$. -/
def opensEquivalenceOver : Opens U ≌ Over j.opensRange where
  functor :=
    { obj V := Over.mk (homOfLE (j.image_le_opensRange V))
      map f := Over.homMk (j.opensFunctor.map f) (Subsingleton.elim _ _) }
  inverse :=
    { obj W := j ⁻¹ᵁ W.left
      map f := homOfLE (j.preimage_mono (leOfHom f.left)) }
  unitIso := NatIso.ofComponents (fun V ↦ eqToIso (j.preimage_image_eq V).symm)
    (by intros; subsingleton)
  counitIso := NatIso.ofComponents (fun W ↦ Over.isoMk (eqToIso (by
      have := leOfHom W.hom
      simp only [Functor.comp_obj, Functor.id_obj, Over.mk_left]
      rw [j.image_preimage_eq_opensRange_inf]
      exact inf_eq_right.2 this)) (Subsingleton.elim _ _))
    (by intros; exact Over.OverMorphism.ext (Subsingleton.elim _ _))
  functor_unitIso_comp _ := Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- The equivalence `AlgebraicGeometry.Scheme.Hom.opensEquivalenceOver` identifies the open
coverings. -/
instance instIsDenseSubsiteOpensEquivalenceOver :
    (opensEquivalenceOver j).inverse.IsDenseSubsite
    ((Opens.grothendieckTopology X).over j.opensRange) (Opens.grothendieckTopology U) where
  functorPushforward_mem_iff {V T} := by
    constructor
    · intro H y hy
      obtain ⟨x, rfl⟩ := leOfHom V.hom hy
      obtain ⟨W, f, ⟨W', g, h, hg, -⟩, hxW⟩ := H x hy
      exact ⟨W'.left, g.left, ⟨W', g, 𝟙 _, hg, rfl⟩, leOfHom h hxW⟩
    · intro H x hx
      obtain ⟨W, f, ⟨W', g, h, hg, -⟩, hxW⟩ := H (j x) hx
      exact ⟨j ⁻¹ᵁ W'.left, homOfLE (j.preimage_mono (leOfHom g.left)),
        ⟨W', g, 𝟙 _, hg, rfl⟩, leOfHom h hxW⟩

/-- The equivalence `AlgebraicGeometry.Scheme.Hom.opensEquivalenceOver` at the spelling of the
ringed sites of $U$ and of the slice of $X$ at $j(U)$.  It is an abbreviation so that the lemmas on
equivalences of ringed sites apply. -/
abbrev siteEquivalenceOver :
    (ringedSite U.sheaf).C ≌ ((ringedSite X.sheaf).over j.opensRange).C := opensEquivalenceOver j

/-- Taking images along an open immersion is continuous. -/
instance instIsContinuousSiteEquivalenceOverFunctor :
    (siteEquivalenceOver j).functor.IsContinuous (ringedSite U.sheaf).J
      ((ringedSite X.sheaf).over j.opensRange).J :=
  inferInstanceAs ((opensEquivalenceOver j).functor.IsContinuous (Opens.grothendieckTopology U)
    ((Opens.grothendieckTopology X).over j.opensRange))

/-- Taking inverse images along an open immersion is continuous. -/
instance instIsContinuousSiteEquivalenceOverInverse :
    (siteEquivalenceOver j).inverse.IsContinuous
      ((ringedSite X.sheaf).over j.opensRange).J (ringedSite U.sheaf).J :=
  inferInstanceAs ((opensEquivalenceOver j).inverse.IsContinuous
    ((Opens.grothendieckTopology X).over j.opensRange) (Opens.grothendieckTopology U))

/-- The isomorphism from the structure sheaf of $U$ to that of $X$ on the open subsets of $j(U)$,
which defines `AlgebraicGeometry.Scheme.Modules.restrictFunctor`.  It is an abbreviation so that
this stays visible. -/
abbrev siteEquivalenceOverRingHom : ringSheaf (ringedSite U.sheaf).O ⟶
    ((siteEquivalenceOver j).functor.sheafPushforwardContinuous RingCat.{u} (ringedSite U.sheaf).J
      ((ringedSite X.sheaf).over j.opensRange).J).obj
        (ringSheaf ((ringedSite X.sheaf).over j.opensRange).O) :=
  letI α : U.presheaf ⟶ j.opensFunctor.op ⋙ X.presheaf := { app V := (j.appIso V.unop).inv }
  ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩

/-- The comparison of the structure sheaves is an isomorphism. -/
instance instIsIsoSiteEquivalenceOverRingHom : IsIso (siteEquivalenceOverRingHom j) := by
  have happ : ∀ V : (Opens U)ᵒᵖ, IsIso (((sheafToPresheaf (Opens.grothendieckTopology U)
      RingCat.{u}).map (siteEquivalenceOverRingHom j)).app V) := fun V ↦
    inferInstanceAs (IsIso ((forget₂ CommRingCat RingCat).map (j.appIso V.unop).inv))
  have h : IsIso ((sheafToPresheaf (Opens.grothendieckTopology U)
      RingCat.{u}).map (siteEquivalenceOverRingHom j)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (sheafToPresheaf (Opens.grothendieckTopology U) RingCat.{u})

/-- Restriction of modules along an open immersion $j \colon U \to X$, that is
`AlgebraicGeometry.Scheme.Modules.restrictFunctor`, between the categories of modules on the ringed
sites of $X$ and $U$.  It is an abbreviation so that the lemmas on
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` apply. -/
abbrev restrictTransport :
    SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O) ⥤
      SheafOfModules.{u} (ringSheaf (ringedSite U.sheaf).O) :=
  Scheme.Modules.restrictFunctor j

/-- Restriction along an open immersion $j \colon U \to X$ is restriction to the slice at $j(U)$
followed by the equivalence of ringed sites. -/
theorem restrictTransport_eq : restrictTransport j =
    RingedSite.sliceEquivTransport (X := ringedSite X.sheaf) (Y := ringedSite U.sheaf)
      j.opensRange (siteEquivalenceOver j) (siteEquivalenceOverRingHom j) := rfl

/-- Taking images along an open immersion, as a functor between the ringed sites. -/
abbrev siteFunctor : (ringedSite U.sheaf).C ⥤ (ringedSite X.sheaf).C := j.opensFunctor

/-- Taking images along an open immersion is continuous. -/
instance instIsContinuousSiteFunctor :
    (siteFunctor j).IsContinuous (ringedSite U.sheaf).J (ringedSite X.sheaf).J :=
  inferInstanceAs (j.opensFunctor.IsContinuous (Opens.grothendieckTopology U)
    (Opens.grothendieckTopology X))

/-- Taking images along an open immersion induces equivalences of slices. -/
instance instIsEquivalencePostSiteFunctor (W : (ringedSite U.sheaf).C) :
    (Over.post (X := W) (siteFunctor j)).IsEquivalence :=
  have : (Over.post (X := (opensEquivalenceOver j).functor.obj W)
      (Over.forget j.opensRange)).IsEquivalence := Over.isEquivalence_post_forget _ _
  Over.isEquivalence_post_comp (opensEquivalenceOver j).functor (Over.forget j.opensRange) W

/-- The isomorphism from the structure sheaf of $U$ to the restriction of that of $X$, which defines
`AlgebraicGeometry.Scheme.Modules.restrictFunctor`. -/
abbrev siteRingHom : ringSheaf (ringedSite U.sheaf).O ⟶
    ((siteFunctor j).sheafPushforwardContinuous RingCat.{u} (ringedSite U.sheaf).J
      (ringedSite X.sheaf).J).obj (ringSheaf (ringedSite X.sheaf).O) :=
  siteEquivalenceOverRingHom j

/-- The comparison of the structure sheaf of $U$ with the restriction of that of $X$ is an
isomorphism. -/
instance instIsIsoSiteRingHom : IsIso (siteRingHom j) := instIsIsoSiteEquivalenceOverRingHom j

/-- Restriction along an open immersion is additive. -/
instance instAdditiveRestrictTransport : (restrictTransport j).Additive :=
  inferInstanceAs (Scheme.Modules.restrictFunctor j).Additive

/-- Restriction along an open immersion preserves finite limits. -/
instance instPreservesFiniteLimitsRestrictTransport :
    PreservesFiniteLimits (restrictTransport j) :=
  inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.restrictFunctor j))

/-- Restriction along an open immersion preserves finite colimits. -/
instance instPreservesFiniteColimitsRestrictTransport :
    PreservesFiniteColimits (restrictTransport j) :=
  inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor j))

/-- The restriction of a K-injective complex along an open immersion is K-injective
([Stacks, Tag 08FI]). -/
theorem isKInjective_restrictTransport
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O)) ℤ)
    [I.IsKInjective] : CochainComplex.IsKInjective
      ((j.restrictTransport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  RingedSite.isKInjective_sliceEquivTransport (X := ringedSite X.sheaf) (Y := ringedSite U.sheaf)
    j.opensRange (siteEquivalenceOver j) (siteEquivalenceOverRingHom j) I

/-- For an open immersion $j \colon U \to X$, the isomorphism $R\mathcal{H}om(E, F)|_U \cong
R\mathcal{H}om(E|_U, F|_U)$ ([Stacks, Tag 08DL]):
`AlgebraicGeometry.RingedSite.pushforwardDerivedSheafHomIso` for the functor that takes images. -/
def restrictTransportDerivedSheafHomIso
    (E F : DerivedCategory (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O))) :
    (restrictTransport j).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite X.sheaf)).obj (op E)).obj F) ≅
      ((RingedSite.derivedSheafHomBifunctor (ringedSite U.sheaf)).obj
        (op ((restrictTransport j).mapDerivedCategory.obj E))).obj
          ((restrictTransport j).mapDerivedCategory.obj F) :=
  have : PreservesFiniteLimits (SheafOfModules.pushforward.{u} (siteRingHom j)) :=
    instPreservesFiniteLimitsRestrictTransport j
  have : PreservesFiniteColimits (SheafOfModules.pushforward.{u} (siteRingHom j)) :=
    instPreservesFiniteColimitsRestrictTransport j
  RingedSite.pushforwardDerivedSheafHomIso (X := ringedSite X.sheaf) (Y := ringedSite U.sheaf)
    (siteFunctor j) (siteRingHom j) (fun I _ ↦ isKInjective_restrictTransport j I) E F

end AlgebraicGeometry.Scheme.Hom
