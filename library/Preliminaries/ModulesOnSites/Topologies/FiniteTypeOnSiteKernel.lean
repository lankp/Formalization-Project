/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FiniteTypeOnSiteKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFiniteKernel
public import Preliminaries.ModulesOnSites.Topologies.FinitePresentationOnSiteDescent
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteEpi
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteFromGeneratingSections

/-!
# Kernels of surjections onto sheaves of modules of finite presentation

Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence of sheaves of modules on a site, with `X₂` of
finite type and `X₃` of finite presentation. Then `X₁` is of finite type.

## Main results

* `DCAG.SheafOfModules.isFiniteTypeOnSite_X₁_of_shortExact_of_small`: this statement, if the global
  sections of sheaves of modules are small.
* `DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType`: Mathlib's finite type implies finite
  type on the site.

## References

* [Stacks Project, Tag 082T](https://stacks.math.columbia.edu/tag/082T)
* [Stacks Project, Tag 01BP](https://stacks.math.columbia.edu/tag/01BP)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits SheafOfModules

namespace DCAG.SheafOfModules

universe u v w

/-! ### Mathlib's finite type implies finite type on the site -/

section Ascent

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A sheaf of modules of finite type in Mathlib's sense is of finite type on the site. -/
theorem isFiniteTypeOnSite_of_isFiniteType (M : SheafOfModules.{w} R) (h : M.IsFiniteType) :
    M.IsFiniteTypeOnSite := by
  obtain ⟨σ, hσ⟩ := h.exists_localGeneratorsData
  refine isFiniteTypeOnSite_of_locally_finite_generators M fun U => ?_
  refine ⟨⟨Sieve.ofObjects σ.X U, σ.coversTop U⟩, fun V g hg => ?_⟩
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg
  have := hσ.isFiniteType i
  exact LocalCokernel.exists_finiteGeneratingSections_overMap M a (σ.generators i)

end Ascent

/-! ### Kernels -/

section OnSiteSmall

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Presheaves of abelian groups on a slice have a sheafification, in the universe of the lifted
modules. -/
private theorem hasSheafify_over_lift (X : C) :
    HasSheafify (J.over X) AddCommGrpCat.{max u v w} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over X)

/-- On a slice, the morphisms of presheaves of abelian groups that are isomorphisms after
sheafification are the locally bijective ones, in the universe of the lifted modules. -/
private theorem wEqualsLocallyBijective_over_lift (X : C) :
    (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
  AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
    max u v, v} (J.over X)

variable {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ (X : C) (N : SheafOfModules.{w} (R.over X)), Small.{w} N.sections]

/-- The kernel of an epimorphism from a sheaf of modules of finite type to one of finite
presentation is of finite type, if the sections of sheaves of modules on the slices are small. -/
theorem isFiniteTypeOnSite_kernel_of_isFinitePresentationOnSite_of_small
    {F G : SheafOfModules.{w} R} (θ : G ⟶ F) [Epi θ]
    (hF : F.IsFinitePresentationOnSite) (hG : G.IsFiniteTypeOnSite) :
    (kernel θ).IsFiniteTypeOnSite := by
  have h1 : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{max u v w} := hasSheafify_over_lift
  have h1' : ∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v w} :=
    fun X => (h1 X).1
  have h2 : ∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    wEqualsLocallyBijective_over_lift
  have := hF
  have : F.IsFinitePresentation := isFinitePresentation_of_isFinitePresentationOnSite_of_small F
  have : G.IsFiniteType := isFiniteType_of_isFiniteTypeOnSite G hG
  exact isFiniteTypeOnSite_of_isFiniteType _ (SliceFinite.isFiniteType_kernel_of_epi θ)

/-- In a short exact sequence with `X₂` of finite type and `X₃` of finite presentation, `X₁` is of
finite type, if the sections of sheaves of modules on the slices are small. -/
theorem isFiniteTypeOnSite_X₁_of_shortExact_of_small
    {S : ShortComplex (SheafOfModules.{w} R)} (hS : S.ShortExact)
    (h₂ : S.X₂.IsFiniteTypeOnSite) (h₃ : S.X₃.IsFinitePresentationOnSite) :
    S.X₁.IsFiniteTypeOnSite := by
  have h1 : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{max u v w} := hasSheafify_over_lift
  have h1' : ∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v w} :=
    fun X => (h1 X).1
  have h2 : ∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    wEqualsLocallyBijective_over_lift
  have hmono : Mono S.f := hS.mono_f
  have hepi : Epi S.g := hS.epi_g
  have hker : (kernel S.g).IsFiniteTypeOnSite :=
    isFiniteTypeOnSite_kernel_of_isFinitePresentationOnSite_of_small S.g h₃ h₂
  exact isFiniteTypeOnSite_of_epi
    (IsLimit.conePointUniqueUpToIso (kernelIsKernel S.g) hS.fIsKernel).hom hker

end OnSiteSmall

end DCAG.SheafOfModules

end
