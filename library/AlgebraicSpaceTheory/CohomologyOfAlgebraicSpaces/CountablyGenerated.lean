/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineSectionsOfColimit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Module.CountablyGenerated
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Countably generated quasi-coherent modules on a Noetherian algebraic space

A quasi-coherent module `F` on a Noetherian algebraic space `X` is countably generated if its
sections over every affine scheme `U` étale over `X` form a countably generated `𝒪(U)`-module.  Such
a module is the union of an increasing sequence of coherent submodules.  The countably generated
modules form a weak Serre class.

## Main definitions

* `AlgebraicGeometry.Space.IsCountablyGenerated`: the condition above.

## Main results

* `AlgebraicGeometry.Space.exists_monotone_isCoherent_forall_le_imp_eq_top`: the union.
* `AlgebraicGeometry.Space.isWeakSerreClass_isCountablyGenerated`: kernels, cokernels, extensions.

## References

* [Lan26c, Appendix A]
* [Stacks Project, Tag 07UV](https://stacks.math.columbia.edu/tag/07UV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}

/-- A module `F` on an algebraic space `X` is **countably generated** if it is quasi-coherent and,
for every affine scheme `U` étale over `X`, the `𝒪(U)`-module `F(U)` is countably generated. -/
structure IsCountablyGenerated (F : Modules.{u, u} B S hS X hX) : Prop where
  /-- `F` is quasi-coherent. -/
  isQuasicoherentOnSite : F.IsQuasicoherentOnSite
  /-- The sections of `F` over an affine étale chart are countably generated. -/
  countablyGenerated (V : SmallEtale B S hS X) [IsAffine (chartScheme V)] :
    Module.CountablyGenerated (chartRing B S hS X hX V) (F.val.obj (op V))

/-- A coherent module on an algebraic space is countably generated. -/
theorem IsCountablyGenerated.of_isCoherent {F : Modules.{u, u} B S hS X hX}
    (hF : IsCoherent B S hS X hX F) : IsCountablyGenerated F where
  isQuasicoherentOnSite := hF.toIsQuasicoherentOnSite
  countablyGenerated _ hV :=
    have := moduleFinite_sections_of_isCoherent B S hS X hX F hF hV
    .of_finite _ _

/-- The sections of a subobject `A` of `F` over a chart, as sections of `F`, lie in those of a
larger subobject. -/
theorem range_arrow_val_app_mono {F : Modules.{u, u} B S hS X hX} {A C : Subobject F} (h : A ≤ C)
    (V : SmallEtale B S hS X) :
    LinearMap.range (A.arrow.val.app (op V)).hom ≤
      LinearMap.range (C.arrow.val.app (op V)).hom := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(Subobject.ofLE A C h).val.app (op V) t,
    congrArg (fun φ ↦ φ.val.app (op V) t) (Subobject.ofLE_arrow h)⟩

/-- If a subobject `T` of `F` contains all the sections over `V₀`, then for `b : W ⟶ V₀` it contains
the submodule of the sections over `W` spanned by restrictions of sections over `V₀`. -/
theorem chartSpan_le_range_arrow_val_app {F : Modules.{u, u} B S hS X hX} {T : Subobject F}
    {V₀ W : SmallEtale B S hS X} (hT : LinearMap.range (T.arrow.val.app (op V₀)).hom = ⊤)
    (b : W ⟶ V₀) (M : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))) :
    chartSpan F b M ≤ LinearMap.range (T.arrow.val.app (op W)).hom := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, -, rfl⟩
  obtain ⟨t, rfl⟩ := hT ▸ Submodule.mem_top (x := m)
  exact ⟨(T : Modules.{u, u} B S hS X hX).val.map b.op t,
    PresheafOfModules.naturality_apply T.arrow.val b.op t⟩

/-- A subobject of a quasi-coherent module on a Noetherian algebraic space which contains all the
sections over an affine chart `V₀` covering the space is the whole module. -/
theorem eq_top_of_range_arrow_val_app_eq_top
    (hXn : IsNoetherian B S hS X) {F : Modules.{u, u} B S hS X hX}
    (hF : F.IsQuasicoherentOnSite) {V₀ : SmallEtale B S hS X} (hV₀ : IsAffine (chartScheme V₀))
    (hcov : (SmallEtale.topology B S hS X).CoversTop fun _ : PUnit.{u + 2} ↦ V₀) (T : Subobject F)
    (hT : LinearMap.range (T.arrow.val.app (op V₀)).hom = ⊤) : T = ⊤ := by
  have hepi : Epi T.arrow := by
    refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _
      ⟨fun {Z : SmallEtale B S hS X} x ↦ ?_⟩
    let K : Sieve Z := Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map T.arrow.val) x
    change K ∈ SmallEtale.topology B S hS X Z
    obtain ⟨Sv, hSv, hfacS⟩ := exists_covering_through_noetherianAffine B S hS X hX hXn.2.2 Z
    refine (SmallEtale.topology B S hS X).transitive hSv K fun Y g hg ↦ ?_
    obtain ⟨A, l, m, ⟨hA, -⟩, rfl⟩ := hfacS g hg
    rw [Sieve.pullback_comp]
    refine (SmallEtale.topology B S hS X).pullback_stable l ?_
    -- over the affine chart `A`, the section lies locally in the span of sections over `V₀`
    obtain ⟨ι, hι, P, q, hP, hq⟩ := exists_finite_affine_cover_prod hXn.2.1 hA
      hV₀
    obtain ⟨M, -, hmem⟩ := exists_fg_mem_chartSpanSections F
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X hX F hF) hV₀ P q hP hq
        (chartRes F m x)
    refine (SmallEtale.topology B S hS X).transitive (hcov A) _ fun W a ha ↦ ?_
    obtain ⟨-, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff _ a).1 ha
    refine (SmallEtale.topology B S hS X).superset_covering (fun W' c hc ↦ ?_) (hmem W a b)
    obtain ⟨t, ht⟩ := chartSpan_le_range_arrow_val_app hT (c ≫ b) M hc
    exact ⟨t, ht.trans ((modules_map_map F m (c ≫ a) x).trans
      (modules_map_congr F (Category.assoc c a m) x))⟩
  have : IsIso T.arrow := isIso_of_mono_of_epi _
  exact Subobject.eq_top_of_isIso_arrow T

/-- **A countably generated quasi-coherent module on a Noetherian algebraic space is the union of an
increasing sequence of coherent submodules.**  The module is the filtered colimit of its coherent
submodules ([Stacks, Tag 07UV]), and countably many of them contain countably many generators of its
sections over an affine étale presentation. -/
theorem exists_monotone_isCoherent_forall_le_imp_eq_top
    (hXn : IsNoetherian B S hS X) {F : Modules.{u, u} B S hS X hX}
    (hF : IsCountablyGenerated F) :
    ∃ P : ℕ → Subobject F, Monotone P ∧
      (∀ n, coherentSubobjectProperty B S hS X hX F (P n)) ∧
        ∀ T : Subobject F, (∀ n, P n ≤ T) → T = ⊤ := by
  have := hF.isQuasicoherentOnSite
  obtain ⟨V₀, hV₀N, hsurj, -⟩ :=
    exists_surjective_isNoetherianAffineChart B S hS ⟨X, hX⟩ hXn
  have hV₀ : IsAffine (chartScheme V₀) := hV₀N.1
  obtain ⟨hfil, ⟨hcol⟩⟩ :=
    isFiltered_and_nonempty_isColimit_coherentSubobjectCocone hXn F
  -- each of the countably many generators lies in a coherent submodule `G n`
  obtain ⟨s, hs, hspan⟩ := hF.countablyGenerated V₀
  obtain ⟨f, hf⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
  have hG (n : ℕ) := exists_eq_of_isColimit_of_isQuasicoherentOnSite
    (coherentSubobjectCocone B S hS X hX F).ι hcol (fun G ↦ G.property.toIsQuasicoherentOnSite)
    hF.isQuasicoherentOnSite hV₀ (f n)
  choose G y hy using hG
  -- an increasing sequence of coherent submodules `Q n` with `G n ≤ Q n`
  let Q (n : ℕ) : CoherentSubobject B S hS X hX F :=
    n.rec (G 0) fun k q ↦ IsFiltered.max q (G (k + 1))
  have hGQ (n : ℕ) : (G n).obj ≤ (Q n).obj := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (IsFiltered.rightToMax (Q n) (G (n + 1))).hom.le
  refine ⟨fun n ↦ (Q n).obj,
    monotone_nat_of_le_succ fun n ↦ (IsFiltered.leftToMax (Q n) (G (n + 1))).hom.le,
    fun n ↦ (Q n).property, fun T hT ↦ eq_top_of_range_arrow_val_app_eq_top hXn
      hF.isQuasicoherentOnSite hV₀ (SmallEtale.coversTop_of_isSurjective B S hS X hX V₀
        ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX _ _).1 hsurj)) T ?_⟩
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  intro x hx
  obtain ⟨n, rfl⟩ : x ∈ Set.range f := hf ▸ Set.mem_insert_of_mem 0 hx
  exact range_arrow_val_app_mono ((hGQ n).trans (hT n)) V₀ ⟨y n, hy n⟩

/-! ### Kernels, cokernels and extensions -/

section WeakSerre

attribute [local instance 5000] SheafOfModules.instAbelian

/-- A quasi-coherent submodule of a countably generated module on a locally Noetherian algebraic
space is countably generated. -/
theorem IsCountablyGenerated.of_mono
    (hX' : HasEtaleLocalProperty B S hS X fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
    {F G : Modules.{u, u} B S hS X hX} (hF : IsCountablyGenerated F) (f : G ⟶ F) [Mono f]
    (hG : G.IsQuasicoherentOnSite) : IsCountablyGenerated G where
  isQuasicoherentOnSite := hG
  countablyGenerated V _ :=
    have := isNoetherianRing_chartRing_of_isAffine (hX := hX) hX' (A := V) ‹_›
    (hF.countablyGenerated V).of_injective (f.val.app (op V)).hom
      (injective_val_app_of_mono B S hS f (op V))

/-- A quasi-coherent quotient of a countably generated module is countably generated. -/
theorem IsCountablyGenerated.of_epi {F G : Modules.{u, u} B S hS X hX}
    (hF : IsCountablyGenerated F) (f : F ⟶ G) [Epi f] (hG : G.IsQuasicoherentOnSite) :
    IsCountablyGenerated G where
  isQuasicoherentOnSite := hG
  countablyGenerated V hV :=
    (hF.countablyGenerated V).of_surjective (f.val.app (op V)).hom
      (surjective_val_app_of_epi_of_isQuasicoherentOnSite f inferInstance hF.isQuasicoherentOnSite
        hG V hV)

/-- An extension of countably generated modules is countably generated. -/
theorem IsCountablyGenerated.of_shortExact {T : ShortComplex (Modules.{u, u} B S hS X hX)}
    (hT : T.ShortExact) (h₁ : IsCountablyGenerated T.X₁) (h₃ : IsCountablyGenerated T.X₃) :
    IsCountablyGenerated T.X₂ := by
  have := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS X hX
  have h₂ := ObjectProperty.prop_X₂_of_shortExact _ hT h₁.isQuasicoherentOnSite
    h₃.isQuasicoherentOnSite
  have := hT.epi_g
  exact ⟨h₂, fun V hV ↦ .of_exact (f := (T.f.val.app (op V)).hom) (g := (T.g.val.app (op V)).hom)
    (SheafOfModules.exact_val_app_of_shortExact hT (op V))
    (surjective_val_app_of_epi_of_isQuasicoherentOnSite T.g inferInstance h₂
      h₃.isQuasicoherentOnSite V hV) (h₁.countablyGenerated V) (h₃.countablyGenerated V)⟩

variable (B S hS X hX) in
/-- The countably generated quasi-coherent modules, as a property of modules on `X`. -/
def isCountablyGenerated : ObjectProperty (Modules.{u, u} B S hS X hX) :=
  IsCountablyGenerated

/-- **Remark A.2** ([Lan26c]).  The countably generated quasi-coherent modules on a locally
Noetherian algebraic space form a weak Serre class: they contain zero and are closed under kernels,
cokernels and extensions. -/
theorem isWeakSerreClass_isCountablyGenerated
    (hX' : HasEtaleLocalProperty B S hS X fun T : Scheme.{u} ↦ IsLocallyNoetherian T) :
    (isCountablyGenerated B S hS X hX).IsWeakSerreClass :=
  have := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS X hX
  let P := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)
  { exists_zero := by
      obtain ⟨Z, hZ, hq⟩ := P.exists_prop_of_containsZero
      refine ⟨Z, hZ, hq, fun V _ ↦ ?_⟩
      have h (x : Z.val.obj (op V)) : x = 0 :=
        congrArg (fun φ : Z ⟶ Z ↦ φ.val.app (op V) x) (hZ.eq_of_src (𝟙 Z) 0)
      have : Subsingleton (Z.val.obj (op V)) := ⟨fun x y ↦ (h x).trans (h y).symm⟩
      exact .of_finite _ _
    of_iso {_ _} e h :=
      have : Epi e.hom := (inferInstance : IsIso e.hom).epi_of_iso
      IsCountablyGenerated.of_epi h e.hom (P.prop_of_iso e h.isQuasicoherentOnSite)
    kernels_le := by
      rintro _ ⟨_, k, hk, h₁, h₂⟩
      have := Fork.IsLimit.mono hk
      exact IsCountablyGenerated.of_mono hX' h₁ k.ι
        (P.prop_of_isLimit_kernelFork hk h₁.isQuasicoherentOnSite h₂.isQuasicoherentOnSite)
    cokernels_le := by
      rintro _ ⟨_, k, hk, h₁, h₂⟩
      have := Cofork.IsColimit.epi hk
      exact IsCountablyGenerated.of_epi h₂ k.π
        (P.prop_of_isColimit_cokernelCofork hk h₁.isQuasicoherentOnSite h₂.isQuasicoherentOnSite)
    prop_X₂_of_shortExact hT h₁ h₃ := .of_shortExact hT h₁ h₃ }

end WeakSerre

end AlgebraicGeometry.Space
