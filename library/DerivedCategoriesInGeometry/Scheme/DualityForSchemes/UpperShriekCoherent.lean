/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.CompactificationMap
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.CompositionMonoidal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Bounded
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# The upper shriek functor and coherent cohomology

Let `S` be a Noetherian scheme and `f : X ⟶ Y` a morphism of `FTS S`.  Then `f^!` maps
`D⁺_Coh(𝒪_Y)` into `D⁺_Coh(𝒪_X)`, for every compactification of `f`.

## Main results

* `DCAG.Duality.finite_homology_of_tildeModel`: if `ω` gives `K` on an affine open and `H^i(K)` is
  of finite type, then `H^i(ω)` is finite.
* `DCAG.Duality.isCoherent_homology_of_finiteTildeModels`: complexes given on affine opens by
  complexes with finite cohomology have coherent cohomology.
* `DCAG.Duality.derivedCategoryBPlus_upperShriek`: the statement for `f^!`, [Stacks, Tag 0AU1].

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 0AU1](https://stacks.math.columbia.edu/tag/0AU1)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.CoherentOfFiniteType

attribute [local instance 5000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u w w'

namespace DCAG.Duality

/-! ### Complexes given on an affine open by complexes of modules -/

section TildeModel

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
  {U : X.Opens} {hU : IsAffineOpen U} [HasDerivedCategory.{w'} U.toScheme.Modules]
  {ω : DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(X, U))}

/-- If the complex `ω` over `Γ(X, U)` gives `K` on `U`, then `H^i(ω)` gives `H^i(K)` on `U`. -/
def homologyRestrictIsoRestrictTilde
    (e : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj K).restrict U.ι ≅
      (tilde ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω)).restrict
        hU.isoSpec.hom :=
  ((Dualizing.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (Dualizing.mapDerivedCategoryHomologyIso
      (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) i).app ω

/-- If the complex `ω` over `Γ(X, U)` gives `K` on `U`, then the sheaf of `H^i(ω)` on `Spec Γ(X,
U)` is the restriction of `H^i(K)`. -/
def tildeHomologyIsoOfTildeModel
    (e : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω) (i : ℤ) :
    tilde ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω) ≅
      (((DerivedCategory.homologyFunctor X.Modules i).obj K).restrict U.ι).restrict
        hU.isoSpec.inv :=
  (Scheme.Modules.restrictFunctorId.app _).symm ≪≫
    ((Scheme.Modules.restrictFunctorCongr (f := 𝟙 _)
      (g := hU.isoSpec.inv ≫ hU.isoSpec.hom) (by simp)).app _) ≪≫
    ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv hU.isoSpec.hom).app _) ≪≫
    (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapIso
      (homologyRestrictIsoRestrictTilde e i).symm

/-- Let the complex `ω` over `Γ(X, U)` give `K` on `U`.  If `H^i(K)` is of finite type, then
`H^i(ω)` is a finite `Γ(X, U)`-module ([Stacks, Tag 01PB]). -/
theorem finite_homology_of_tildeModel
    (he : Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)) (i : ℤ)
    [((DerivedCategory.homologyFunctor X.Modules i).obj K).IsFiniteType] :
    Module.Finite Γ(X, U) ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω) := by
  have : (((DerivedCategory.homologyFunctor X.Modules i).obj K).restrict U.ι).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict U.ι _
  have : ((((DerivedCategory.homologyFunctor X.Modules i).obj K).restrict U.ι).restrict
      hU.isoSpec.inv).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict hU.isoSpec.inv _
  have : (tilde ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (tildeHomologyIsoOfTildeModel he.some i).symm
  exact (AlgebraicGeometry.tilde_isFiniteType_iff _).mp this

/-- Let the complex `ω` over `Γ(X, U)` give `K` on `U`.  If `H^i(K) = 0`, then `H^i(ω) = 0`. -/
theorem isZero_homology_of_tildeModel
    (he : Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)) (i : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω) := by
  have h : IsZero ((tilde.functor Γ(X, U)).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω)) :=
    IsZero.of_iso ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).map_isZero
      ((Scheme.Modules.restrictFunctor U.ι).map_isZero hz)) (tildeHomologyIsoOfTildeModel he.some i)
  exact (IsZero.iff_id_eq_zero _).mpr
    ((tilde.functor Γ(X, U)).map_injective (h.eq_of_src _ _))

end TildeModel

/-! ### Coherent cohomology -/

/-- If around every point `K` is given, on an affine open, by a complex of modules with finite
cohomology, then the cohomology sheaves of `K` are coherent ([Stacks, Tag 01XZ]). -/
theorem isCoherent_homology_of_finiteTildeModels {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (h : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      ∃ ω : DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(X, U)),
        (∀ i : ℤ, Module.Finite Γ(X, U)
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω)) ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
          (tilde.functor Γ(X, U) ⋙
            Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω))
    (i : ℤ) :
    _root_.SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj K) := by
  choose U hU hxU ω hω he using h
  set F := (DerivedCategory.homologyFunctor X.Modules i).obj K
  have hcov : IsOpenCover U := by
    refine SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    simpa only [Opens.mem_iSup] using ⟨x, hxU x⟩
  have hfin : ∀ x : X, IsFiniteTildeOn F (U x) (hU x) := fun x ↦
    isFiniteTildeOn_homology_of_tildeModel i (hω x i) (he x)
  have _ : F.IsQuasicoherent := isQuasicoherent_of_cover_isFiniteTildeOn F U hcov hU hfin
  have _ : F.IsFiniteType := isFiniteType_of_cover_isFiniteTildeOn F U hcov hU hfin
  exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType F

/-! ### The upper shriek functor -/

open ChartCompactification _root_.DCAG.Duality.ProjectiveSpace
  _root_.AlgebraicGeometry.ProjectiveSpace DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `E` on `Y` have coherent cohomology.  Every point `x` of `X` has affine opens `U` and `V`
with `x ∈ U ⊆ f⁻¹(V)` such that `E` is given on `V` by a complex with finite cohomology. -/
private theorem exists_chart_finiteTildeModel
    {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)
    (E : quasiCoherentDerivedCategory Y.left)
    (hE : ∀ n : ℤ, _root_.SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor Y.left.Modules n).obj E.obj))
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Y.left] (x : X.left) :
    ∃ (V : Y.left.Opens) (hV : IsAffineOpen V) (U : X.left.Opens),
      IsAffineOpen U ∧ x ∈ U ∧ U ≤ f.left ⁻¹ᵁ V ∧
      letI := HasDerivedCategory.standard V.toScheme.Modules
      ∃ ω : DerivedCategory.{u + 1, u, u + 1} (ModuleCat.{u} Γ(Y.left, V)),
        Nonempty ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj E.obj ≅
          (tilde.functor Γ(Y.left, V) ⋙
            Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.obj ω) ∧
        ∀ n : ℤ, Module.Finite Γ(Y.left, V)
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(Y.left, V)) n).obj ω) := by
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y.left) (x := f.left.base x) (U := ⊤) (by simp)
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X.left) (x := x) (U := f.left ⁻¹ᵁ V) hxV
  have : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  obtain ⟨ω, hω⟩ := exists_nonempty_iso_tilde_of_isQuasicoherent hV E.property
  refine ⟨V, hV, U, hU, hxU, hUV, ω, hω, fun n ↦ ?_⟩
  have := hE n
  have := (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    ((DerivedCategory.homologyFunctor Y.left.Modules n).obj E.obj)).2
  exact finite_homology_of_tildeModel hω n

/-- **Stacks Project, Tag 0AU1.** Let `S` be Noetherian and `f : X ⟶ Y` a morphism of `FTS S`.
Then `f^!` maps `D⁺_Coh(𝒪_Y)` into `D⁺_Coh(𝒪_X)`, for every compactification of `f`. -/
@[stacks 0AU1]
theorem derivedCategoryBPlus_upperShriek
    {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f.left)) (E : quasiCoherentDerivedCategory Y.left)
    (hE : DerivedCategoryB.derivedCategoryBPlus
      (fun M : Y.left.Modules ↦ _root_.SheafOfModules.IsCoherent M) E.obj) :
    DerivedCategoryB.derivedCategoryBPlus
      (fun M : X.left.Modules ↦ _root_.SheafOfModules.IsCoherent M)
      ((schemeShriek f j).obj E).obj := by
  have hcharts : UpperShriekCharts f j E := upperShriekCharts f j E hE.1
  refine ⟨isBoundedBelow_upperShriek_obj f j E hE.1, fun i ↦ ?_⟩
  refine isCoherent_homology_of_finiteTildeModels (fun x ↦ ?_) i
  obtain ⟨V, hV, U, hU, hxU, hUV, ω, hω, hωfin⟩ := exists_chart_finiteTildeModel f E hE.2 x
  have : IsNoetherianRing Γ(Y.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsNoetherianRing Γ(X.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  have hωbb : DerivedCategoryB.IsBoundedBelow ω :=
    let ⟨n₀, hn₀⟩ := hE.1
    ⟨n₀, fun n hn ↦ isZero_homology_of_tildeModel hω n (hn₀ n hn)⟩
  obtain ⟨p⟩ := Dualizing.nonempty_polynomialPresentation _ (f.left.finiteType_appLE hV hU hUV)
  exact ⟨U, hU, hxU, p.upperShriekFunctor.{u, u}.obj ω,
    (Dualizing.PolynomialPresentation.upperShriekFunctor_derivedCategoryBPlus p
      ⟨hωbb, hωfin⟩).2, hcharts V hV U hU hUV p ω hω⟩

end DCAG.Duality

end
