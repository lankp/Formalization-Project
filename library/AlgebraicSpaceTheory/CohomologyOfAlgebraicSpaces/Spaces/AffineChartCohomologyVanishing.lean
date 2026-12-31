/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartCohomologyVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
public import Preliminaries.CohomologyOnSites.DerivedLimit.InverseLimitOfAcyclicTower
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.EtaleCohomology.FppfEtaleComparison.ModuleHigherVanishing
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.HomGlue

/-!
# Quasi-coherent modules are acyclic on affine étale charts

Let `X` be an algebraic space over `S`, `U` an étale chart of `X` whose scheme is affine and `𝓜` a
quasi-coherent `𝒪_X`-module.  Then `H^p(U, 𝓜) = 0` for `p > 0`.  The proof is the Čech criterion
[Stacks, Tag 03F9] for the finite affine covering families of affine charts.

## Main results

* `isZero_cechCohomology_succ_of_isQuasicoherentOnSite`: the Čech cohomology of a finite affine
  covering family of `U` vanishes in positive degrees.
* `isZero_sheafCohomology_of_isAffineChart`: `H^p(U, 𝓜) = 0` for the underlying abelian sheaf.
* `isZero_rightDerived_evaluation_of_isAffineChart`: the same for the derived functors of the
  sections over `U`, as modules.
* `isZero_rightDerived_sectionsFunctor_of_isAffineChart`: the same, as abelian groups.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DW, 03F9, 03FD, 03FJ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Enough injectives and `Ext` groups -/

/-- Abelian sheaves on the small étale site of an algebraic space have enough injectives. -/
local instance enoughInjectives_sheaf_smallEtale :
    EnoughInjectives (Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}) :=
  have : IsGrothendieckAbelian.{u}
      (Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} _ _
  inferInstance

/-- The `Ext` groups of abelian sheaves on the small étale site of an algebraic space over a scheme
in the universe `u` lie in the universe `u + 1`. -/
local instance hasExt_sheaf_smallEtale :
    HasExt.{u + 1} (Sheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}) :=
  HasExt.standard _

/-- `enoughInjectives_sheaf_smallEtale` for the topology of the ringed site. -/
local instance enoughInjectives_sheaf_smallEtaleRingedSite :
    EnoughInjectives (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}) :=
  enoughInjectives_sheaf_smallEtale B S hS F

/-- `hasExt_sheaf_smallEtale` for the topology of the ringed site. -/
local instance hasExt_sheaf_smallEtaleRingedSite :
    HasExt.{u + 1} (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}) :=
  hasExt_sheaf_smallEtale B S hS F

/-- The `Ext` groups of `𝒪_X`-modules lie in the universe `u + 1`. -/
local instance hasExt_modules : HasExt.{u + 1} (Modules.{u, u} B S hS F hF) :=
  HasExt.standard _

attribute [local instance] enoughInjectives_modules

/-! ### Čech cohomology -/

/-- The Čech cohomology of a quasi-coherent `𝒪_X`-module vanishes in positive degrees on a finite
affine covering family of an affine étale chart. -/
theorem isZero_cechCohomology_succ_of_isQuasicoherentOnSite
    (M : Modules.{u, u} B S hS F hF) (hM : M.IsQuasicoherentOnSite)
    (W : SmallEtale B S hS F) (hW : IsAffineChart B S hS F W)
    (E : PreZeroHypercover.{u} W) (hfin : Finite E.I₀)
    (haff : ∀ i, IsAffineChart B S hS F (E.X i))
    (hcov : E.sieve₀ ∈ SmallEtale.topology B S hS F W) (p : ℕ) (hp : 0 < p) :
    letI : HasFiniteLimits (Over W) := hasFiniteLimits_of_hasTerminal_and_pullbacks
    IsZero (DCAG.CechSite.cechCohomology E
      ((sheafToPresheaf (SmallEtale.topology B S hS F) AddCommGrpCat.{u}).obj
        ((SheafOfModules.toSheaf
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O))).obj M)) p) :=
  SmallEtale.isZero_cechCohomology_succ_of_essSurj_at B S hS F W hW E hfin haff hcov M
    (exists_sliceAssociatedModule_iso_of_isQuasicoherentOnSite B S hS ⟨F, hF⟩ W M hM hW) p hp

/-! ### Affine iterated fibre products -/

/-- An iterated fibre product of affine charts over an affine chart is an affine chart. -/
theorem isAffine_chartScheme_piObj {W : SmallEtale B S hS F}
    (hW : IsAffineChart B S hS F W) (E : PreZeroHypercover.{w} W)
    (hX : ∀ i, IsAffineChart B S hS F (E.X i)) (p : ℕ) (i : Fin (p + 1) → E.I₀) :
    letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.I₀),
        HasProduct (fun a ↦ Over.mk (E.f (j a))) := fun q j ↦
      DCAG.Sites.hasProduct_fibreProducts E (fun _ _ _ ↦ inferInstance) q j
    IsAffineChart B S hS F (∏ᶜ (fun a ↦ Over.mk (E.f (i a)))).left := by
  let : ∀ (q : ℕ) (j : Fin (q + 1) → E.I₀),
      HasProduct (fun a ↦ Over.mk (E.f (j a))) := fun q j ↦
    DCAG.Sites.hasProduct_fibreProducts E (fun _ _ _ ↦ inferInstance) q j
  let u : SmallEtale B S hS F ⥤ Scheme.{u} :=
    SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS
  let A : Fin (p + 1) → Over W := fun a ↦ Over.mk (E.f (i a))
  have _ : IsAffine (u.obj W) := hW
  have _ : PreservesLimit (Discrete.functor A) (Over.post (X := W) u) :=
    DCAG.Sites.preservesLimit_fibreProducts_overPost u E
      (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance) p i
  have haffhom : ∀ a, _root_.AlgebraicGeometry.IsAffineHom
      ((Over.post (X := W) u).obj (A a)).hom := fun a ↦ by
    have _ : IsAffine ((Over.post (X := W) u).obj (A a)).left := hX (i a)
    exact isAffineHom_of_isAffine _
  have _ : _root_.AlgebraicGeometry.IsAffineHom
      (∏ᶜ (fun a ↦ (Over.post (X := W) u).obj (A a))).hom :=
    isAffineHom_over_finiteProduct _ haffhom
  have haff := isAffine_of_isAffineHom (∏ᶜ (fun a ↦ (Over.post (X := W) u).obj (A a))).hom
  have e : chartScheme (∏ᶜ (fun a ↦ Over.mk (E.f (i a)))).left ≅
      (∏ᶜ (fun a ↦ (Over.post (X := W) u).obj (A a))).left :=
    (Over.forget (u.obj W)).mapIso (PreservesProduct.iso (Over.post (X := W) u) A)
  exact IsAffine.of_isIso e.hom

/-! ### The vanishing -/

/-- The finite covering families of an affine chart by affine charts. -/
abbrev affineChartCoverings (V : SmallEtale B S hS F) :
    Set { E : PreZeroHypercover.{u} V // E.sieve₀ ∈ SmallEtale.topology B S hS F V } :=
  {E | IsAffineChart B S hS F V ∧ Finite E.1.I₀ ∧ ∀ i, IsAffineChart B S hS F (E.1.X i)}

/-- `H^p(U, 𝓜) = 0` for `p > 0`, a quasi-coherent `𝒪_X`-module `𝓜` and an affine étale chart `U` of
an algebraic space `X`, for the cohomology of the underlying abelian sheaf. -/
theorem isZero_sheafCohomology_of_isAffineChart
    (M : Modules.{u, u} B S hS F hF) (hM : M.IsQuasicoherentOnSite)
    (U : SmallEtale B S hS F) (hU : IsAffineChart B S hS F U) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H'.{u + 1}
      ((SheafOfModules.toSheaf
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O))).obj M) p U) := by
  refine DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives.{
      u + 1, u, u, u + 1}
    (SmallEtale.topology B S hS F) {V | IsAffineChart B S hS F V}
    (affineChartCoverings B S hS F)
    (fun {V} E _ q j ↦
      DCAG.Sites.hasProduct_fibreProducts E.1 (fun _ _ _ ↦ inferInstance) q j)
    (fun {V} E hE ↦ ⟨hE.1, hE.2.2, fun q j ↦
      isAffine_chartScheme_piObj B S hS F hE.1 E.1 hE.2.2 q j⟩)
    (fun V hV R hR ↦ ?_) _ (fun {V} E hE q hq ↦ ?_) U hU p hp
  · obtain ⟨E, ⟨hfin, haff, hmem⟩, hle⟩ :=
      SmallEtale.exists_finite_affine_preZeroHypercover_univ V hV R hR
    exact ⟨⟨E, hmem⟩, ⟨hV, hfin, haff⟩, hle⟩
  · exact isZero_cechCohomology_succ_of_isQuasicoherentOnSite B S hS F hF M hM V hE.1 E.1
      hE.2.1 hE.2.2 E.2 q hq

/-- The derived functors of the module of sections over an affine étale chart `U` of an algebraic
space vanish on a quasi-coherent module in positive degrees. -/
theorem isZero_rightDerived_evaluation_of_isAffineChart
    (M : Modules.{u, u} B S hS F hF) (hM : M.IsQuasicoherentOnSite)
    (U : SmallEtale B S hS F) (hU : IsAffineChart B S hS F U) (p : ℕ) (hp : 0 < p) :
    IsZero (((SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
      (op U)).rightDerived p).obj M) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by lia⟩
  exact ModuleCat.isZero_iff_subsingleton.2
    (DCAG.Cohomology.ObjectSections.subsingleton_rightDerived_evaluation
      (smallEtaleRingedSite B S hS F hF).J
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) M U n
      (isZero_sheafCohomology_of_isAffineChart B S hS F hF M hM U hU (n + 1) hp))

/-- The derived functors of the abelian group of sections over an affine étale chart `U` of an
algebraic space vanish on a quasi-coherent module in positive degrees. -/
theorem isZero_rightDerived_sectionsFunctor_of_isAffineChart
    (M : Modules.{u, u} B S hS F hF) (hM : M.IsQuasicoherentOnSite)
    (U : SmallEtale B S hS F) (hU : IsAffineChart B S hS F U) (p : ℕ) (hp : 0 < p) :
    IsZero (((DCAG.Cohomology.SiteInverseLimits.sectionsFunctor
      (smallEtaleRingedSite B S hS F hF) U).rightDerived p).obj M) := by
  have e := (CategoryTheory.Functor.rightDerivedCompIso
    (SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) (op U))
    (forget₂ (ModuleCat.{u, u}
      (((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).obj.obj (op U)))
      AddCommGrpCat.{u}) p).symm.app M
  exact IsZero.of_iso ((forget₂ (ModuleCat.{u, u} (((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).obj.obj (op U))) AddCommGrpCat.{u}).map_isZero
    (isZero_rightDerived_evaluation_of_isAffineChart B S hS F hF M hM U hU p hp)) e.symm

namespace SmallEtale

open DCAG.Cohomology.ModuleDirectImageOnACover
open DCAG.SheafOfModules.Tensor (ringSheaf)

/-- If the cohomology `H^{p + 1}(U, 𝓜)` of the abelian sheaf underlying an `𝒪_X`-module `𝓜`
vanishes, measured in any universe of `Ext` groups, then so does the derived functor of the module
of sections over `U`. -/
theorem isZero_rightDerived_moduleEvaluation_of_isZero_H'_chgUniv
    [HasExt.{w} (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u})]
    (U : SmallEtale B S hS F) (p : ℕ) (M : Modules.{u, u} B S hS F hF) :
    have := enoughInjectives_modules B S hS F hF
    IsZero (Sheaf.H'.{w} ((SheafOfModules.toSheaf.{u}
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj M) (p + 1) U) →
      IsZero (((SheafOfModules.evaluation
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O)
        (op U)).rightDerived (p + 1)).obj M) := by
  intro _ h
  have : HasExt.{u + 1} (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}) :=
    hasExt_sheaf_smallEtale B S hS F
  have : EnoughInjectives (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}) :=
    enoughInjectives_sheaf_smallEtale B S hS F
  have := enoughInjectives_modules B S hS F hF
  have := hasExt_modules B S hS F hF
  exact isZero_rightDerived_evaluation_of_isZero_H'_chgUniv.{u + 1, u, w}
    (smallEtaleRingedSite B S hS F hF).J
    (ringSheaf (smallEtaleRingedSite B S hS F hF).O) U p M h

end SmallEtale

end AlgebraicGeometry.Space

end
