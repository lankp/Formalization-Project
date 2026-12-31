/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealMultipleGlobalFunctionsBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerCohomologyReesFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic

/-!
# Global functions with values in a power of an ideal

Let `X` be proper over an affine scheme with Noetherian ring `A` and `I ⊆ A` an ideal. There is a
constant `c` such that a global function of `X` with values in `Iᵐ 𝒪_X` lies in `Iᵐ⁻ᶜ Γ(X, 𝒪_X)` for
`m ≥ c`.

## References

* [Stacks Project, Tag 08AY](https://stacks.math.columbia.edu/tag/08AY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DirectSum
open DCAG.Cohomology.SiteModules DCAG.Blowup DCAG.RingTheory
open scoped IsMulCommutative

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] hasInjectiveResolutions_modules

section Bound

variable {X : AlgebraicSpaces B S hS} {A : Type u} [CommRing A]
  (φ : A →+* ↥(GlobalSectionRing ((DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS X.1 X.2).O))))

/-- The isomorphism of `H⁰(X, -)` with global sections. -/
abbrev spaceCohomologyZeroIso (X : AlgebraicSpaces B S hS) :
    spaceCohomology B S hS X 0 ≅
      globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) :=
  haveI := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS X.1 X.2
  Functor.rightDerivedZeroIsoSelf _

/-- A global function with values in `J 𝒪_X` lies in the image of `H⁰(X, J 𝒪_X)`. -/
theorem mem_range_cohomologyResMap_idealMultipleι (J : Ideal A)
    (x : (structureSheafModule B S hS X).sections)
    (hx : ∀ W : (SmallEtale B S hS X.1)ᵒᵖ,
      x.eval W ∈ Set.range ((idealMultipleι φ (structureSheafModule B S hS X) J).val.app W)) :
    (spaceCohomologyZeroIso X).inv.app (structureSheafModule B S hS X) x ∈
      LinearMap.range (cohomologyResMap φ 0
        (idealMultipleι φ (structureSheafModule B S hS X) J)) := by
  choose y hy using hx
  have hinj : ∀ W, Function.Injective
      ((idealMultipleι φ (structureSheafModule B S hS X) J).val.app W) :=
    fun W ↦ DCAG.SheafOfModules.injective_app_of_mono
      (idealMultipleι φ (structureSheafModule B S hS X) J) W
  let t : (idealMultiple φ (structureSheafModule B S hS X) J).sections :=
    ⟨fun W ↦ y W, fun {W W'} g ↦ hinj W'
      ((PresheafOfModules.naturality_apply
        (idealMultipleι φ (structureSheafModule B S hS X) J).val g (y W)).trans
        ((congrArg (fun z ↦ (structureSheafModule B S hS X).val.map g z) (hy W)).trans
          ((x.2 g).trans (hy W').symm)))⟩
  have ht : (globalSectionsFunctor.{u + 1, u, u, u} _).map
      (idealMultipleι φ (structureSheafModule B S hS X) J) t = x :=
    Subtype.ext (funext fun W ↦ hy W)
  refine ⟨(spaceCohomologyZeroIso X).inv.app _ t, ?_⟩
  have hnat := (spaceCohomologyZeroIso X).inv.naturality
    (idealMultipleι φ (structureSheafModule B S hS X) J)
  have h : ((spaceCohomologyZeroIso X).inv.app (structureSheafModule B S hS X)).hom
        (((globalSectionsFunctor.{u + 1, u, u, u} _).map
          (idealMultipleι φ (structureSheafModule B S hS X) J)).hom t) =
      ((spaceCohomology B S hS X 0).map (idealMultipleι φ (structureSheafModule B S hS X) J)).hom
        (((spaceCohomologyZeroIso X).inv.app _).hom t) :=
    congrArg (fun m ↦ ModuleCat.Hom.hom m t) hnat
  exact h.symm.trans
    (congrArg (fun z ↦ ((spaceCohomologyZeroIso X).inv.app
      (structureSheafModule B S hS X)).hom z) ht)

/-- A linear map `M ⟶ N` takes `I M` to `I N`. -/
theorem _root_.Submodule.mem_smul_top_of_mem_smul_top_map {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (L : M →ₗ[R] N) (I : Ideal R)
    {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) : L x ∈ I • (⊤ : Submodule R N) :=
  Submodule.smul_top_le_comap_smul_top I L hx

/-- A global section of the module `𝒪_X` as a global function. -/
abbrev unitSectionsToRing (x : (structureSheafModule B S hS X).sections) :
    ↥(GlobalSectionRing ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O))) :=
  ⟨x.1, x.2⟩

/-- An element of `I Γ(X, 𝒪_X)` lies in the ideal generated by the image of `I`. -/
theorem unitSectionsToRing_mem_map_of_mem_smul_top (I : Ideal A)
    (x : (ModuleCat.restrictScalars φ).obj
      ((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)).obj (structureSheafModule B S hS X)))
    (hx : x ∈ I • (⊤ : Submodule A ((ModuleCat.restrictScalars φ).obj
      ((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)).obj (structureSheafModule B S hS X))))) :
    unitSectionsToRing x ∈ Ideal.map φ I := by
  refine Submodule.smul_induction_on hx (fun r hr n _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · change φ r * unitSectionsToRing n ∈ _
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ hr)
  · change unitSectionsToRing a + unitSectionsToRing b ∈ _
    exact Ideal.add_mem _ ha hb

/-- If `⨁ H⁰(X, Iⁿ 𝒪_X)` is finite over the Rees algebra, then there is a `c` such that a global
function with values in `Iᵐ 𝒪_X` lies in the ideal generated by `Iᵐ⁻ᶜ`, for all `m ≥ c`. -/
theorem exists_mem_map_pow_of_isReesFinite [IsNoetherianRing A] (I : Ideal A)
    (h : (cohomologyIdealPowerSystem φ (structureSheafModule B S hS X) I 0).IsReesFinite) :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m → ∀ x : (structureSheafModule B S hS X).sections,
      (∀ W : (SmallEtale B S hS X.1)ᵒᵖ,
        x.eval W ∈ Set.range
          ((idealMultipleι φ (structureSheafModule B S hS X) (I ^ m)).val.app W)) →
      unitSectionsToRing x ∈ Ideal.map φ (I ^ (m - c)) := by
  obtain ⟨c, -, h2⟩ := exists_cohomologyIdealPower_bounds_of_isReesFinite φ
    (structureSheafModule B S hS X) I 0 h
  refine ⟨c, fun m hm x hx ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_range_cohomologyResMap_idealMultipleι φ (I ^ m) x hx
  have hle : I ^ m ≤ I ^ 0 := Ideal.pow_le_pow_right (Nat.zero_le m)
  have hfac : cohomologyResMap φ 0 (idealMultipleι φ (structureSheafModule B S hS X) (I ^ m)) z =
      cohomologyIdealPowerProj φ (structureSheafModule B S hS X) I 0 0
        (cohomologyIdealPowerTr φ (structureSheafModule B S hS X) I 0 (Nat.zero_le m) z) := by
    rw [cohomologyIdealPowerProj, cohomologyIdealPowerTr, cohomologyResMap_comp_apply,
      idealMultipleMap_one_ι φ (structureSheafModule B S hS X) hle]
  have hTr := h2 0 m (Nat.zero_le m) (by lia) ⟨z, rfl⟩
  rw [Nat.sub_zero] at hTr
  have h0 := Submodule.mem_smul_top_of_mem_smul_top_map
    (cohomologyIdealPowerProj φ (structureSheafModule B S hS X) I 0 0) (I ^ (m - c)) hTr
  rw [← hfac, hz] at h0
  have h1 := Submodule.mem_smul_top_of_mem_smul_top_map
    ((ModuleCat.restrictScalars φ).map
      ((spaceCohomologyZeroIso X).hom.app (structureSheafModule B S hS X))).hom
    (I ^ (m - c)) h0
  have e : ((ModuleCat.restrictScalars φ).map
      ((spaceCohomologyZeroIso X).hom.app (structureSheafModule B S hS X))).hom
        ((spaceCohomologyZeroIso X).inv.app (structureSheafModule B S hS X) x) = x :=
    congrArg (fun g ↦ ModuleCat.Hom.hom g x)
      ((spaceCohomologyZeroIso X).inv_hom_id_app (structureSheafModule B S hS X))
  rw [e] at h1
  exact unitSectionsToRing_mem_map_of_mem_smul_top φ _ x h1

end Bound

section Proper

variable {X : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]

/-- Let `X` be locally Noetherian and proper over an affine scheme with Noetherian ring `A`, and `I
⊆ A` an ideal. There is a `c` such that a global function with values in `Iᵐ 𝒪_X` lies in the ideal
generated by `Iᵐ⁻ᶜ`, for all `m ≥ c`. -/
theorem exists_mem_map_pow_of_isProper
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)]
    (f : X ⟶ schemeSpace V) (hf : IsProper B S hS f.hom)
    [Fact (HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))]
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m → ∀ x : (structureSheafModule B S hS X).sections,
      (∀ W : (SmallEtale B S hS X.1)ᵒᵖ, x.eval W ∈ Set.range
        ((idealMultipleι (pullbackToGlobalFunctions B S hS X V f) (structureSheafModule B S hS X)
          (I ^ m)).val.app W)) →
      unitSectionsToRing x ∈ Ideal.map (pullbackToGlobalFunctions B S hS X V f) (I ^ (m - c)) :=
  exists_mem_map_pow_of_isReesFinite (pullbackToGlobalFunctions B S hS X V f) I
    (isReesFinite_cohomologyIdealPowerSystem_of_isAffine (RingEquiv.refl _) f hf
      (pullbackToGlobalFunctions B S hS X V f) (fun _ ↦ rfl) (structureSheafModule B S hS X) I 0)

end Proper

end AlgebraicGeometry.Space
