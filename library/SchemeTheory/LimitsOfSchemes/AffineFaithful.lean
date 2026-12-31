/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/AffineFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic

/-!
# Pushforward along an affine morphism is faithful on quasi-coherent modules

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.eq_of_pushforward_map_eq`: faithfulness.
* `DCAG.AlgebraicGeometry.ModuleLimits.epi_counit_app_of_isAffineHom`: the counit of
  `pullback f ⊣ pushforward f` is an epimorphism at quasi-coherent modules for affine `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-- Two morphisms of sheaves of modules that agree on the sections over an open agree on those over
an equal open. -/
theorem hom_app_eq_of_opens_eq {X : Scheme.{u}} {F G : X.Modules} {χ χ' : F ⟶ G}
    {U V : X.Opens} (hUV : U = V) (h : χ.app V = χ'.app V) (a : Γ(F, U)) :
    χ.app U a = χ'.app U a := by
  subst hUV
  exact congrArg (fun k ↦ (ConcreteCategory.hom k) a) h

/-- Pushforward along an affine morphism of schemes is faithful on quasi-coherent modules (compare
[Stacks, Tag 01SB]). -/
theorem eq_of_pushforward_map_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] {M N : X.Modules}
    [hM : M.IsQuasicoherent] [hN : N.IsQuasicoherent] {g h : M ⟶ N}
    (hgh : (pushforward f).map g = (pushforward f).map h) : g = h := by
  let W : Y.affineOpens → X.Opens := fun V ↦ f ⁻¹ᵁ V.1
  have hW : ∀ x : X, ∃ a, x ∈ W a := by
    intro x
    have hx : f.base x ∈ (⊤ : Y.Opens) := trivial
    rw [← AlgebraicGeometry.iSup_affineOpens_eq_top Y] at hx
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨V, hV⟩
  have hpush : ∀ V : Y.Opens, g.app (f ⁻¹ᵁ V) = h.app (f ⁻¹ᵁ V) := fun V ↦
    congrArg (fun k ↦ Scheme.Modules.Hom.app k V) hgh
  refine hom_ext_of_restrict_cover W hW fun a ↦ ?_
  have hWa : IsAffineOpen (W a) := IsAffineHom.isAffine_preimage _ a.2
  have : IsAffine (W a).toScheme := hWa
  have hMq : (M.restrict (W a).ι).IsQuasicoherent := inferInstance
  have hNq : (N.restrict (W a).ι).IsQuasicoherent := inferInstance
  exact hom_ext_of_app_top fun m ↦
    hom_app_eq_of_opens_eq (Scheme.Opens.ι_image_top (W a)) (hpush a.1) m

/-- For an affine morphism of schemes, the counit of `pullback f ⊣ pushforward f` is an epimorphism
at every quasi-coherent module. -/
theorem epi_counit_app_of_isAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction f).counit.app M) := by
  let adj := pullbackPushforwardAdjunction f
  let ε : (Scheme.Modules.pullback f).obj ((pushforward f).obj M) ⟶ M := adj.counit.app M
  have hqc : ((Scheme.Modules.pullback f).obj ((pushforward f).obj M)).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback f _
  have hck : (cokernel ε).IsQuasicoherent := inferInstance
  refine Abelian.epi_of_cokernel_π_eq_zero _
    (eq_of_pushforward_map_eq f (M := M) (N := cokernel ε) (g := cokernel.π ε) (h := 0) ?_)
  rw [Functor.map_zero]
  calc (pushforward f).map (cokernel.π ε)
      = adj.unit.app ((pushforward f).obj M) ≫
          (pushforward f).map ε ≫ (pushforward f).map (cokernel.π ε) := by
        rw [← Category.assoc, adj.right_triangle_components]
        exact (Category.id_comp _).symm
    _ = 0 := by
        rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]

/-! ### The restricted direct image is faithful -/

/-- For an affine morphism `f : X ⟶ S`, the direct image over `f_* 𝒪_X`, restricted to
quasi-coherent modules, is faithful. -/
instance faithful_affineQuasicoherentPushforward {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffineHom f] :
    (AffineQcohEquivalence.affineQuasicoherentPushforward f).Faithful where
  map_injective {M N} g h hgh := by
    have h1 : ((AffineQcohEquivalence.affineQuasicoherentPushforward f).map g).hom
        = ((AffineQcohEquivalence.affineQuasicoherentPushforward f).map h).hom := by rw [hgh]
    exact CategoryTheory.ObjectProperty.hom_ext _
      (eq_of_pushforward_map_eq f (hM := M.property) (hN := N.property)
        (congrArg (SheafOfModules.restrictScalars f.toRingCatSheafHom).map h1))

end DCAG.AlgebraicGeometry.ModuleLimits
