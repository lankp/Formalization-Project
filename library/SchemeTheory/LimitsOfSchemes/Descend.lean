/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/Descend.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import SchemeTheory.LimitsOfSchemes.AffineFaithful
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationColimit

/-!
# Presentations of modules by pullbacks along an affine morphism

A module of finite presentation on the source of an affine morphism `f` of quasi-compact schemes
with quasi-separated target is the cokernel of a morphism between pullbacks along `f` of modules of
finite presentation. It serves for the descent of modules of finite presentation to a stage of a
limit of schemes ([Stacks, Tag 01ZR], part (1)).

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_epi_app_of_epi_desc`: a directed colimit of modules
  maps onto a module of finite type only if one of its members does.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_epi_pullback_of_isFiniteType`: a quasi-coherent
  module of finite type is a quotient of the pullback of a module of finite presentation.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_iso_cokernel_pullback`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open Scheme.Modules

/- A colimit in `SheafOfModules X.ringCatSheaf` is found by instance search as one in `X.Modules`
  only
if these definitions unfold. -/
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Modules.Hom AlgebraicGeometry.Scheme.Modules.instCategory

/-! ### One stage of a directed colimit already surjects -/

/-- If a directed colimit of sheaves of modules on a quasi-compact space maps onto a sheaf `M` of
finite type, then one of the maps `φ.app j` is an epimorphism. -/
theorem exists_epi_app_of_epi_desc {X : Scheme.{u}} [CompactSpace X]
    {J : Type u} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    (D : J ⥤ X.Modules) (M : X.Modules) [M.IsFiniteType]
    (φ : D ⟶ (Functor.const J).obj M)
    [Epi (colimit.desc D (Cocone.mk M φ))] :
    ∃ j, Epi (φ.app j) := by
  have : IsConnected J := IsFiltered.isConnected J
  let H := image φ
  let ψ := image.ι φ
  let π := factorThruImage φ
  let q : colimit H ⟶ M := colimit.desc H (Cocone.mk M ψ)
  let r := colimit.desc ((Functor.const J).obj M) (constCocone J M)
  have hir : IsIso r := (colimit.isColimit _).nonempty_isColimit_iff_isIso_desc.mp
    ⟨isColimitConstCocone J M⟩
  have hqr : q = colim.map ψ ≫ r := colimit.hom_ext fun j ↦ by
    simp [q, r, H, constCocone]
  have : Mono q := by
    rw [hqr]
    exact @mono_comp _ _ _ _ _ _ inferInstance _ (@IsIso.mono_of_iso _ _ _ _ r hir)
  have hfac : colim.map π ≫ q = colimit.desc D (Cocone.mk M φ) :=
    colimit.hom_ext fun j ↦ by simp [q, H, π, ψ, image.fac]
  have : Epi (colim.map π ≫ q) := hfac.symm ▸ inferInstance
  have : Epi q := epi_of_epi (colim.map π) q
  have : IsIso q := isIso_of_mono_of_epi q
  have : (colimit H).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (asIso q).symm
  obtain ⟨j, hj⟩ :=
    DCAG.SheafOfModules.exists_epi_to_colimit_of_isFiniteType X.ringCatSheaf H
  have : Epi (colimit.ι H j) := hj
  have : Epi (π.app j) := inferInstance
  refine ⟨j, ?_⟩
  rw [show φ.app j = π.app j ≫ colimit.ι H j ≫ q by
    simp [q, H, ← NatTrans.comp_app, π, ψ, image.fac]]
  infer_instance

/-! ### A finitely presented module on the target surjects onto a finite-type module -/

/-- For an affine morphism `f : X ⟶ Y` between quasi-compact schemes with `Y` quasi-separated, every
quasi-coherent `𝒪_X`-module `M` of finite type receives an epimorphism from the pullback of an
`𝒪_Y`-module of finite presentation. -/
theorem exists_epi_pullback_of_isFiniteType
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] [CompactSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ G : Y.Modules, G.IsFinitePresentation ∧
      ∃ p : (Scheme.Modules.pullback f).obj G ⟶ M, Epi p := by
  obtain ⟨J, _, _, _, E, φ, hE, ⟨hc⟩⟩ :=
    _root_.AlgebraicGeometry.exists_directed_system_of_isFinitePresentation Y
      ((pushforward f).obj M)
  let ε : (Scheme.Modules.pullback f).obj ((pushforward f).obj M) ⟶ M :=
    (pullbackPushforwardAdjunction f).counit.app M
  have : Epi ε := epi_counit_app_of_isAffineHom f M
  let T := E ⋙ Scheme.Modules.pullback f
  let c := (Scheme.Modules.pullback f).mapCocone (Cocone.mk _ φ)
  have hc' : IsColimit c := isColimitOfPreserves (Scheme.Modules.pullback f) hc
  let θ : T ⟶ (Functor.const J).obj M :=
    { app := fun j ↦ (Scheme.Modules.pullback f).map (φ.app j) ≫ ε
      naturality := by
        intro j k g
        change (Scheme.Modules.pullback f).map (E.map g) ≫
          (Scheme.Modules.pullback f).map (φ.app k) ≫ ε = _
        rw [← Category.assoc, ← Functor.map_comp]
        simp [φ.naturality] }
  have hi : IsIso (colimit.desc T c) :=
    (colimit.isColimit T).nonempty_isColimit_iff_isIso_desc.mp ⟨hc'⟩
  have eq : colimit.desc T (Cocone.mk M θ) = colimit.desc T c ≫ ε := by
    apply colimit.hom_ext
    intro j
    simp [θ, c]
  have : Epi (colimit.desc T (Cocone.mk M θ)) := by rw [eq]; infer_instance
  obtain ⟨j, hj⟩ := exists_epi_app_of_epi_desc T M θ
  exact ⟨E.obj j, hE j, θ.app j, hj⟩

/-- The cokernel of a morphism of modules of finite presentation on a scheme is of finite
presentation. -/
theorem isFinitePresentation_cokernel {X : Scheme.{u}} {F G : X.Modules} (φ : G ⟶ F)
    [F.IsFinitePresentation] [G.IsFinitePresentation] : (cokernel φ).IsFinitePresentation :=
  DCAG.SheafOfModules.isFinitePresentation_cokernel φ

/-- For an affine morphism `f : X ⟶ Y` between quasi-compact schemes with `Y` quasi-separated, every
`𝒪_X`-module of finite presentation is the cokernel of a morphism between the pullbacks of two
`𝒪_Y`-modules of finite presentation. -/
theorem exists_iso_cokernel_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [CompactSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (F : X.Modules) [F.IsFinitePresentation] :
    ∃ H G : Y.Modules, H.IsFinitePresentation ∧ G.IsFinitePresentation ∧
      ∃ φ : (Scheme.Modules.pullback f).obj H ⟶ (Scheme.Modules.pullback f).obj G,
        Nonempty (F ≅ cokernel φ) := by
  obtain ⟨G, hG, p, hp⟩ := exists_epi_pullback_of_isFiniteType f F
  have : ((Scheme.Modules.pullback f).obj G).IsFinitePresentation :=
    isFinitePresentation_pullback f G
  have : ((Scheme.Modules.pullback f).obj G).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback f G inferInstance
  have : (kernel p).IsQuasicoherent := inferInstance
  have : (kernel p).IsFiniteType :=
    DCAG.SheafOfModules.LocalKernel.kernel_isFiniteType_of_epi_from_finiteType p
  obtain ⟨H, hH, q, hq⟩ := exists_epi_pullback_of_isFiniteType f (kernel p)
  let hpC : IsColimit (CokernelCofork.ofπ p (kernel.condition p)) :=
    Abelian.epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι p) (kernel.condition p)) (kernelIsKernel p)
  exact ⟨H, G, hH, hG, q ≫ kernel.ι p, ⟨(cokernelEpiComp q (kernel.ι p) ≪≫
    (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso hpC).symm⟩⟩

end DCAG.AlgebraicGeometry.ModuleLimits
