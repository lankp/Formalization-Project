/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelIdealAffineChartFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactKernelQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeOnSiteAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSchemeStructureSharp
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Kernel ideal sheaves of finite type

Let $f : X → Y$ be a representable quasi-compact morphism of algebraic spaces. The kernel of $𝒪_Y →
f_*𝒪_X$ is of finite type if and only if, for each affine étale chart $C$ of $Y$, the kernel of
$Γ(C, 𝒪) → Γ(X ×_Y C, 𝒪)$ is a finitely generated ideal.

## Main results

* `AlgebraicGeometry.Space.ker_structureSharp_app_eq_ker_appTop`: the sections of the kernel over an
  étale chart.
* `AlgebraicGeometry.Space.isFiniteTypeOnSite_kernelIdealSheaf_iff_forall_affine_fg_ker`: the
  equivalence above.
* `AlgebraicGeometry.Space.isFiniteTypeOnSite_kernelIdealSheaf_of_isFinitePresentation`: the ideal
  sheaf of a closed immersion of finite presentation is of finite type.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : AlgebraicSpaces B S hS}

/-- Over an étale chart `C` of $Y$, the kernel of $𝒪_Y → f_*𝒪_X$ is the kernel of the pullback of
functions along $X ×_Y C → C$. -/
theorem ker_structureSharp_app_eq_ker_appTop (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (C : SmallEtale B S hS Y.1) :
    RingHom.ker ((structureSharp B S hS f).hom.app (op C)).hom =
      RingHom.ker ((BigFppfOver.toScheme B S hS).map (hf.snd C.1.hom)).appTop.hom := by
  let := isContinuous_smallBaseChange B S hS f hf
  have hinj : Function.Injective
      ((chartProjectionSharpDirectImage B S hS f hf).hom.app (op C)).hom :=
    injective_ringSheafIso_app B S hS Y
      (asIso (chartProjectionSharpDirectImage B S hS f hf)) (op C)
  have happ : ∀ x, ((chartProjectionSharpDirectImage B S hS f hf).hom.app (op C)).hom
        (((structureSharp B S hS f).hom.app (op C)).hom x)
      = ((BigFppfOver.toScheme B S hS).map (hf.snd C.1.hom)).appTop.hom x := fun x ↦
    congrArg
      (fun t : structureRingSheaf B S hS Y ⟶
          ((smallBaseChange B S hS f hf).sheafPushforwardContinuous RingCat.{u}
            (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
            (structureRingSheaf B S hS X) ↦ (t.hom.app (op C)).hom x)
      (structureSharp_comp_chartProjectionSharpDirectImage B S hS f hf)
  refine Ideal.ext fun a ↦
    ⟨fun ha ↦ RingHom.mem_ker.2 ?_, fun ha ↦ RingHom.mem_ker.2 ?_⟩
  · refine (happ a).symm.trans ?_
    rw [RingHom.mem_ker.1 ha]
    exact map_zero _
  · exact (map_eq_zero_iff _ hinj).1 ((happ a).trans (RingHom.mem_ker.1 ha))

/-- For a quasi-compact morphism `f`, the kernel of $𝒪_Y → f_*𝒪_X$ is of finite type if and only if
its sections over each affine étale chart form a finitely generated ideal. -/
theorem isFiniteTypeOnSite_kernelIdealSheaf_iff_forall_affine_fg (f : X ⟶ Y)
    (hqc : IsQuasiCompact B S hS f.hom) :
    SheafOfModules.IsFiniteTypeOnSite (kernelIdealSheaf B S hS f).toSheafOfModules ↔
      ∀ C : (smallEtaleRingedSite B S hS Y.1 Y.2).C,
        IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj C) →
          (RingHom.ker ((structureSharp B S hS f).hom.app (op C)).hom).FG :=
  Iff.trans (isFiniteTypeOnSite_iff_forall_affine_moduleFinite B S hS Y.1 Y.2 _
      (isCartesianOnAffineCharts_kernelIdealSheaf B S hS f hqc))
    (forall_congr' fun C ↦ imp_congr_right fun _ ↦
      Module.Finite.iff_fg (N := RingHom.ker ((structureSharp B S hS f).hom.app (op C)).hom))

/-- For a representable quasi-compact morphism `f`, the kernel of $𝒪_Y → f_*𝒪_X$ is of finite type
if and only if, for each affine étale chart `C` of $Y$, the kernel of the pullback of functions
along $X ×_Y C → C$ is a finitely generated ideal. -/
theorem isFiniteTypeOnSite_kernelIdealSheaf_iff_forall_affine_fg_ker (f : X ⟶ Y)
    (hqc : IsQuasiCompact B S hS f.hom) (hf : yoneda.relativelyRepresentable f.hom) :
    SheafOfModules.IsFiniteTypeOnSite (kernelIdealSheaf B S hS f).toSheafOfModules ↔
      ∀ C : (smallEtaleRingedSite B S hS Y.1 Y.2).C,
        IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj C) →
          (RingHom.ker
            ((BigFppfOver.toScheme B S hS).map (hf.snd C.1.hom)).appTop.hom).FG :=
  Iff.trans (isFiniteTypeOnSite_kernelIdealSheaf_iff_forall_affine_fg B S hS f hqc)
    (forall_congr' fun C ↦ imp_congr_right fun _ ↦
      iff_of_eq (congrArg Submodule.FG (ker_structureSharp_app_eq_ker_appTop B S hS f hf C)))

/-! ### Closed immersions of finite presentation -/

/-- The ideal sheaf of a closed immersion of finite presentation is of finite type. -/
@[ega "IV 8.6.1" "Necessary direction"]
theorem isFiniteTypeOnSite_kernelIdealSheaf_of_isFinitePresentation (i : X ⟶ Y)
    (hi : IsClosedImmersion B S hS i.hom) (h : IsFinitePresentation B S hS i.hom) :
    SheafOfModules.IsFiniteTypeOnSite (kernelIdealSheaf B S hS i).toSheafOfModules := by
  refine (isFiniteTypeOnSite_kernelIdealSheaf_iff_forall_affine_fg_ker B S hS i
    (isQuasiCompact_of_isClosedImmersion' B S hS hi) hi.rep).2 fun C hC ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj C.1.left) := hC
  have hqEtale : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (hi.rep.fst C.1.hom) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (hi.rep.isPullback C.1.hom).flip C.property
  have hq : _root_.AlgebraicGeometry.LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd C.1.hom)) :=
    h.1 _ C.1.left (hi.rep.fst C.1.hom) C.1.hom (hi.rep.snd C.1.hom) hqEtale C.property
      ((hi.rep.isPullback C.1.hom).w).symm
  have hclosed : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd C.1.hom)) := hi.property_snd C.1.hom
  have hfg := (_root_.AlgebraicGeometry.locallyOfFinitePresentation_iff_fg_ker _).1 hq
    ⟨⊤, isAffineOpen_top _⟩
  rwa [Scheme.Hom.ker_apply] at hfg

end AlgebraicGeometry.Space

end
