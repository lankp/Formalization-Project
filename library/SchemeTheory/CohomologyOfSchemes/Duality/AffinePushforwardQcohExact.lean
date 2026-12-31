/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/AffinePushforwardQcohExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.Operations
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Exactness of the direct image along an affine morphism

Let `h : T ⟶ S` be an affine morphism.  The direct image `h_*` of modules is left exact, and it
preserves epimorphisms, cokernels and coequalizers of quasi-coherent modules.

## Main results

* `epi_pushforward_map`: epimorphisms.
* `preservesColimit_parallelPair_zero`, `preservesColimit_parallelPair`,
  `preservesColimit_walkingParallelPair`: cokernels and coequalizers.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XC, 0FZE
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.AffineQcohExactness

variable {T S : Scheme.{u}} (h : T ⟶ S)

/-- The direct image of modules is left exact. -/
instance preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (Scheme.Modules.pushforward h) :=
  have : (Scheme.Modules.pushforward h).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).isRightAdjoint
  inferInstance

/-- The direct image along an affine morphism takes epimorphisms of quasi-coherent modules to
epimorphisms. -/
theorem epi_pushforward_map [IsAffineHom h]
    {M N : T.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (ψ : M ⟶ N) [Epi ψ] :
    Epi ((Scheme.Modules.pushforward h).map ψ) := by
  apply DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective
  refine ⟨fun {V} s ↦ ?_⟩
  intro x hx
  obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens hx
  refine ⟨W, homOfLE hWV, ?_, hxW⟩
  obtain ⟨t, ht⟩ := _root_.AlgebraicGeometry.epi_app_of_isAffineOpen ψ (h ⁻¹ᵁ W)
    (hW.preimage h) (((Scheme.Modules.pushforward h).obj N).presheaf.map (homOfLE hWV).op s)
  exact ⟨t, ht⟩

/-- The direct image along an affine morphism preserves cokernels of morphisms of quasi-coherent
modules. -/
theorem preservesColimit_parallelPair_zero [IsAffineHom h]
    {A B : T.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent] (g : A ⟶ B) :
    PreservesColimit (parallelPair g 0) (Scheme.Modules.pushforward h) := by
  have : (cokernel g).IsQuasicoherent := inferInstance
  have : (Abelian.image g).IsQuasicoherent :=
    inferInstanceAs ((kernel (cokernel.π g)).IsQuasicoherent)
  set F := Scheme.Modules.pushforward h with hF
  have hepi : Epi (F.map (cokernel.π g)) := epi_pushforward_map h (cokernel.π g)
  have hker : IsLimit (KernelFork.ofι (F.map (kernel.ι (cokernel.π g)))
      (by simp [← F.map_comp]) : Fork (F.map (cokernel.π g)) 0) :=
    isLimitForkMapOfIsLimit' F (kernel.condition (cokernel.π g))
      (kernelIsKernel (cokernel.π g))
  have hcok := Abelian.epiIsCokernelOfKernel _ hker
  have hfac : F.map g = F.map (Abelian.factorThruImage g) ≫
      F.map (kernel.ι (cokernel.π g)) := by
    rw [← F.map_comp, Abelian.image.fac]
  have hepi2 : Epi (F.map (Abelian.factorThruImage g)) :=
    epi_pushforward_map h (Abelian.factorThruImage g)
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel g) ?_
  refine (isColimitMapCoconeCoforkEquiv' F (cokernel.condition g)).symm ?_
  exact isCokernelEpiComp hcok (F.map (Abelian.factorThruImage g)) hfac

/-- The direct image along an affine morphism preserves coequalizers of morphisms of quasi-coherent
modules. -/
theorem preservesColimit_parallelPair [IsAffineHom h]
    {A B : T.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent] (u v : A ⟶ B) :
    PreservesColimit (parallelPair u v) (Scheme.Modules.pushforward h) := by
  set F := Scheme.Modules.pushforward h with hF
  have hbase : PreservesColimit (parallelPair (u - v) 0) F :=
    preservesColimit_parallelPair_zero h _
  have hw : u ≫ cokernel.π (u - v) = v ≫ cokernel.π (u - v) := by
    rw [← sub_eq_zero, ← Preadditive.sub_comp, cokernel.condition]
  refine preservesColimit_of_preserves_colimit_cocone
    (Preadditive.isColimitCoforkOfCokernelCofork (cokernelIsCokernel (u - v))) ?_
  refine (isColimitMapCoconeCoforkEquiv F hw).symm ?_
  have hcokF : IsColimit (CokernelCofork.ofπ (F.map (cokernel.π (u - v)))
      (show F.map (u - v) ≫ F.map (cokernel.π (u - v)) = 0 by
        rw [← F.map_comp, cokernel.condition, F.map_zero]) : Cofork (F.map (u - v)) 0) :=
    isColimitOfHasCokernelOfPreservesColimit F (u - v)
  refine Cofork.IsColimit.mk' _ fun s ↦ ?_
  have hs : F.map (u - v) ≫ s.π = 0 := by
    have hc := s.condition
    rw [Functor.map_sub, Preadditive.sub_comp, hc, sub_self]
  have hfac := hcokF.fac (CokernelCofork.ofπ s.π hs) WalkingParallelPair.one
  refine ⟨hcokF.desc (CokernelCofork.ofπ s.π hs), hfac, fun {m} hm ↦ ?_⟩
  refine Cofork.IsColimit.hom_ext hcokF ?_
  have hm' : F.map (cokernel.π (u - v)) ≫ m = s.π := hm
  change F.map (cokernel.π (u - v)) ≫ m = F.map (cokernel.π (u - v)) ≫ _
  rw [hm']
  exact hfac.symm

/-- The direct image along an affine morphism preserves the colimit of every pair of parallel
morphisms of quasi-coherent modules. -/
theorem preservesColimit_walkingParallelPair [IsAffineHom h] (D : WalkingParallelPair ⥤ T.Modules)
    (h₀ : (D.obj WalkingParallelPair.zero).IsQuasicoherent)
    (h₁ : (D.obj WalkingParallelPair.one).IsQuasicoherent) :
    PreservesColimit D (Scheme.Modules.pushforward h) :=
  have := h₀
  have := h₁
  have : PreservesColimit (parallelPair (D.map WalkingParallelPairHom.left)
      (D.map WalkingParallelPairHom.right)) (Scheme.Modules.pushforward h) :=
    preservesColimit_parallelPair h _ _
  preservesColimit_of_iso_diagram _ (diagramIsoParallelPair D).symm

end DCAG.AlgebraicGeometry.AffineQcohExactness
