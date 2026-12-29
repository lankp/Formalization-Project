/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleAffinePushforwardExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherentUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramIsoDetection
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import Preliminaries.Tags.StacksAttribute

/-!
# The direct image along an affine morphism on quasi-coherent modules

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces over a scheme `S` of a big fppf site
`B`.  This file proves the properties of `f_*` on quasi-coherent modules which the proof of
Stacks 0CW8 uses: on a map `v : F ⟶ G` of quasi-coherent `𝒪_X`-modules it preserves and
reflects isomorphisms, monomorphisms, epimorphisms and vanishing.  The quasi-coherence of `f_*F`
itself (the first assertion of Stacks 07U8) is
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_isAffineHom_unconditional`.

In the source these properties come from Stacks 08AI: `f_*` is an equivalence of quasi-coherent
`𝒪_X`-modules with quasi-coherent `f_*𝒪_X`-modules, hence "a faithful, exact functor reflecting
isomorphisms, injective maps, and surjective maps".  Here they are proved directly on the
sections over affine charts, without the equivalence.

## Main results

* `AlgebraicGeometry.Space.exists_affine_chart_bijective_modulePushforwardCounitApp`: over an
  affine chart `V` of `Y`, the sections of `f_*F` are the sections of `F` over the affine chart
  `V ×_Y X` of `X`.
* `AlgebraicGeometry.Space.epi_of_surjective_affineChartDiagram` and
  `AlgebraicGeometry.Space.eq_zero_of_affineChartDiagram`: surjectivity and vanishing of a map of
  modules are checked on the source charts of the affine chart diagrams over a morphism.

## Proof

For an affine étale chart `V` of `Y`, the algebraic space `V ×_Y X` is an affine étale chart `W`
of `X` (`AlgebraicGeometry.Space.exists_affine_chart_isIso_chartLift`), and the sections of
`f_*F` over `V` are the sections of `F` over `W`.  Every source chart `U` of an affine chart
diagram `U ⟶ V` over `f` maps to `W`, and for quasi-coherent `F` the sections over `U` are the
base change of those over `W` (Stacks 03DX,
`isCartesianOnAffineCharts_of_isQuasicoherentOnSite`).  So vanishing of `v` over `U` follows
from vanishing of `f_*v` over `V`, and those charts `U` cover `X` (Stacks 03G2).  Hence `f_*`
reflects vanishing of maps out of a quasi-coherent module; it reflects monomorphisms because the
kernel inclusion vanishes after `f_*`, and epimorphisms because the cokernel projection does.
In the other direction, an epimorphism of quasi-coherent modules is surjective over every affine
chart (`surjective_val_app_of_epi_of_isQuasicoherentOnSite`), so `f_*v` is surjective over every
affine chart of `Y`.

## References

* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
* [Stacks Project, Tag 08AI](https://stacks.math.columbia.edu/tag/08AI)
* [Stacks Project, Tag 0CW8](https://stacks.math.columbia.edu/tag/0CW8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The affine chart above an affine chart of the target -/

section Chart

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- **The sections of a direct image along an affine morphism over an affine chart.**  For an
affine `f : X ⟶ Y` and an affine étale chart `V` of `Y` there is an affine étale chart `W` of `X`
with a chart diagram `W ⟶ V` over `f` such that the canonical map
`(f_*F)(V) ⟶ F(W)` of `AlgebraicGeometry.Space.modulePushforwardCounitApp` is bijective for every
`𝒪_X`-module `F`, and the source chart of every chart diagram over `f` with target `V` maps to
`W`. -/
theorem exists_affine_chart_bijective_modulePushforwardCounitApp (hf : IsAffineHom B S hS f.hom)
    (V : SmallEtale B S hS Y.1) (hV : IsAffine (chartScheme V)) :
    ∃ (W : SmallEtale B S hS X.1)
      (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
      (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom),
      IsAffine (chartScheme W) ∧
      (∀ F : Modules.{u, u} B S hS X.1 X.2,
        Function.Bijective (modulePushforwardCounitApp B S hS f F ⟨W, V, b, hb⟩)) ∧
      ∀ (U : SmallEtale B S hS X.1)
        (g : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V),
        U.1.hom ≫ f.hom = yoneda.map g ≫ V.1.hom → Nonempty (U ⟶ W) := by
  obtain ⟨W, b, hb, hWa, hiso⟩ := exists_affine_chart_isIso_chartLift f hf V hV
  let e : ChartDiagram B S hS X.1 Y.1 f.hom := ⟨W, V, b, hb⟩
  have hsurj : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map
      (chartLift B S hS f e)).hom :=
    isSurjective_of_isIso B S hS ((SpacesEtale.toSpaces B S hS X ⋙ ObjectProperty.ι _).map
      (chartLift B S hS f e))
  have hpbW : IsPullback ((comparisonFunctor B S hS X).map (𝟙 W))
      ((comparisonFunctor B S hS X).map (𝟙 W)) (chartLift B S hS f e) (chartLift B S hS f e) := by
    rw [CategoryTheory.Functor.map_id]
    exact IsKernelPair.id_of_mono _
  have hk : IsSurjective B S hS
      ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map (𝟙 W))).hom := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact isSurjective_of_isIso B S hS (𝟙 _)
  refine ⟨W, b, hb, hWa, fun F => ⟨injective_modulePushforwardCounitApp f F e hsurj, fun p =>
    exists_modulePushforwardCounitApp_eq f F e hsurj (𝟙 W) (𝟙 W) hpbW (𝟙 W) hk p rfl⟩, ?_⟩
  intro U g comm
  have := comparisonFunctor_full B S hS X
  exact ⟨(comparisonFunctor B S hS X).preimage
    (chartLift B S hS f ⟨U, V, g, comm⟩ ≫ inv (chartLift B S hS f e))⟩

end Chart

/-! ### Properties checked on the affine chart diagrams -/

section ChartDiagram

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y) {M N : Modules.{u, u} B S hS X.1 X.2}
  (φ : M ⟶ N)

/-- **A morphism of `𝒪_X`-modules surjective on the sections over the source chart of every
affine chart diagram over `g` is an epimorphism**: those charts generate a covering sieve of
every étale chart (Stacks 03G2), so the morphism is locally surjective. -/
theorem epi_of_surjective_affineChartDiagram
    (h : ∀ d : ChartDiagram B S hS X.1 Y.1 g.hom, IsAffine (chartScheme d.U) →
      IsAffine (chartScheme d.V) → Function.Surjective (φ.val.app (op d.U))) :
    Epi φ := by
  have hcov := generate_affineChartDiagram_mem_topology B S hS g (fun _ => True)
    (fun _ _ => trivial)
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective φ ⟨fun {U} s => ?_⟩
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_ (hcov U)
  rintro W b ⟨Z, l, a, ⟨hZ, d, rfl, hV, -⟩, rfl⟩
  refine (Presheaf.imageSieve _ s).downward_closed ?_ l
  obtain ⟨t, ht⟩ := h d hZ hV (((PresheafOfModules.toPresheaf _).obj N.val).map a.op s)
  exact ⟨t, ht⟩

end ChartDiagram

/-! ### The direct image along an affine morphism -/

section Pushforward

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

variable (hf : IsAffineHom B S hS f.hom) {M N : Modules.{u, u} B S hS X.1 X.2}
include hf

/-- **The direct image along an affine morphism preserves epimorphisms of quasi-coherent
modules.**  Over an affine chart `V` of `Y` the map `f_*v` is the map `v` over the affine chart
`V ×_Y X` of `X`, which is surjective by Stacks 03DW. -/
theorem epi_modulePushforward_map_of_isAffineHom (hM : M.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite) (φ : M ⟶ N) [Epi φ] :
    Epi ((modulePushforward B S hS f).map φ) := by
  refine epi_of_surjective_affineChartDiagram (𝟙 Y) _ fun d hU _ z => ?_
  obtain ⟨W, b, hb, hWa, hbij, -⟩ :=
    exists_affine_chart_bijective_modulePushforwardCounitApp f hf d.U hU
  obtain ⟨m, hm⟩ := surjective_val_app_of_epi_of_isQuasicoherentOnSite φ inferInstance hM hN W hWa
    (modulePushforwardCounitApp B S hS f N ⟨W, d.U, b, hb⟩ z)
  obtain ⟨z', rfl⟩ := (hbij M).2 m
  exact ⟨z', (hbij N).1 ((modulePushforwardCounitApp_map B S hS f φ _ z').trans hm)⟩

end Pushforward

end AlgebraicGeometry.Space

end
