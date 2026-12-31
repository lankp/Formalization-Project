/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleAffineFiniteTypeSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffineFlatRefinement

/-!
# Sections of a quasi-coherent module of finite type over an affine object

Let `S` be a scheme of a big étale site and `𝓖` a quasi-coherent sheaf of modules of finite type on
the small étale site of `S`. The sections of `𝓖` over an affine object form a finite module over the
ring of global functions of that object.

## Main results

* `DCAG.SheafOfModules.generates_pushforward`: sections that generate a sheaf of modules on a site
  generate its restriction to a cocontinuous subsite.
* `AlgebraicGeometry.SmallEtale.module_finite_sections_affineChartModule_of_isFiniteTypeOnSite`: the
  sections over an affine object form a finite module.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04HR](https://stacks.math.columbia.edu/tag/04HR)
* [Stacks Project, Tag 08HD](https://stacks.math.columbia.edu/tag/08HD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w m u' v'

namespace DCAG.SheafOfModules

/-- Let `F : C ⥤ D` be a continuous and cocontinuous functor of sites and `M` a sheaf of modules
on `D`. Sections of `M` over `F U` that generate `M` generate the restriction of `M` along `F`. -/
theorem generates_pushforward {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D)
    [F.IsContinuous J K] [F.IsCocontinuous J K]
    {R : Sheaf K RingCat.{w}} (M : SheafOfModules.{m} R) {U : C} {n : ℕ}
    (s : Fin n → M.val.obj (op (F.obj U)))
    (hs : PresheafOfModules.Generates K M.val s) :
    PresheafOfModules.Generates J
      ((_root_.SheafOfModules.pushforward.{m} (F := F) (J := J) (K := K)
        (S := (F.sheafPushforwardContinuous RingCat.{w} J K).obj R) (𝟙 _)).obj M).val s := by
  intro V f t
  obtain ⟨T, hT, hc⟩ := hs (F.obj V) (F.map f) t
  refine ⟨Sieve.functorPullback F T, Functor.IsCocontinuous.cover_lift (G := F) hT, ?_⟩
  intro W g hg
  obtain ⟨a, ha⟩ := hc (F.obj W) (F.map g) hg
  refine ⟨fun i ↦ a i, ?_⟩
  change ∑ i, a i • (M.val.restrictₛₗ (F.map (g ≫ f)).op) (s i) =
    (M.val.restrictₛₗ (F.map g).op) t
  rw [F.map_comp]
  exact ha

end DCAG.SheafOfModules

namespace AlgebraicGeometry.SmallEtale

open DCAG.PresheafOfModules

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sections of a quasi-coherent sheaf of modules of finite type over an affine object of the
small étale site of `S` form a finite module over the ring of global functions of that object. -/
theorem module_finite_sections_affineChartModule_of_isFiniteTypeOnSite
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite)
    (hft : _root_.SheafOfModules.IsFiniteTypeOnSite G) (W : SmallAffineEtale B S hS) :
    Module.Finite ((affineChartRings B S hS).obj (op W))
      ((affineChartPresheaf B S hS G).obj (op W)) := by
  classical
  obtain ⟨I, V, f, hcov, hgg⟩ :=
    hft.locally_finitelyGenerated ((SmallAffineEtale.inclusion B S hS).obj W)
  set T : Sieve W :=
    Sieve.functorPullback (SmallAffineEtale.inclusion B S hS) (Sieve.ofArrows V f) with hTdef
  have hTmem : T ∈ SmallAffineEtale.topology B S hS W :=
    Functor.IsCocontinuous.cover_lift (G := SmallAffineEtale.inclusion B S hS) hcov
  refine module_finite_sections_affineChart_of_locally_generates.{u, u} B S hS
    (affineChartPresheaf B S hS G)
    (fun a ↦ bijective_restrictionBaseChange_affineChartModule B S hS G hG a)
    (I := Σ X : SmallAffineEtale B S hS, {g : X ⟶ W // T.arrows g})
    (V := fun x ↦ x.1) (f := fun x ↦ x.2.1) ?_ ?_
  · refine (SmallAffineEtale.topology B S hS).superset_covering ?_ hTmem
    intro Z g hg
    exact Sieve.ofArrows_mk _ _ (⟨Z, g, hg⟩ :
      Σ X : SmallAffineEtale B S hS, {g : X ⟶ W // T.arrows g})
  · rintro ⟨Z, g, hg⟩
    obtain ⟨j, b, hb⟩ := (Sieve.mem_ofArrows_iff V f _).1 hg
    obtain ⟨k, σ, hσ⟩ :=
      DCAG.SheafOfModules.exists_generates_of_hasFiniteGlobalGenerators_over G (V j) (hgg j)
    refine ⟨k, fun l ↦ G.val.restrictₛₗ b.op (σ l), ?_⟩
    exact DCAG.SheafOfModules.generates_pushforward
      (SmallAffineEtale.inclusion B S hS) G _
      (DCAG.SheafOfModules.Sectionwise.generates_restrict b σ hσ)

end AlgebraicGeometry.SmallEtale

end
