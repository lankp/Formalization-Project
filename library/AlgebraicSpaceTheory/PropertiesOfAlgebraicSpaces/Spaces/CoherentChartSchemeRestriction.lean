/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentChartSchemeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStructureSheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic

/-!
# Coherence of the chart restriction of a coherent module on an algebraic space

Let `X` be an algebraic space over a scheme `S` in a big fppf site `B`, and let `M` be a
quasi-coherent `𝒪_X`-module. On an étale scheme chart `V` of `X`, `M` restricts to a
quasi-coherent `AlgebraicGeometry.Scheme.Modules` on the chart's scheme,
`AlgebraicGeometry.Space.chartSchemeModule`. Over a Noetherian affine chart this restriction is
coherent if `M` is; this reduces Stacks 07UM on a Noetherian algebraic space to the scheme-level
Stacks 01YB on an affine étale chart.

## Main definitions

* `AlgebraicGeometry.Space.chartFppfObject` is the object of the big fppf site over `S`
  underlying an étale chart of `X`.
* `AlgebraicGeometry.Space.openChartOfComparison` is the étale chart of `X` which a Zariski open
  of the chart's scheme becomes under the two comparison equivalences.

## Main results

* `AlgebraicGeometry.Space.openChartOfComparisonTopIso`: at `W = ⊤` that chart is the given one.
* `DCAG.Module.finite_of_surjective_of_smul_eq`: finiteness of a module descends along a
  surjective ring map.
* `DCAG.SheafOfModules.moduleFinite_sections_pushforward`: finiteness of sections passes to a
  pushforward of sheaves of modules along a continuous functor.
* `DCAG.SheafOfModules.moduleFinite_sections_of_iso`: finiteness of sections is invariant under
  isomorphism of sheaves of modules.
* `DCAG.SheafOfModules.bijective_reindexBackSharp_app` and
  `AlgebraicGeometry.SmallEtale.bijective_structureMap_hom_app`: the two comparison maps of
  structure sheaves are bijective.

## Implementation notes

`AlgebraicGeometry.Space.chartSchemeModule` is a chosen preimage under the inverse of
`AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'` (Descent, Proposition 03DX (2) at
`τ = étale`), so it agrees with `AlgebraicGeometry.SmallEtale.restrictModule` only up to the
isomorphism `AlgebraicGeometry.Space.chartSchemeModuleIsoRestrictModule`, and its sections are
not computed by `rfl`. Finiteness of sections is transported instead along a chain of four
pushforwards by `DCAG.SheafOfModules.moduleFinite_sections_pushforward`, which needs only
surjectivity of the ring maps involved.

The chart attached to `⊤` is isomorphic to the given chart but not definitionally equal to it;
`AlgebraicGeometry.Space.openChartOfComparisonTopIso` is built from terminality of `⊤` in the
small étale site of the chart's scheme and of the identity in the slice at the chart.

## References

* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

universe u v

namespace DCAG.Module

/-- **Finiteness descends along a surjective ring map.** If the action of `R` on `N` is the
action of `R'` read through a surjective ring map `f : R →+* R'`, then `N` is a finite
`R`-module as soon as it is a finite `R'`-module. -/
theorem finite_of_surjective_of_smul_eq {R R' : Type*} [Ring R] [Ring R'] {N : Type*}
    [AddCommGroup N] [Module R N] [Module R' N] (f : R →+* R')
    (hf : Function.Surjective f) (hsmul : ∀ (r : R) (n : N), r • n = f r • n)
    (hfin : Module.Finite R' N) : Module.Finite R N := by
  obtain ⟨s, hs⟩ := Module.finite_def.1 hfin
  have key : ∀ n : N, n ∈ Submodule.span R' (s : Set N) → n ∈ Submodule.span R (s : Set N) := by
    intro n hn
    induction hn using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r' x _ hx =>
        obtain ⟨r, rfl⟩ := hf r'
        exact (hsmul r x) ▸ Submodule.smul_mem _ r hx
  exact Module.finite_def.2 ⟨s, eq_top_iff.2 fun n _ => key n (hs ▸ Submodule.mem_top)⟩

end DCAG.Module

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-- The object of the big fppf site over `S` underlying an étale chart of `X`. -/
noncomputable abbrev chartFppfObject (V : SmallEtale B S hS X.1) : BigFppfOver B S hS :=
  (SmallEtale.toOver B S hS X.1).obj V

/-- The étale chart of `X` which a Zariski open `W` of the chart's scheme becomes under the
comparison equivalences of Stacks 04M0 and of the representable case of Stacks 03ED. -/
noncomputable abbrev openChartOfComparison (V : SmallEtale B S hS X.1)
    (W : (chartScheme V).Opens) : SmallEtale B S hS X.1 :=
  ((SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor.obj
    ((representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X V)).inverse.obj
      (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme V) (chartFppfObject B S hS X V).left.property W))).left

/-- **At the whole chart, the comparison equivalences give back the chart.**  The étale chart of
`X` attached by `AlgebraicGeometry.Space.openChartOfComparison` to the open `⊤` of the chart's
scheme is isomorphic to the chart itself. -/
noncomputable def openChartOfComparisonTopIso (V : SmallEtale B S hS X.1) :
    openChartOfComparison B S hS X V ⊤ ≅ V :=
  (Over.forget V).mapIso
    ((((_root_.AlgebraicGeometry.SmallEtale.isTerminalOpensObjTop (associatedBigEtaleSite B)
        (chartScheme V) (chartFppfObject B S hS X V).left.property).isTerminalObj
          (representedSmallEtaleEquivalence B S hS
            (chartFppfObject B S hS X V)).inverse _).isTerminalObj
          (SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor _).uniqueUpToIso
      Over.mkIdTerminal)

end AlgebraicGeometry.Space

namespace DCAG.SheafOfModules

universe w m v₁ v₂ u₁ u₂

open CategoryTheory

/-- **Finiteness of sections passes to a pushforward of sheaves of modules.** The sections over
`A` of the pushforward of `N` along a continuous functor `F` and a morphism of sheaves of rings
`φ` form a finite module as soon as the sections of `N` over `F.obj A` do and `φ` is surjective
at `A`. -/
theorem moduleFinite_sections_pushforward {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : CategoryTheory.Sheaf J RingCat.{w}} {R : CategoryTheory.Sheaf K RingCat.{w}}
    [F.IsContinuous J K] (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
    (N : _root_.SheafOfModules.{m} R) (A : C)
    (hφ : Function.Surjective (φ.hom.app (Opposite.op A)).hom)
    (h : Module.Finite (R.obj.obj (Opposite.op (F.obj A)))
      (N.val.obj (Opposite.op (F.obj A)))) :
    Module.Finite (S.obj.obj (Opposite.op A))
      (((_root_.SheafOfModules.pushforward.{m} φ).obj N).val.obj (Opposite.op A)) :=
  @DCAG.Module.finite_of_surjective_of_smul_eq _ _ _ _ _ _
    (((_root_.SheafOfModules.pushforward.{m} φ).obj N).val.obj (Opposite.op A)).isModule
    (N.val.obj (Opposite.op (F.obj A))).isModule (φ.hom.app (Opposite.op A)).hom hφ
    (fun _ _ => rfl) h

/-- **Finiteness of sections is invariant under isomorphism.** If `F ≅ G` and the sections of
`G` over `A` form a finite module, so do the sections of `F` over `A`. -/
theorem moduleFinite_sections_of_iso {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : CategoryTheory.Sheaf J RingCat.{w}}
    {F G : _root_.SheafOfModules.{m} R} (e : F ≅ G) (A : C)
    (h : Module.Finite (R.obj.obj (Opposite.op A)) (G.val.obj (Opposite.op A))) :
    Module.Finite (R.obj.obj (Opposite.op A)) (F.val.obj (Opposite.op A)) :=
  have e' : F.val.obj (Opposite.op A) ≅ G.val.obj (Opposite.op A) :=
    { hom := e.hom.val.app (Opposite.op A)
      inv := e.inv.val.app (Opposite.op A)
      hom_inv_id := congrArg (fun k : F ⟶ F => k.val.app (Opposite.op A)) e.hom_inv_id
      inv_hom_id := congrArg (fun k : G ⟶ G => k.val.app (Opposite.op A)) e.inv_hom_id }
  have := h
  Module.Finite.equiv e'.toLinearEquiv.symm

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

/-- The structure map of the inverse of an equivalence of ringed sites is bijective at every
object. -/
theorem bijective_reindexBackSharp_app (e : C' ≌ C)
    [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (R : CategoryTheory.Sheaf J RingCat.{w}) (A : C) :
    Function.Bijective ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A)).hom := by
  have : IsIso ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A)) := by
    change IsIso (R.obj.map (e.counit.app A).op)
    infer_instance
  exact ConcreteCategory.bijective_of_isIso
    ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A))

/-- The structure map of the inverse of an equivalence of ringed sites is surjective at every
object. -/
theorem surjective_reindexBackSharp_app (e : C' ≌ C)
    [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
    (R : CategoryTheory.Sheaf J RingCat.{w}) (A : C) :
    Function.Surjective ((reindexBackSharp (J' := J') e R).hom.app (Opposite.op A)).hom :=
  (bijective_reindexBackSharp_app e R A).2

end DCAG.SheafOfModules

namespace AlgebraicGeometry.SmallEtale

/-- The comparison of structure sheaves is bijective over every open `U` of `S`. -/
theorem bijective_structureMap_hom_app (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : S.Opens) :
    Function.Bijective ((structureMap B S hS).hom.app (Opposite.op U)).hom := by
  have : IsIso ((structureMap B S hS).hom.app (Opposite.op U)) := by
    rw [structureMap_hom_app]
    exact Iso.isIso_hom ((CategoryTheory.forget₂ CommRingCat RingCat.{u}).mapIso
      (Scheme.Opens.topIso U).symm)
  exact ConcreteCategory.bijective_of_isIso ((structureMap B S hS).hom.app (Opposite.op U))

/-- The comparison of structure sheaves is surjective over every open `U` of `S`. -/
theorem surjective_structureMap_hom_app (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : S.Opens) :
    Function.Surjective ((structureMap B S hS).hom.app (Opposite.op U)).hom :=
  (bijective_structureMap_hom_app B S hS U).2

end AlgebraicGeometry.SmallEtale

end
