/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekChartModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive

/-!
# Upper shriek of a dualizing complex on affine opens

Let `f : X ⟶ Y` be a morphism of locally Noetherian schemes and `K` a dualizing complex on `Y`.
Let `L` be a complex on `X` that is, on affine opens `U ⊆ f⁻¹(V)`, given by the upper shriek along
`Γ(Y, V) → Γ(X, U)` of the complex that gives `K` on `V`; by [Stacks, Tag 0BV2] this holds for `f^!
K`.  Then `L` is a dualizing complex.  This is a step of the proof of [Stacks, Tag 0AA3].

## Main definitions

* `DCAG.Duality.IsTildeModelOnAnyModel`: a complex over `Γ(X, U)` gives `K` on `U`.
* `DCAG.Duality.HasUpperShriekCharts`: the condition on `L`.

## Main results

* `DCAG.Duality.isTildeModelOnAnyModel_unit`: the ring `Γ(X, U)` gives the structure sheaf.
* `DCAG.Duality.isDualizingComplex_of_isTildeModelOn_upperShriekFunctor`: `L` is a dualizing
  complex.

## References

* [Stacks Project, Tag 0AA3](https://stacks.math.columbia.edu/tag/0AA3)
* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
* [Stacks Project, Tag 0BZL](https://stacks.math.columbia.edu/tag/0BZL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance 10000] HasDerivedCategory.standard

universe w w' u

namespace DCAG.Duality

section TildeModel

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

omit [HasDerivedCategory.{w} X.Modules] in
/-- The complex of sheaves of `ω` on the affine open `U ≅ Spec Γ(X, U)` is `K|_U`. -/
def IsTildeModelOnAnyModel [HasDerivedCategory.{w} X.Modules] (K : DerivedCategory X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U)
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, U))) : Prop :=
  Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
    (tilde.functor Γ(X, U) ⋙
      Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)

/-- If a dualizing complex over `Γ(X, U)` gives `K` on `U`, the condition `HasDualizingModelOn`
holds. -/
theorem hasDualizingModelOn_of_isTildeModelOnAnyModel {K : DerivedCategory X.Modules} {U : X.Opens}
    {hU : IsAffineOpen U} [IsNoetherianRing Γ(X, U)]
    {ω : DerivedCategory (ModuleCat.{u} Γ(X, U))}
    (hω : Dualizing.IsDualizingComplex ω) (h : IsTildeModelOnAnyModel K U hU ω) :
    HasDualizingModelOn K U hU :=
  ⟨ω, hω, h⟩

/-- If the condition `HasDualizingModelOn` holds, a dualizing complex over `Γ(X, U)` gives `K` on
`U`. -/
theorem exists_isTildeModelOnAnyModel_of_hasDualizingModelOn {K : DerivedCategory X.Modules}
    {U : X.Opens} {hU : IsAffineOpen U} [IsNoetherianRing Γ(X, U)]
    (h : HasDualizingModelOn K U hU) :
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)),
      Dualizing.IsDualizingComplex ω ∧ IsTildeModelOnAnyModel K U hU ω :=
  h

omit [IsLocallyNoetherian X] in
/-- The condition `IsTildeModelOnAnyModel` is invariant under isomorphisms of `K`. -/
theorem isTildeModelOnAnyModel_of_iso {K K' : DerivedCategory X.Modules} (e : K ≅ K') {U : X.Opens}
    {hU : IsAffineOpen U} {ω : DerivedCategory (ModuleCat.{u} Γ(X, U))}
    (h : IsTildeModelOnAnyModel K U hU ω) : IsTildeModelOnAnyModel K' U hU ω :=
  let ⟨i⟩ := h
  ⟨(Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.mapIso e.symm ≪≫ i⟩

omit [IsLocallyNoetherian X] in
/-- On an affine open `U`, the ring `Γ(X, U)` in degree zero gives the structure sheaf. -/
theorem isTildeModelOnAnyModel_unit (U : X.Opens) (hU : IsAffineOpen U) :
    IsTildeModelOnAnyModel ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf)) U hU
      ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(X, U)) 0).obj
        (ModuleCat.of Γ(X, U) Γ(X, U))) :=
  ⟨((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor U.toScheme.Modules 0).mapIso
      (Scheme.Modules.restrictUnitIso U.ι ≪≫
        (Scheme.Modules.restrictUnitIso hU.isoSpec.hom).symm ≪≫
        (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso
          (tildeSelf (R := Γ(X, U))).symm) ≪≫
    (((tilde.functor Γ(X, U) ⋙
      Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategorySingleFunctor 0).app
        _).symm⟩

end TildeModel

/-- For affine opens `V` of `Y` and `U ⊆ f⁻¹(V)` of `X`, and every complex `ω` that gives `K` on
`V`, the upper shriek of `ω` along `Γ(Y, V) → Γ(X, U)`, computed with some polynomial presentation,
gives `L` on `U`. -/
def HasUpperShriekCharts {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (K : DerivedCategory Y.Modules) (L : DerivedCategory X.Modules) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) (ω : DerivedCategory (ModuleCat.{u} Γ(Y, V))),
    IsTildeModelOnAnyModel K V hV ω →
    ∃ p : Dualizing.PolynomialPresentation (f.appLE V U hUV).hom,
      IsTildeModelOnAnyModel L U hU (p.upperShriekFunctor.{u, u}.obj ω)

/-- Let `K` be a dualizing complex on `Y` and let `L` be on affine opens the upper shriek of `K`
along `f : X ⟶ Y`.  Then `L` is a dualizing complex ([Stacks, Tags 0AA3, 0BZL]). -/
theorem isDualizingComplex_of_isTildeModelOn_upperShriekFunctor {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y)
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (K : DerivedCategory Y.Modules) (L : DerivedCategory X.Modules)
    (hchart : HasUpperShriekCharts f K L)
    (hK : IsDualizingComplex K) :
    IsDualizingComplex L := by
  have hpt : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U),
      x ∈ U ∧ HasDualizingModelOn L U hU := fun x ↦ by
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := Y) (x := f.base x) (U := ⊤) (by simp)
    obtain ⟨U, hU, hxU, hUV⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := f ⁻¹ᵁ V) hxV
    have hVnoeth : IsNoetherianRing Γ(Y, V) :=
      IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
    have hUnoeth : IsNoetherianRing Γ(X, U) :=
      IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    obtain ⟨ω, hω, hmodel⟩ := exists_isTildeModelOnAnyModel_of_hasDualizingModelOn (hK V hV)
    obtain ⟨p, hp⟩ := hchart U hU V hV hUV ω hmodel
    exact ⟨U, hU, hxU, hasDualizingModelOn_of_isTildeModelOnAnyModel
      (Dualizing.PolynomialPresentation.upperShriekFunctor_isDualizingComplex p ω hω) hp⟩
  choose U hU hxU hmod using hpt
  refine isDualizingComplex_iff_exists_affineOpenCover.mpr
    ⟨X, U, hU, ?_, hmod⟩
  exact top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩

end DCAG.Duality
