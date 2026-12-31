/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionReadingsIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent

/-!
# The restriction of a module to an étale chart as a direct image

Let $U$ be an étale chart of an algebraic space $X$. The restriction of modules from the small étale
site of $X$ to the Zariski site of $U$ is defined twice, along two functors from the opens of $U$ to
the étale charts of $X$. The two functors are equal, and so are the two restrictions. Each is a
direct image along a continuous functor.

## Main definitions

* `AlgebraicGeometry.Space.chartRestrictionSheafHom`: the morphism of sheaves of rings along which a
  module is restricted.
* `AlgebraicGeometry.Space.restrictToChartIsoPushforward`: the restriction as a direct image.

## Main results

* `AlgebraicGeometry.Space.isContinuous_chartOpens`: the functor from the opens of $U$ to the étale
  charts of $X$ is continuous.
* `AlgebraicGeometry.Space.restrictToChart_eq_restrictToChartScheme`: the two restrictions are
  equal.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u m

namespace AlgebraicGeometry.Space

section IndexFunctorIso

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The functor from the opens of an étale chart $U$ to the étale charts of $X$ is continuous. -/
theorem isContinuous_chartOpens (hX : IsAlgebraicSpace B S hS X)
    (U : SmallEtale B S hS X) :
    (chartOpens B S hS U).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme U))
      (SmallEtale.topology B S hS X) :=
  let : (openChartFunctor B S hS X U).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme U)) (SmallEtale.topology B S hS X) :=
    isContinuous_openChartFunctor B S hS ⟨X, hX⟩ U
  Functor.isContinuous_of_iso (eqToIso (chartOpens_eq_openChartFunctor B S hS U)).symm _ _

/-! ### The chart restriction as a direct image -/

section Pushforward

variable {X} (hX : IsAlgebraicSpace B S hS X) (U : SmallEtale B S hS X)

section Continuous

variable [(chartOpens B S hS U).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme U)) (SmallEtale.topology B S hS X)]

/-- The morphism from the structure sheaf of an étale chart $U$ to the restriction of the structure
sheaf of $X$. -/
noncomputable def chartRestrictionSheafHom :
    (chartScheme U).ringCatSheaf ⟶
      ((chartOpens B S hS U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥(chartScheme U))
        (SmallEtale.topology B S hS X)).obj (smallEtaleRingSheaf B S hS X hX) :=
  ⟨chartRestrictionRingHom B S hS hX U⟩

/-- The restriction of a module to an étale chart $U$ is its direct image along the functor from the
opens of $U$ to the étale charts of $X$. -/
noncomputable def restrictToChartIsoPushforward (G : Modules.{u, u} B S hS X hX) :
    restrictToChart B S hS hX G U ≅
      (SheafOfModules.pushforward.{u} (chartRestrictionSheafHom B S hS hX U)).obj G :=
  (PresheafOfModules.sheafification (𝟙 (chartScheme U).ringCatSheaf.obj)).mapIso
      ((PresheafOfModules.pushforward (chartRestrictionSheafHom B S hS hX U).hom).mapIso
        ((SheafOfModules.forget _).mapIso
          (SheafOfModules.uliftForPresentationSelfIso.{u + 1, u, u, u, u} G))) ≪≫
    SheafOfModules.sheafifyCounitIso _
      ((SheafOfModules.pushforward.{u} (chartRestrictionSheafHom B S hS hX U)).obj G)

end Continuous

end Pushforward

end IndexFunctorIso

section RestrictionEquality

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-! ### The two restrictions -/

/-- Natural transformations to equal functors are equal if their components are. -/
private theorem heq_of_forall_heq_app {C : Type*} [Category* C] {D : Type*} [Category* D]
    {A F F' : C ⥤ D} (h : F = F')
    (η : A ⟶ F) (η' : A ⟶ F') (H : ∀ X, HEq (η.app X) (η'.app X)) : HEq η η' := by
  subst h
  exact heq_of_eq (NatTrans.ext (funext fun X ↦ eq_of_heq (H X)))

/-- The morphisms of structure presheaves along the two functors from the opens of $U$ to the étale
charts of $X$ are equal. -/
private theorem heq_chartRestrictionRingHom (U : SmallEtale B S hS X) :
    HEq (chartRestrictionRingHom B S hS hX U) (chartSchemeRestrictionRingHom B S hS X U) :=
  heq_of_forall_heq_app (congrArg (fun Φ : (chartScheme U).Opens ⥤ SmallEtale B S hS X ↦
      Φ.op ⋙ structurePresheaf B S hS X ⋙ forget₂ CommRingCat RingCat)
    (chartOpens_eq_openChartFunctor B S hS U)) _ _ fun _ ↦ HEq.rfl

/-- The restrictions of a presheaf of modules along equal functors and equal morphisms of structure
presheaves are equal. -/
private theorem pushforward_obj_eq_of_heq {U : SmallEtale B S hS X}
    {Φ Φ' : (chartScheme U).Opens ⥤ SmallEtale B S hS X}
    (h : Φ = Φ')
    {φ : (chartScheme U).ringCatSheaf.obj ⟶
      Φ.op ⋙ (structurePresheaf B S hS X ⋙ forget₂ CommRingCat RingCat)}
    {φ' : (chartScheme U).ringCatSheaf.obj ⟶
      Φ'.op ⋙ (structurePresheaf B S hS X ⋙ forget₂ CommRingCat RingCat)}
    (hφ : HEq φ φ') (M : PresheafOfModules.{max u m}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O).obj) :
    (PresheafOfModules.pushforward φ).obj M = (PresheafOfModules.pushforward φ').obj M := by
  subst h
  obtain rfl := eq_of_heq hφ
  rfl

/-- The two restrictions of a module to an étale chart are equal. -/
theorem restrictToChart_eq_restrictToChartScheme (G : Modules.{u, m} B S hS X hX)
    (U : SmallEtale B S hS X) :
    restrictToChart B S hS hX G U = restrictToChartScheme B S hS X hX G U := by
  rw [restrictToChart, restrictToChartScheme]
  exact congrArg _ (pushforward_obj_eq_of_heq B S hS hX (chartOpens_eq_openChartFunctor B S hS U)
    (heq_chartRestrictionRingHom B S hS hX U) _)

end RestrictionEquality

end AlgebraicGeometry.Space
