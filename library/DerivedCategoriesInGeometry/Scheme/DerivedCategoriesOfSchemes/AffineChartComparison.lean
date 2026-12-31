/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence

/-!
# Tor independence on affine opens

Let `X' = X ×_S S'` with `X` and `S'` Tor independent over `S`.  For affine opens `U ⊆ X` and `V' ⊆
S'` over an affine open `V ⊆ S`, the rings `Γ(X, U)` and `Γ(S', V')` are Tor independent over `Γ(S,
V)`.

## Main results

* `AlgebraicGeometry.BaseChangeChart.torIndependent`: this statement.
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingTheory.TorIndependence

noncomputable section

universe u

namespace AlgebraicGeometry

/-- If `f : X ⟶ S` and `g : Y ⟶ S` are Tor independent, then so are the rings of sections over
affine opens `U ⊆ X` and `V ⊆ Y` that lie over an affine open `W ⊆ S`. -/
private theorem affineOpen_ringTorIndependent {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (hTor : TorIndependent f g) (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) (W : S.Opens) (hW : IsAffineOpen W)
    (hUW : U ≤ f ⁻¹ᵁ W) (hVW : V ≤ g ⁻¹ᵁ W) :
    letI : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
    RingTheory.TorIndependence.TorIndependent Γ(S, W) Γ(X, U) Γ(Y, V) := by
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let _ : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  have hCrit : ∀ (U₀ : X.Opens) (_ : IsAffineOpen U₀) (V₀ : Y.Opens) (_ : IsAffineOpen V₀)
      (W₀ : S.Opens) (_ : IsAffineOpen W₀) (h₁ : U₀ ≤ f ⁻¹ᵁ W₀) (h₂ : V₀ ≤ g ⁻¹ᵁ W₀),
      let : Algebra Γ(S, W₀) Γ(X, U₀) := (f.appLE W₀ U₀ h₁).hom.toAlgebra
      let : Algebra Γ(S, W₀) Γ(Y, V₀) := (g.appLE W₀ V₀ h₂).hom.toAlgebra
      Algebra.TorIndependent Γ(S, W₀) Γ(X, U₀) Γ(Y, V₀) :=
    ((torIndependent_tfae f g).out 1 2).mp hTor
  exact (RingTheory.TorIndependence.torIndependent_iff_isZero_tor
    Γ(S, W) Γ(X, U) Γ(Y, V)).2 (hCrit U hU V hV W hW hUW hVW)

/-- Equal morphisms induce equal maps on sections. -/
private lemma appLE_congr_hom {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} (hf : f₁ = f₂)
    {U : S.Opens} {V : X.Opens} (h₁ : V ≤ f₁ ⁻¹ᵁ U) (h₂ : V ≤ f₂ ⁻¹ᵁ U) :
    f₁.appLE U V h₁ = f₂.appLE U V h₂ := by
  subst hf
  rfl

/-- The map on sections over `W` induced by `k ≫ j` is that induced by `j` followed by that induced
by `k`. -/
private lemma appLE_top_comp_appTop {Z Y S : Scheme.{u}} (k : Z ⟶ Y) (j : Y ⟶ S)
    (W : S.Opens) (h : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ W) (h' : (⊤ : Z.Opens) ≤ (k ≫ j) ⁻¹ᵁ W) :
    j.appLE W ⊤ h ≫ k.appTop = (k ≫ j).appLE W ⊤ h' := by
  have hc := Scheme.Hom.appLE_comp_appLE k j W ⊤ (k ⁻¹ᵁ ⊤) h le_rfl
  rwa [Scheme.Hom.appLE_eq_app] at hc

/-- If `i ≫ f = Spec a ≫ j` for open immersions `i` and `j`, then `f` maps the image of `i` into
that of `j`. -/
private lemma chart_image_le {X S : Scheme.{u}} {A R : CommRingCat.{u}}
    (f : X ⟶ S) (i : Spec A ⟶ X) (j : Spec R ⟶ S)
    [IsOpenImmersion i] [IsOpenImmersion j] (a : R ⟶ A)
    (w : i ≫ f = Spec.map a ≫ j) : i ''ᵁ ⊤ ≤ f ⁻¹ᵁ (j ''ᵁ ⊤) := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨(Spec.map a).base x, trivial, congrArg (fun k : Spec A ⟶ S ↦ k.base x) w.symm⟩

/-- If `i ≫ f = Spec a ≫ j` for open immersions `i : Spec A ⟶ X` and `j : Spec R ⟶ S`, then the map
on sections over the images induced by `f` is `a : R ⟶ A`. -/
private lemma chart_sections_square {X S : Scheme.{u}} {A R : CommRingCat.{u}}
    (f : X ⟶ S) (i : Spec A ⟶ X) (j : Spec R ⟶ S)
    [IsOpenImmersion i] [IsOpenImmersion j] (a : R ⟶ A)
    (w : i ≫ f = Spec.map a ≫ j) :
    f.appLE (j ''ᵁ ⊤) (i ''ᵁ ⊤) (chart_image_le f i j a w) ≫
      (i.appIso ⊤).hom ≫ (Scheme.ΓSpecIso A).hom =
    (j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso R).hom ≫ a := by
  rw [← Scheme.ΓSpecIso_naturality a, ← Category.assoc,
    Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom',
    Scheme.Hom.appLE_comp_appLE, ← Category.assoc,
    appLE_top_comp_appTop, appLE_congr_hom w]
  all_goals simp

namespace BaseChangeChart

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- Let `f : X ⟶ S` and `g : S' ⟶ S` be Tor independent.  The coordinate rings of affine opens of
`X` and `S'` over an affine open of `S` are Tor independent over its coordinate ring. -/
public theorem torIndependent (hTor : TorIndependent f g)
    (ch : BaseChangeChart f g f' g') :
    letI := ch.a.hom.toAlgebra
    letI := ch.b.hom.toAlgebra
    RingTheory.TorIndependence.TorIndependent ch.R ch.A ch.R' := by
  let _ := ch.isOpenImmersion_incU
  let _ := ch.isOpenImmersion_incV
  let _ := ch.isOpenImmersion_incV'
  let U := ch.incU ''ᵁ ⊤
  let V := ch.incV' ''ᵁ ⊤
  let W := ch.incV ''ᵁ ⊤
  let hu := chart_image_le f ch.incU ch.incV ch.a ch.wU
  let hv := chart_image_le g ch.incV' ch.incV ch.b ch.wV'
  let _ := (f.appLE W U hu).hom.toAlgebra
  let _ := (g.appLE W V hv).hom.toAlgebra
  let _ := ch.a.hom.toAlgebra
  let _ := ch.b.hom.toAlgebra
  exact (torIndependent_congr Γ(S, W) Γ(X, U) Γ(S', V) ch.R ch.A ch.R'
    ((ch.incV.appIso ⊤) ≪≫ Scheme.ΓSpecIso ch.R).commRingCatIsoToRingEquiv
    ((ch.incU.appIso ⊤) ≪≫ Scheme.ΓSpecIso ch.A).commRingCatIsoToRingEquiv
    ((ch.incV'.appIso ⊤) ≪≫ Scheme.ΓSpecIso ch.R').commRingCatIsoToRingEquiv
    (fun r ↦ DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (chart_sections_square f ch.incU ch.incV ch.a ch.wU)) r)
    (fun r ↦ DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (chart_sections_square g ch.incV' ch.incV ch.b ch.wV')) r)).mp
    (affineOpen_ringTorIndependent f g hTor U
      ((isAffineOpen_top _).image_of_isOpenImmersion ch.incU) V
      ((isAffineOpen_top _).image_of_isOpenImmersion ch.incV') W
      ((isAffineOpen_top _).image_of_isOpenImmersion ch.incV) hu hv)

end BaseChangeChart

end AlgebraicGeometry

end

end
