/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
import SchemeTheory.MoreOnFlatness.Topologies.WeakNormalization.TwoGeneratorCohomology

/-!
# The cohomology of the structure sheaf of a scheme with two affine charts

Let $W$ be a scheme covered by two open subschemes $\operatorname{Spec}(C_1)$ and
$\operatorname{Spec}(C_2)$ whose intersection is $\operatorname{Spec}(C_0)$.  The Čech complex
$C_1\times C_2\to C_0$ of this covering computes the cohomology of $\mathcal O_W$.  This file has
the two statements that decide when the structure sheaf of $W$ has the cohomology of a ring $D$.

## Main results

* `DCAG.Cohomology.isIso_appTop_of_affine_charts`: a morphism $W\to\operatorname{Spec}(D)$ gives
  an isomorphism on global functions if $D$ is the kernel of the Čech complex.
* `DCAG.Cohomology.isZero_rightDerived_sections_unit_of_affine_charts`: the higher cohomology of
  $\mathcal O_W$ vanishes if every element of $C_0$ is a difference of elements of $C_1$ and $C_2$.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01EB and 01XB.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.Cohomology

variable {W : Scheme.{u}}

section Value

variable {C C' : Type u} [CommRing C] [CommRing C']

/-- The function on `Spec C` given by a function on an open subset of `W` containing the image of
`j : Spec C ⟶ W`. -/
private noncomputable def value (j : Spec (.of C) ⟶ W) (U : W.Opens) (h : ⊤ ≤ j ⁻¹ᵁ U) :
    Γ(W, U) ⟶ .of C :=
  j.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of C)).hom

/-- The value does not change when the function is restricted. -/
private theorem value_map (j : Spec (.of C) ⟶ W) {U V : W.Opens} (h : ⊤ ≤ j ⁻¹ᵁ U) (i : U ≤ V)
    (s : Γ(W, V)) :
    value j U h (W.presheaf.map (homOfLE i).op s) =
      value j V (h.trans fun _ hx ↦ i hx) s := by
  have e : W.presheaf.map (homOfLE i).op ≫ value j U h =
      value j V (h.trans fun _ hx ↦ i hx) :=
    Scheme.Hom.map_appLE_assoc _ _ _ _
  exact ConcreteCategory.congr_hom e s

/-- The value depends only on the morphism. -/
private theorem value_congr {j j' : Spec (.of C) ⟶ W} (e : j = j') {U : W.Opens}
    (h : ⊤ ≤ j ⁻¹ᵁ U) (h' : ⊤ ≤ j' ⁻¹ᵁ U) (s : Γ(W, U)) : value j U h s = value j' U h' s := by
  subst e
  rfl

/-- The value along a composite. -/
private theorem value_comp (i : C →+* C') (j : Spec (.of C) ⟶ W) {U : W.Opens}
    (h : ⊤ ≤ j ⁻¹ᵁ U) (s : Γ(W, U)) :
    value (Spec.map (CommRingCat.ofHom i) ≫ j) U (fun _ _ ↦ h trivial) s =
      i (value j U h s) := by
  have e : value (Spec.map (CommRingCat.ofHom i) ≫ j) U (fun _ _ ↦ h trivial) =
      value j U h ≫ CommRingCat.ofHom i := by
    unfold value
    rw [Category.assoc, ← Scheme.ΓSpecIso_naturality,
      ← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ h le_top, Category.assoc]
    rfl
  exact ConcreteCategory.congr_hom e s

/-- On the image of an open immersion the value determines the function, and is arbitrary. -/
private theorem bijective_value (j : Spec (.of C) ⟶ W) [IsOpenImmersion j] :
    Function.Bijective (value j j.opensRange fun x _ ↦ ⟨x, rfl⟩) := by
  have h : IsIso (j.appLE j.opensRange ⊤ fun x _ ↦ ⟨x, rfl⟩) := by
    have e := j.appIso_hom' ⊤
    have : IsIso (j.appLE (j ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq j ⊤).ge) :=
      e ▸ inferInstance
    exact (j.appLE_congr (P := fun f ↦ IsIso f) _ j.image_top_eq_opensRange rfl).1 this
  have : IsIso (value j j.opensRange fun x _ ↦ ⟨x, rfl⟩) := by
    unfold value
    infer_instance
  exact ConcreteCategory.bijective_of_isIso (value j j.opensRange fun x _ ↦ ⟨x, rfl⟩)

/-- The values of a function coming from an affine scheme. -/
private theorem value_appTop {j : Spec (.of C) ⟶ W} {p : W ⟶ Spec (.of C')} {d : C' →+* C}
    (h : j ≫ p = Spec.map (CommRingCat.ofHom d)) (c : C') :
    value j ⊤ (fun _ _ ↦ trivial) (p.appTop ((Scheme.ΓSpecIso (.of C')).inv c)) = d c := by
  have e : (Scheme.ΓSpecIso (.of C')).inv ≫ p.appTop ≫ value j ⊤ (fun _ _ ↦ trivial) =
      CommRingCat.ofHom d := by
    have e₁ : j.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = j.appTop := j.appLE_eq_app
    unfold value
    rw [e₁, ← Scheme.Hom.comp_appTop_assoc, h, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom e c

end Value

variable {C₁ C₂ C₀ D : Type u} [CommRing C₁] [CommRing C₂] [CommRing C₀] [CommRing D]
  {j₁ : Spec (.of C₁) ⟶ W} {j₂ : Spec (.of C₂) ⟶ W} [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  {i₁ : C₁ →+* C₀} {i₂ : C₂ →+* C₀}

/-- A function on `W` is determined by its values on the two charts. -/
private theorem eq_of_value_eq (hcov : j₁.opensRange ⊔ j₂.opensRange = ⊤) {s t : Γ(W, ⊤)}
    (h₁ : value j₁ ⊤ (fun _ _ ↦ trivial) s = value j₁ ⊤ (fun _ _ ↦ trivial) t)
    (h₂ : value j₂ ⊤ (fun _ _ ↦ trivial) s = value j₂ ⊤ (fun _ _ ↦ trivial) t) : s = t :=
  W.sheaf.eq_of_locally_eq₂ (homOfLE le_top) (homOfLE le_top) hcov.ge s t
    ((bijective_value j₁).1 (by
      exact (value_map j₁ _ _ s).trans (h₁.trans (value_map j₁ _ _ t).symm)))
    ((bijective_value j₂).1 (by
      exact (value_map j₂ _ _ s).trans (h₂.trans (value_map j₂ _ _ t).symm)))

/-- **The global functions of a scheme with two affine charts** [Stacks, Tag 01EB]: let
$W=\operatorname{Spec}(C_1)\cup\operatorname{Spec}(C_2)$ with intersection
$\operatorname{Spec}(C_0)$, and let $p\colon W\to\operatorname{Spec}(D)$ be given on the charts by
$d_1\colon D\to C_1$ and $d_2\colon D\to C_2$.  If every pair of elements of $C_1$ and $C_2$ with
the same image in $C_0$ comes from exactly one element of $D$, then
$\Gamma(\operatorname{Spec}(D),\mathcal O)\to\Gamma(W,\mathcal O_W)$ is an isomorphism. -/
theorem isIso_appTop_of_affine_charts (hcov : j₁.opensRange ⊔ j₂.opensRange = ⊤)
    (w : Spec.map (CommRingCat.ofHom i₁) ≫ j₁ = Spec.map (CommRingCat.ofHom i₂) ≫ j₂)
    {p : W ⟶ Spec (.of D)} {d₁ : D →+* C₁} {d₂ : D →+* C₂}
    (h₁ : j₁ ≫ p = Spec.map (CommRingCat.ofHom d₁))
    (h₂ : j₂ ≫ p = Spec.map (CommRingCat.ofHom d₂))
    (hD : ∀ c₁ c₂, i₁ c₁ = i₂ c₂ → ∃! d, d₁ d = c₁ ∧ d₂ d = c₂) :
    IsIso p.appTop := by
  let σ := Scheme.ΓSpecIso (.of D)
  have e₁ := value_appTop h₁
  have e₂ := value_appTop h₂
  have hw (s : Γ(W, ⊤)) : i₁ (value j₁ ⊤ (fun _ _ ↦ trivial) s) =
      i₂ (value j₂ ⊤ (fun _ _ ↦ trivial) s) :=
    (value_comp i₁ j₁ _ s).symm.trans ((value_congr w _ _ s).trans (value_comp i₂ j₂ _ s))
  suffices h : Function.Bijective (σ.inv ≫ p.appTop) by
    have := (ConcreteCategory.isIso_iff_bijective (σ.inv ≫ p.appTop)).2 h
    exact IsIso.of_isIso_comp_left σ.inv p.appTop
  refine ⟨fun d d' h ↦ ?_, fun s ↦ ?_⟩
  · have a₁ : d₁ d = d₁ d' := (e₁ d).symm.trans ((congrArg _ h).trans (e₁ d'))
    have a₂ : d₂ d = d₂ d' := (e₂ d).symm.trans ((congrArg _ h).trans (e₂ d'))
    exact (hD (d₁ d') (d₂ d') ((congrArg i₁ (e₁ d')).symm.trans
      ((hw _).trans (congrArg i₂ (e₂ d'))))).unique ⟨a₁, a₂⟩ ⟨rfl, rfl⟩
  · obtain ⟨d, ⟨a₁, a₂⟩, -⟩ := hD _ _ (hw s)
    exact ⟨d, eq_of_value_eq hcov ((e₁ d).trans a₁) ((e₂ d).trans a₂)⟩

/-- **The higher cohomology of a scheme with two affine charts** [Stacks, Tags 01EB and 01XB]: let
$W=\operatorname{Spec}(C_1)\cup\operatorname{Spec}(C_2)$ with intersection
$\operatorname{Spec}(C_0)$.  If every element of $C_0$ is a difference of an element of $C_1$ and
one of $C_2$, then $H^q(W,\mathcal O_W)=0$ for $q>0$. -/
theorem isZero_rightDerived_sections_unit_of_affine_charts
    (hcov : j₁.opensRange ⊔ j₂.opensRange = ⊤)
    (sq : IsPullback (Spec.map (CommRingCat.ofHom i₁)) (Spec.map (CommRingCat.ofHom i₂)) j₁ j₂)
    (hC : ∀ c, ∃ c₁ c₂, i₁ c₁ - i₂ c₂ = c) {q : ℕ} (hq : 0 < q) :
    IsZero (((sectionsFunctor W ⊤).rightDerived q).obj (SheafOfModules.unit W.ringCatSheaf)) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom i₁)) :=
    MorphismProperty.of_isPullback sq.flip ‹_›
  let j₀ := Spec.map (CommRingCat.ofHom i₁) ≫ j₁
  have hr : j₀.opensRange = j₁.opensRange ⊓ j₂.opensRange := by
    refine TopologicalSpace.Opens.ext ?_
    exact (range_eq_range_of_surjective j₀ (pullback.fst j₁ j₂ ≫ j₁)
      sq.isoPullback.hom (sq.isoPullback_hom_fst_assoc j₁)).trans
        (IsOpenImmersion.range_pullback_to_base_of_left j₁ j₂)
  refine (CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    W.ringCatSheaf ⊤ q _).2
    (DCAG.AlmostBlowUp.isZero_hgroup_unit_of_two_affine_cover W _ _ (isAffineOpen_opensRange j₁)
      (isAffineOpen_opensRange j₂) (hr ▸ isAffineOpen_opensRange j₀) hcov (fun s ↦ ?_) q hq)
  have hle : ⊤ ≤ j₀ ⁻¹ᵁ (j₁.opensRange ⊓ j₂.opensRange) := hr ▸ fun x _ ↦ ⟨x, rfl⟩
  have hinj : Function.Injective (value j₀ _ hle) := by
    have := (bijective_value j₀).1
    revert hle
    rw [← hr]
    exact fun _ ↦ this
  obtain ⟨c₁, c₂, hc⟩ := hC (value j₀ _ hle s)
  obtain ⟨s₁, rfl⟩ := (bijective_value j₁).2 c₁
  obtain ⟨s₂, rfl⟩ := (bijective_value j₂).2 c₂
  refine ⟨s₁, s₂, hinj ((map_sub _ _ _).trans (Eq.trans ?_ hc))⟩
  congr 1
  · exact (value_map j₀ hle _ s₁).trans (value_comp i₁ j₁ _ s₁)
  · exact (value_map j₀ hle _ s₂).trans ((value_congr sq.w _ _ s₂).trans (value_comp i₂ j₂ _ s₂))

end DCAG.Cohomology
