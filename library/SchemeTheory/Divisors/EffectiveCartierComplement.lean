/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.EffectiveCartier.Sum
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.DenseOpenImmersion

/-!
# The complement of an effective Cartier divisor is scheme-theoretically dense

Let `X` be a scheme and `D ⊂ X` an effective Cartier divisor, presented by its ideal-sheaf
data `I`.  Then `X ∖ D` is scheme-theoretically dense in `X`.  This is the density half of
[Stacks, Tag 07ZU](https://stacks.math.columbia.edu/tag/07ZU).

## Main results

* `DCAG.Divisors.exists_affineOpen_basicOpen_eq_inf_compl_support`
* `DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor`: the complement of
  an effective Cartier divisor is scheme-theoretically dense in the ambient scheme

## References

* [Stacks Project, Tag 07ZU](https://stacks.math.columbia.edu/tag/07ZU)
* [Stacks Project, Tag 01RE](https://stacks.math.columbia.edu/tag/01RE)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- An effective Cartier divisor is locally principal. -/
theorem isLocallyPrincipal_of_isEffectiveCartierDivisor
    (hI : IsEffectiveCartierDivisor I) : IsLocallyPrincipal I := fun x => by
  obtain ⟨U, hU, hxU, f, -, hgen⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hI x
  exact ⟨⟨U, hU⟩, hxU, ⟨f, hgen⟩⟩

/-- On an affine open where the ideal is principal, the complement of the subscheme is the basic
open of the generator. -/
theorem basicOpen_eq_inf_compl_support_of_ideal_eq_span (W : X.affineOpens) (f : Γ(X, W.1))
    (hgen : I.ideal W = Ideal.span {f}) :
    X.basicOpen f = W.1 ⊓ I.support.compl := by
  ext y
  change (y ∈ X.basicOpen f) ↔ (y ∈ W.1 ∧ y ∉ I.support)
  by_cases hy : y ∈ W.1
  · simp only [hy, true_and]
    rw [I.mem_support_iff_of_mem hy, hgen, Scheme.zeroLocus_span]
    simp [Scheme.mem_zeroLocus_iff]
  · simp [hy, show y ∉ X.basicOpen f from fun h => hy (X.basicOpen_le f h)]

/-- Around every point of every open of `X` there is an affine open `W` inside that open and a
nonzerodivisor `f ∈ Γ(X, W)` whose basic open is the part of the complement of the divisor lying in
`W`. -/
theorem exists_affineOpen_basicOpen_eq_inf_compl_support
    (hI : IsEffectiveCartierDivisor I) (V : X.Opens) (x : X) (hxV : x ∈ V) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ V ∧
      ∃ f : Γ(X, W.1), IsRegular f ∧ X.basicOpen f = W.1 ⊓ I.support.compl := by
  obtain ⟨-, ⟨V₀, hV₀, rfl⟩, hxV₀, hV₀V⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  obtain ⟨U, hU, hxU, f, hf, hgen⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hI x
  obtain ⟨g, g₀, hgg₀, hxW⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter hU hV₀ x ⟨hxU, hxV₀⟩
  let U' : X.affineOpens := ⟨U, hU⟩
  let V' : X.affineOpens := ⟨V₀, hV₀⟩
  let g' : Γ(X, U'.1) := g
  let g₀' : Γ(X, V'.1) := g₀
  let W : X.affineOpens := X.affineBasicOpen g'
  have hWU : W ≤ U' := X.affineBasicOpen_le g'
  have hWV' : W.1 ≤ V'.1 := hgg₀.trans_le (X.affineBasicOpen_le g₀')
  have hgenW : I.ideal W = Ideal.span {(X.presheaf.map (homOfLE hWU).op).hom f} := by
    have h1 : I.ideal W = Ideal.map (X.presheaf.map (homOfLE hWU).op).hom (I.ideal U') :=
      (I.map_ideal hWU).symm
    rw [h1, show I.ideal U' = Ideal.span {f} from hgen, Ideal.map_span,
      Set.image_singleton]
  exact ⟨W, hxW, hWV'.trans hV₀V, (X.presheaf.map (homOfLE hWU).op).hom f,
    isRegular_res_of_isAffineOpen hU hf hWU,
    basicOpen_eq_inf_compl_support_of_ideal_eq_span I W _ hgenW⟩

/-- On an affine open where the complement of the support is the basic open of a nonzerodivisor,
restriction of functions to that complement is injective. -/
theorem injective_app_compl_support_of_chart (W : X.affineOpens) (f : Γ(X, W.1))
    (hbasic : X.basicOpen f = W.1 ⊓ I.support.compl) (hf : IsRegular f) :
    Function.Injective (((Scheme.Opens.ι I.support.compl).app W.1).hom) := by
  let Uc : X.Opens := I.support.compl
  let j : Uc.toScheme ⟶ X := Scheme.Opens.ι Uc
  have hR : j ''ᵁ (j ⁻¹ᵁ W.1) = X.basicOpen f := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, hbasic,
      inf_comm]
  have hRW : j ''ᵁ (j ⁻¹ᵁ W.1) ≤ W.1 := (hR.trans hbasic).le.trans inf_le_left
  let rho : Γ(X, W.1) →+* Γ(X, j ''ᵁ (j ⁻¹ᵁ W.1)) :=
    (X.presheaf.map (homOfLE hRW).op).hom
  let _ : Algebra Γ(X, W.1) Γ(X, j ''ᵁ (j ⁻¹ᵁ W.1)) := rho.toAlgebra
  have _ : IsLocalization.Away f Γ(X, j ''ᵁ (j ⁻¹ᵁ W.1)) :=
    W.2.isLocalization_of_eq_basicOpen f (homOfLE hRW) hR
  have hrho : Function.Injective rho := by
    refine IsLocalization.injectiveₛ (M := Submonoid.powers f) _ fun g hg => ?_
    obtain ⟨n, rfl⟩ := hg
    exact hf.pow n
  have hcomp : j.app W.1 ≫ (j.appIso (j ⁻¹ᵁ W.1)).inv =
      X.presheaf.map (homOfLE hRW).op := j.app_appIso_inv W.1
  have hcompi : Function.Injective (j.app W.1 ≫ (j.appIso (j ⁻¹ᵁ W.1)).inv).hom := by
    simpa only [hcomp, RingHom.comp_apply] using hrho
  exact fun a b hab => hcompi (congrArg (j.appIso (j ⁻¹ᵁ W.1)).inv.hom hab)

/-- The comorphism of the complementary open immersion is injective. -/
theorem injective_app_compl_support (hI : IsEffectiveCartierDivisor I) (V : X.Opens) :
    Function.Injective (((Scheme.Opens.ι I.support.compl).app V).hom) := by
  let Uc : X.Opens := I.support.compl
  let j : Uc.toScheme ⟶ X := Scheme.Opens.ι Uc
  intro s t hst
  refine X.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨W, hxW, hWV, f, hf, hbasic⟩ :=
    exists_affineOpen_basicOpen_eq_inf_compl_support I hI V x hx
  refine ⟨W.1, hWV, hxW, injective_app_compl_support_of_chart I W f hbasic hf ?_⟩
  have hn := j.naturality (homOfLE hWV).op
  have hn_s := congrArg (fun k => k.hom s) hn
  have hn_t := congrArg (fun k => k.hom t) hn
  simp only [ConcreteCategory.comp_apply] at hn_s hn_t
  rw [hn_s, hn_t]
  exact congrArg (Uc.toScheme.presheaf.map ((Opens.map j.base).map (homOfLE hWV)).op).hom hst

/-- The comorphism of a morphism of schemes is a monomorphism as soon as it is injective on
sections over every open. -/
theorem mono_c_of_forall_app_injective {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (h : ∀ V : Z.Opens, Function.Injective (f.app V).hom) : Mono f.c := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun V => (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mpr (h V.unop)

/-- The complement of an effective Cartier divisor is scheme-theoretically dense in the ambient
scheme ([Stacks, Tag 07ZU]). -/
@[stacks 07ZU "scheme-theoretic density"]
theorem isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor
    (hI : IsEffectiveCartierDivisor I) :
    Scheme.Opens.IsSchemeTheoreticallyDense I.support.compl := by
  simpa only [Scheme.Opens.opensRange_ι] using
    (isSchemeTheoreticallyDense_opensRange_iff_mono (Scheme.Opens.ι I.support.compl)).2
      (mono_c_of_forall_app_injective _ (injective_app_compl_support I hI))

end DCAG.Divisors

end
