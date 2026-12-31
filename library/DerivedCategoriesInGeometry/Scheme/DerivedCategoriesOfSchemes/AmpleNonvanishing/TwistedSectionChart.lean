/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/TwistedSectionChart.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.VanishingLocal
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective

/-!
# Nonzero twisted sections of a quasi-coherent module on an ample chart

Let `X` be a scheme with an ample invertible `𝒪_X`-module `L` and `F` a nonzero quasi-coherent
`𝒪_X`-module. There are an exponent `p`, a global section `σ` of `L ^⊗ p` with affine nonvanishing
open `X_σ`, a nonzero section `t` of `F` over `X_σ`, and a nonzero global section `τ` of
`F ⊗ L ^⊗ p` that restricts on `X_σ` to `t ⊗ σ`. In particular `Γ(X, F ⊗ L ^⊗ p) ≠ 0`. This is a
step in the proof that the negative powers of `L` generate `D_QCoh(𝒪_X)` ([Stacks, Tag 0BQR]).

## Main results

* `DCAG.AmpleNonvanishingChart.exists_point_not_isZero_stalk`: a nonzero sheaf of modules on a
  scheme has a point with nonzero stalk.
* `DCAG.AmpleNonvanishingChart.exists_section_ne_zero_of_isAffineOpen`: a quasi-coherent module
  with a nonzero stalk at a point of an affine open has a nonzero section on that open.
* `DCAG.AmpleNonvanishingChart.exists_twistedSection_restrict_eq_tensorSection`: the existence of
  `p`, `σ`, `t` and `τ`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MonoidalCategory
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.SectionExtension (resTop)
open DCAG.SectionTensorFormula (tensorSection)

universe u

namespace DCAG.AmpleNonvanishingChart

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

/-! ### The two local steps -/

/-- A nonzero sheaf of modules on a scheme has a point with nonzero stalk. The contrapositive of
`AlgebraicGeometry.isZero_of_forall_isZero_stalk`. -/
theorem exists_point_not_isZero_stalk {X : Scheme.{u}} (F : X.Modules) (hF : ¬ IsZero F) :
    ∃ x : X, ¬ IsZero (F.presheaf.stalk x) := by
  by_contra h
  exact hF (AlgebraicGeometry.isZero_of_forall_isZero_stalk F
    fun x ↦ not_not.mp fun hx ↦ h ⟨x, hx⟩)

/-- A quasi-coherent module with a nonzero stalk at a point of an affine open has a nonzero section
there. Were every section of `F` on the affine open `V` zero, the restriction of `F` to `V` would be
a zero object, hence every stalk of `F` at a point of `V` would vanish. -/
theorem exists_section_ne_zero_of_isAffineOpen {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (V : X.Opens) (hV : IsAffineOpen V) (x : X) (hx : x ∈ V)
    (hFx : ¬ IsZero (F.presheaf.stalk x)) :
    ∃ t : Γ(F, V), t ≠ 0 := by
  have hVa : IsAffine (V : Scheme) := hV
  by_contra hno
  rw [not_exists] at hno
  have hsub : Subsingleton Γ(F, V) :=
    ⟨fun a b ↦ by rw [not_not.mp (hno a), not_not.mp (hno b)]⟩
  have hsub' : Subsingleton
      (((Scheme.Modules.restrictFunctor V.ι).obj F).val.obj (op (⊤ : (V : Scheme).Opens))) := by
    dsimp [Scheme.Modules.restrictFunctor, SheafOfModules.pushforward,
      PresheafOfModules.pushforward, PresheafOfModules.pushforward₀,
      PresheafOfModules.pushforward₀Obj]
    change Subsingleton (F.val.obj (op (V.ι ''ᵁ (⊤ : (V : Scheme).Opens))))
    rw [Scheme.Opens.ι_image_top]
    exact hsub
  exact hFx (DCAG.AlgebraicGeometry.SchemeHigherDirectImage.isZero_stalk_of_isZero_restrict
    V F x hx (DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine
      ((Scheme.Modules.restrictFunctor V.ι).obj F)
      (ModuleCat.isZero_iff_subsingleton.mpr hsub')))

/-! ### A section over a nonvanishing open extends after a twist -/

/-- For `L` an ample invertible `𝒪_X`-module and `F` a nonzero quasi-coherent `𝒪_X`-module there are
an exponent `p`, a global section `σ` of `L ^⊗ p` with affine nonvanishing open `U = X_σ`, a nonzero
section `t` of `F` over `U`, and a nonzero global section `τ` of `F ⊗ L ^⊗ p` with
`τ|_U = t ⊗ σ|_U`. -/
@[stacks 0BQR "for a quasi-coherent module"]
theorem exists_twistedSection_restrict_eq_tensorSection {X : Scheme.{u}} (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (F : X.Modules) [F.IsQuasicoherent]
    (hF : ¬ IsZero F) :
    ∃ (p : ℕ) (σ : Γ(tensorPowModule X L (p : ℤ), ⊤)) (U : X.Opens)
      (τ : Γ(F ⊗ tensorPowModule X L (p : ℤ), ⊤)) (t : Γ(F, U)),
      U = DCAG.AmpleTheory.powNonvanishingOpen X L p σ ∧ IsAffineOpen U ∧ t ≠ 0 ∧ τ ≠ 0 ∧
        resTop U τ = tensorSection F (tensorPowModule X L (p : ℤ)) t (resTop U σ) := by
  obtain ⟨x, hx⟩ := exists_point_not_isZero_stalk F hF
  obtain ⟨n, hn, s, haff, hxs⟩ :=
    DCAG.AmpleTheory.IsAmple.exists_affine_nonvanishingOpen X L hL x
  obtain ⟨t, ht⟩ := exists_section_ne_zero_of_isAffineOpen F _ haff x hxs hx
  obtain ⟨p, σ, τ, hopen, heq⟩ :=
    DCAG.ModuleSectionExtension.exists_tensorPow_tensorSection_of_isAmple L hL F hn s t
  refine ⟨p, σ, DCAG.AmpleTheory.powNonvanishingOpen X L n s, τ, t, hopen, haff, ht, ?_, heq⟩
  intro hτ
  refine ht (DCAG.SectionProduct.eq_zero_of_tensorSection_eq_zero F
    (tensorPowModule X L (p : ℤ)) σ (fun y hy ↦ ?_) ?_)
  · rw [hopen] at hy
    exact hy
  · rw [← heq, hτ]
    simp

end DCAG.AmpleNonvanishingChart
