/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/ChartGamma.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.Divisors.TwistedSheaf.DifferenceSequences
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.AwayChart
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartBaseChange
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartQcoh
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartTranspose
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ComparisonSections

/-!
# The comparison map of twists is an isomorphism for a coefficient extension

For a graded module `M` over a graded ring `𝒜` and `f` homogeneous of positive degree, the global
sections of the inverse image of `M̃` along the chart `Spec 𝒜₍f₎ ⟶ Proj 𝒜` are `M₍f₎`. The
comparison map of twists is an isomorphism on charts of degree one, and hence for a change of the
coefficient ring of a polynomial ring.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.restrictTranspose_app`: For `u : M ⟶ i_* N` with `i` an
  open immersion, the transpose of `u` along `AlgebraicGeometry.Scheme.Modules.restrictAdjunction`
  is on sections over an open `V` with image `W` the map `u` on sections over `W`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.homEquiv_symm_eq_restrict`: The inverse adjoint
  transpose along an open immersion is the transpose along the restriction adjunction, under
  `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.chartTopDegreeZeroEquiv` and
  `DCAG.AlgebraicGeometry.TwistChartLocality.chartΓIso`: the global sections of `M̃` on the chart of
  `f` are `M₍f₎`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.chartΓIso_moduleSpecΓ_chartAdjointTwistMap`: On global
  sections, `DCAG.AlgebraicGeometry.TwistChartLocality.chartAdjointTwistMap` is
  `DCAG.AlgebraicGeometry.TwistChartLocality.twistDegreeZeroMap`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.isIso_transpose_chartAdjointTwistMap` and
  `DCAG.AlgebraicGeometry.TwistChartLocality.isIso_pullback_awayι_map_twistMap`: on a chart of
  degree one, the inverse image of the comparison map of twists is an isomorphism.
* `DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport`: In every degree, the inverse
  image along `DCAG.ProjectiveCohomology.projModelMap` of the twisting sheaf of the integral model
  is isomorphic to the twisting sheaf of `Proj S[T₀, …, Tₙ]`.

## References

* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry DirectSum HomogeneousIdeal HomogeneousLocalization
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open AlgebraicGeometry.Scheme.Modules
open DCAG.GradedLocalization
open scoped ChangeOfRings TensorProduct
open DCAG.AlgebraicGeometry.ProjPolyChart (integralCoeffHom)

namespace DCAG.AlgebraicGeometry.TwistChartLocality

universe u

/-! ### The inverse adjoint transpose along an open immersion, on sections -/

section General

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i] (M : Y.Modules) (N : X.Modules)
  (u : M ⟶ (pushforward i).obj N)

/-- For `u : M ⟶ i_* N` with `i` an open immersion, the transpose of `u` along
`AlgebraicGeometry.Scheme.Modules.restrictAdjunction` is on sections over an open `V` with image `W`
the map `u` on sections over `W`. -/
theorem restrictTranspose_app (V : X.Opens) (W : Y.Opens) (hW : i ''ᵁ V = W)
    (hV : i ⁻¹ᵁ W = V) (x : Γ(M, W)) :
    (((restrictAdjunction i).homEquiv M N).symm u).app V
        ((imageSectionsIso i M V W hW).inv x) =
      N.presheaf.map (eqToHom hV.symm).op (u.app W x) := by
  subst hV
  set θ := ((restrictAdjunction i).homEquiv M N).symm u with hθ
  have hdef : (restrictAdjunction i).unit.app M ≫ (pushforward i).map θ = u := by
    have h := ((restrictAdjunction i).homEquiv M N).apply_symm_apply u
    rwa [Adjunction.homEquiv_unit] at h
  have hd2 := congrArg (fun h ↦ Scheme.Modules.Hom.app h W) hdef
  simp only [Hom.comp_app, pushforward_map_app] at hd2
  have hkey : M.presheaf.map (eqToHom hW).op =
      Hom.app ((restrictAdjunction i).unit.app M) W := by
    rw [restrictAdjunction_unit_app_app]
    congr 1
  have hid : N.presheaf.map (eqToHom (rfl : i ⁻¹ᵁ W = i ⁻¹ᵁ W)).op = 𝟙 _ := by
    rw [eqToHom_refl, op_id, N.presheaf.map_id]
  refine Eq.trans (congrArg (ConcreteCategory.hom (Hom.app θ _))
    (ConcreteCategory.congr_hom hkey x)) ?_
  refine Eq.trans (ConcreteCategory.comp_apply _ _ _).symm ?_
  refine Eq.trans (ConcreteCategory.congr_hom hd2 x) ?_
  exact ((ConcreteCategory.congr_hom hid _).trans (ConcreteCategory.id_apply _)).symm

/-- The unit of the restriction adjunction, followed by the comparison with the inverse image, is
the unit of the inverse-image adjunction. -/
private theorem restrictAdjunction_unit_comp_map_hom :
    (restrictAdjunction i).unit.app M ≫
        (pushforward i).map ((restrictFunctorIsoPullback i).hom.app M) =
      (pullbackPushforwardAdjunction i).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ _

/-- The inverse adjoint transpose along an open immersion is the transpose along the restriction
adjunction, under `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`. -/
theorem homEquiv_symm_eq_restrict :
    ((pullbackPushforwardAdjunction i).homEquiv M N).symm u =
      (restrictFunctorIsoPullback i).inv.app M ≫
        ((restrictAdjunction i).homEquiv M N).symm u := by
  have hu : (restrictFunctorIsoPullback i).hom.app M ≫
      ((pullbackPushforwardAdjunction i).homEquiv M N).symm u =
      ((restrictAdjunction i).homEquiv M N).symm u := by
    refine ((restrictAdjunction i).homEquiv M N).injective ?_
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, restrictAdjunction_unit_comp_map_hom, ← Adjunction.homEquiv_unit,
      Equiv.apply_symm_apply]
  rw [← hu, Iso.inv_hom_id_app_assoc]

/-- The action on sections of a morphism of modules commutes with restriction to a smaller
open. -/
@[reassoc]
theorem app_naturality {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {V W : X.Opens}
    (h : V ⟶ W) :
    Scheme.Modules.Hom.app φ W ≫ N.presheaf.map h.op =
      M.presheaf.map h.op ≫ Scheme.Modules.Hom.app φ V :=
  (φ.mapPresheaf.naturality h.op).symm

/-- On sections over `U`, the unit of the inverse-image adjunction of an open immersion `i` is the
restriction `Γ(M, U) ⟶ Γ(M, i ''ᵁ (i ⁻¹ᵁ U))` followed by the comparison of the restricted module
with the inverse image. -/
@[reassoc]
theorem unit_app_eq_comp (U : Y.Opens) :
    Scheme.Modules.Hom.app ((pullbackPushforwardAdjunction i).unit.app M) U =
      M.presheaf.map (homOfLE (i.image_preimage_le U)).op ≫ (M.restrictAppIso i (i ⁻¹ᵁ U)).inv ≫
        Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).hom.app M) (i ⁻¹ᵁ U) := by
  have h1 := congrArg (fun h ↦ Scheme.Modules.Hom.app h U)
    (restrictAdjunction_unit_comp_map_hom i M)
  simp only [Hom.comp_app, pushforward_map_app, restrictAdjunction_unit_app_app] at h1
  exact h1.symm

/-- The unit of the inverse-image adjunction of an open immersion, on a section. -/
theorem unit_app_apply (U : Y.Opens) (t : Γ(M, U)) :
    Scheme.Modules.Hom.app ((pullbackPushforwardAdjunction i).unit.app M) U t =
      Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).hom.app M) (i ⁻¹ᵁ U)
        ((M.restrictAppIso i (i ⁻¹ᵁ U)).inv
          (M.presheaf.map (homOfLE (i.image_preimage_le U)).op t)) := by
  refine Eq.trans (ConcreteCategory.congr_hom (unit_app_eq_comp i M U) t) ?_
  refine Eq.trans (ConcreteCategory.comp_apply _ _ _) ?_
  exact ConcreteCategory.comp_apply _ _ _

/-- At `U = i ''ᵁ ⊤`, the unit of the inverse-image adjunction of an open immersion `i`, followed by
the restriction maps to the whole source and the identification of the sections there with `Γ(M,
U)`, is the identity of `Γ(M, U)`. -/
theorem collapse (U : Y.Opens) (hW : i ''ᵁ ⊤ = U) (V₂ : X.Opens)
    (h₂ : V₂ ⟶ i ⁻¹ᵁ U) (h₃ : (⊤ : X.Opens) ⟶ V₂) :
    M.presheaf.map (homOfLE (i.image_preimage_le U)).op ≫ (M.restrictAppIso i (i ⁻¹ᵁ U)).inv ≫
        Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).hom.app M) (i ⁻¹ᵁ U) ≫
        ((pullback i).obj M).presheaf.map h₂.op ≫
        ((pullback i).obj M).presheaf.map h₃.op ≫
        Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).inv.app M) ⊤ ≫
        (imageSectionsIso i M ⊤ U hW).hom = 𝟙 Γ(M, U) := by
  have hhi : Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).hom.app M) ⊤ ≫
      Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).inv.app M) ⊤ = 𝟙 _ := by
    rw [← Hom.comp_app, Iso.hom_inv_id_app, Hom.id_app]
  simp only [imageSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  rw [app_naturality_assoc ((restrictFunctorIsoPullback i).hom.app M) h₂,
    app_naturality_assoc ((restrictFunctorIsoPullback i).hom.app M) h₃,
    ← Category.assoc (Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).hom.app M) ⊤),
    hhi, Category.id_comp]
  simp only [map_restrictAppIso_hom_assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  exact Eq.trans (congrArg M.presheaf.map (Subsingleton.elim _ (𝟙 (Opposite.op U))))
    (M.presheaf.map_id _)

/-- `DCAG.AlgebraicGeometry.TwistChartLocality.collapse` on a section. -/
theorem collapse_apply (U : Y.Opens) (hW : i ''ᵁ ⊤ = U) (V₂ : X.Opens)
    (h₂ : V₂ ⟶ i ⁻¹ᵁ U) (h₃ : (⊤ : X.Opens) ⟶ V₂) (t : Γ(M, U)) :
    (imageSectionsIso i M ⊤ U hW).hom
        (Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).inv.app M) ⊤
          (((pullback i).obj M).presheaf.map h₃.op
            (((pullback i).obj M).presheaf.map h₂.op
              (Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).hom.app M) (i ⁻¹ᵁ U)
                ((M.restrictAppIso i (i ⁻¹ᵁ U)).inv
                  (M.presheaf.map (homOfLE (i.image_preimage_le U)).op t)))))) = t := by
  have h := ConcreteCategory.congr_hom (collapse i M U hW V₂ h₂ h₃) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] at h
  exact h

/-- `DCAG.AlgebraicGeometry.TwistChartLocality.collapse` for the unit of the inverse-image
adjunction. -/
theorem collapse_unit_apply (U : Y.Opens) (hW : i ''ᵁ ⊤ = U) (V₂ : X.Opens)
    (h₂ : V₂ ⟶ i ⁻¹ᵁ U) (h₃ : (⊤ : X.Opens) ⟶ V₂) (t : Γ(M, U)) :
    (imageSectionsIso i M ⊤ U hW).hom
        (Scheme.Modules.Hom.app ((restrictFunctorIsoPullback i).inv.app M) ⊤
          (((pullback i).obj M).presheaf.map h₃.op
            (((pullback i).obj M).presheaf.map h₂.op
              (Scheme.Modules.Hom.app ((pullbackPushforwardAdjunction i).unit.app M) U t))))
      = t := by
  rw [unit_app_apply]
  exact collapse_apply i M U hW V₂ h₂ h₃ t

end General

/-! ### The chart sections of an associated module sheaf -/

section ChartSections

variable {S M : Type u} {σ τ : Type u}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒜 𝒨]

/-- The image of the whole chart spectrum of `f` is the standard open `D₊(f)`. -/
theorem awayι_image_top {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    AlgebraicGeometry.Proj.awayι 𝒜 f hf hd ''ᵁ ⊤ = AlgebraicGeometry.Proj.basicOpen 𝒜 f := by
  rw [Scheme.Hom.image_top_eq_opensRange, AlgebraicGeometry.Proj.opensRange_awayι]

/-- The global sections of the restriction of `M̃` to the chart of `f` are `M₍f₎`, linearly over
`𝒜₍f₎`. -/
def chartTopDegreeZeroEquiv {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (moduleSpecΓFunctor (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).obj
        ((show (AlgebraicGeometry.Proj 𝒜).Modules from
          associatedModuleSheaf 𝒜 𝒨).restrict (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd))
      ≃ₗ[HomogeneousLocalization.Away 𝒜 f] GradedModuleDegreeZeroLocalization 𝒜 𝒨 f := by
  let N : (AlgebraicGeometry.Proj 𝒜).Modules := associatedModuleSheaf 𝒜 𝒨
  let E := associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd
  let I := imageSectionsIso (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) N ⊤
    (AlgebraicGeometry.Proj.basicOpen 𝒜 f) (awayι_image_top 𝒜 hf hd)
  let Aeq := (AddEquiv.ofBijective I.hom.hom (ConcreteCategory.bijective_of_isIso I.hom)).trans
    E.toAddEquiv
  refine { Aeq with map_smul' := fun r x ↦ ?_ }
  change E (I.hom (r • x)) = r • E (I.hom x)
  rw [← DCAG.AlgebraicGeometry.SectionsColimit.moduleSpecΓ_smul
    (N.restrict (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)) r x]
  have hscalar := ConcreteCategory.congr_hom (awayι_appIso_top_inv 𝒜 hf hd) r
  simp only [ConcreteCategory.comp_apply] at hscalar
  refine Eq.trans (congrArg E (imageSectionsIso_smul
    (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) N ⊤
    (AlgebraicGeometry.Proj.basicOpen 𝒜 f) (awayι_image_top 𝒜 hf hd) _ x)) ?_
  rw [hscalar]
  exact E.map_smul r _

/-- The global sections of the inverse image of `M̃` on the spectrum of the chart of `f` are `M₍f₎`,
as an `𝒜₍f₎`-module. -/
def chartΓIso {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (moduleSpecΓFunctor (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).obj
        ((pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj
          (associatedModuleSheaf 𝒜 𝒨)) ≅
      ModuleCat.of (HomogeneousLocalization.Away 𝒜 f)
        (GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :=
  (moduleSpecΓFunctor (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).mapIso
      (((restrictFunctorIsoPullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).app
        (associatedModuleSheaf 𝒜 𝒨)).symm) ≪≫
    (chartTopDegreeZeroEquiv 𝒜 𝒨 hf hd).toModuleIso

/-- The chart identification of
`DCAG.AlgebraicGeometry.TwistChartLocality.chartΓIso` is, by construction, the comparison of the
inverse image with the restriction, followed by the identification of restricted sections with
sections over the image and by the standard-open identification. -/
theorem chartΓIso_hom_apply {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (w : (moduleSpecΓFunctor (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).obj
      ((pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj (associatedModuleSheaf 𝒜 𝒨))) :
    (chartΓIso 𝒜 𝒨 hf hd).hom w =
      associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd
        ((imageSectionsIso (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)
            (show (AlgebraicGeometry.Proj 𝒜).Modules from associatedModuleSheaf 𝒜 𝒨) ⊤
            (AlgebraicGeometry.Proj.basicOpen 𝒜 f) (awayι_image_top 𝒜 hf hd)).hom
          (Scheme.Modules.Hom.app
            ((restrictFunctorIsoPullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).inv.app
              (associatedModuleSheaf 𝒜 𝒨)) ⊤ w)) :=
  rfl

/-- The whole chart spectrum of `f` is the inverse image of the standard open `D₊(f)`. -/
theorem awayι_preimage_basicOpen_self {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    AlgebraicGeometry.Proj.awayι 𝒜 f hf hd ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f = ⊤ := by
  refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x ↦ ?_)
  have hx : (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd).base x ∈
      AlgebraicGeometry.Proj.basicOpen 𝒜 f := by
    rw [← AlgebraicGeometry.Proj.opensRange_awayι 𝒜 f hf hd]
    exact ⟨x, rfl⟩
  exact hx

end ChartSections

/-! ### The global sections of the chart transpose -/

section ChartTranspose

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ) (hψ : ℬ₊ ≤ 𝒜₊.map ψ) {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) (n : ℤ)

/-- The two factorizations of the chart square's diagonal have the same inverse image of
`D₊(f)`. -/
theorem awayι_comp_map_preimage :
    (Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
          AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f =
      (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd ≫
          AlgebraicGeometry.Proj.map ψ hψ) ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f := by
  rw [AlgebraicGeometry.Proj.awayι_comp_map ψ hψ hd f hf]

/-- The inverse image of `D₊(f)` along the chart square's diagonal is the whole chart spectrum
of `ψ f`. -/
theorem comp_preimage_basicOpen_self :
    (Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
          AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen 𝒜 f = ⊤ := by
  rw [show (Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
        AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f =
      Spec.map (CommRingCat.ofHom (Away.map ψ f)) ⁻¹ᵁ
        (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd ⁻¹ᵁ
          AlgebraicGeometry.Proj.basicOpen 𝒜 f) from rfl,
    awayι_preimage_basicOpen_self 𝒜 hf hd]
  rfl

/-- On sections over the chart of `f`, the morphism `chartPushforwardTwistMap` is the comparison map
of twists on sections over `D₊(f)`. -/
theorem chartΓIso_chartPushforwardTwistMap
    (x : Γ(twistingSheaf 𝒜 n, AlgebraicGeometry.Proj.basicOpen 𝒜 f)) :
    (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd).hom
        (((pushforward (Spec.map (CommRingCat.ofHom (Away.map ψ f)))).obj
              ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).obj
                (twistingSheaf ℬ n))).presheaf.map
            (eqToHom (awayι_preimage_basicOpen_self 𝒜 hf hd).symm).op
          (Scheme.Modules.Hom.app (chartPushforwardTwistMap 𝒜 ℬ ψ hψ hd hf n)
            (AlgebraicGeometry.Proj.basicOpen 𝒜 f) x)) =
      associatedModuleSheafStandardOpenEquiv ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd
        (Scheme.Modules.Hom.app (DCAG.ProjTwistComparison.pushforwardTwistMap ψ hψ n)
          (AlgebraicGeometry.Proj.basicOpen 𝒜 f) x) := by
  refine Eq.trans (chartΓIso_hom_apply ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd _) ?_
  refine congrArg _ ?_
  exact collapse_unit_apply (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)
    (twistingSheaf ℬ n) (AlgebraicGeometry.Proj.basicOpen ℬ (ψ f))
    (awayι_image_top ℬ (ψ.map_mem hf) hd)
    ((Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
        AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f)
    (eqToHom (awayι_comp_map_preimage 𝒜 ℬ ψ hψ hd hf))
    (homOfLE (le_of_eq (comp_preimage_basicOpen_self 𝒜 ℬ ψ hd hf).symm))
    (Scheme.Modules.Hom.app (DCAG.ProjTwistComparison.pushforwardTwistMap ψ hψ n)
      (AlgebraicGeometry.Proj.basicOpen 𝒜 f) x)

/-- The comparison map sends the section of an element of `𝒜(n)₍f₎` to the section of its image
under `twistDegreeZeroMap`. -/
theorem pushforwardTwistMap_degreeZeroToSection
    (z : GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 n) f) :
    Scheme.Modules.Hom.app (DCAG.ProjTwistComparison.pushforwardTwistMap ψ hψ n)
        (AlgebraicGeometry.Proj.basicOpen 𝒜 f)
        (degreeZeroToSection 𝒜 (twistGrading (S := A) 𝒜 n) f z) =
      degreeZeroToSection ℬ (twistGrading (S := B) ℬ n) (ψ f)
        (twistDegreeZeroMap 𝒜 ℬ ψ f n z) :=
  Subtype.ext (funext fun y ↦ sectionsMap_degreeZeroToSection_val 𝒜 ℬ ψ hψ n z y y.2)

/-- The explicit pointwise comparison is the algebraic map, in degree-zero coordinates. -/
theorem standardOpenEquiv_pushforwardTwistMap
    (x : (associatedModuleSheaf 𝒜 (twistGrading (S := A) 𝒜 n)).val.obj
      (.op (ProjectiveSpectrum.basicOpen 𝒜 f))) :
    associatedModuleSheafStandardOpenEquiv ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd
        (Scheme.Modules.Hom.app (DCAG.ProjTwistComparison.pushforwardTwistMap ψ hψ n)
          (AlgebraicGeometry.Proj.basicOpen 𝒜 f) x) =
      twistDegreeZeroMap 𝒜 ℬ ψ f n
        (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 n) hf hd x) := by
  obtain ⟨z, rfl⟩ := degreeZeroToSection_surjective 𝒜 (twistGrading (S := A) 𝒜 n) hf hd x
  rw [pushforwardTwistMap_degreeZeroToSection 𝒜 ℬ ψ hψ n z,
    associatedModuleSheafStandardOpenEquiv_degreeZeroToSection]
  exact associatedModuleSheafStandardOpenEquiv_degreeZeroToSection ℬ
    (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd _

/-- On global sections, `DCAG.AlgebraicGeometry.TwistChartLocality.chartAdjointTwistMap` is
`DCAG.AlgebraicGeometry.TwistChartLocality.twistDegreeZeroMap`. -/
theorem chartΓIso_moduleSpecΓ_chartAdjointTwistMap
    (y : (moduleSpecΓFunctor (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).obj
      ((pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj (twistingSheaf 𝒜 n))) :
    (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd).hom
        ((moduleSpecΓFunctor (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).map
          (chartAdjointTwistMap 𝒜 ℬ ψ hψ hd hf n) y) =
      twistDegreeZeroMap 𝒜 ℬ ψ f n
        ((chartΓIso 𝒜 (twistGrading (S := A) 𝒜 n) hf hd).hom y) := by
  have hg := homEquiv_symm_eq_restrict (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)
    (twistingSheaf 𝒜 n)
    ((pushforward (Spec.map (CommRingCat.ofHom (Away.map ψ f)))).obj
      ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).obj
        (twistingSheaf ℬ n)))
    (chartPushforwardTwistMap 𝒜 ℬ ψ hψ hd hf n)
  refine Eq.trans (congrArg (ConcreteCategory.hom
    (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd).hom)
    (congrArg (fun m ↦ ConcreteCategory.hom (Scheme.Modules.Hom.app m ⊤) y) hg)) ?_
  refine Eq.trans (congrArg (fun w ↦ ConcreteCategory.hom
      (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd).hom
      (ConcreteCategory.hom (Scheme.Modules.Hom.app
        (((restrictAdjunction (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).homEquiv _ _).symm
          (chartPushforwardTwistMap 𝒜 ℬ ψ hψ hd hf n)) ⊤) w))
    (Iso.hom_inv_id_apply (imageSectionsIso (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)
      (show (AlgebraicGeometry.Proj 𝒜).Modules from twistingSheaf 𝒜 n) ⊤
      (AlgebraicGeometry.Proj.basicOpen 𝒜 f) (awayι_image_top 𝒜 hf hd)) _).symm) ?_
  refine Eq.trans (congrArg (ConcreteCategory.hom
      (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) hd).hom)
    (restrictTranspose_app (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) (twistingSheaf 𝒜 n) _
      (chartPushforwardTwistMap 𝒜 ℬ ψ hψ hd hf n) ⊤
      (AlgebraicGeometry.Proj.basicOpen 𝒜 f) (awayι_image_top 𝒜 hf hd)
      (awayι_preimage_basicOpen_self 𝒜 hf hd) _)) ?_
  refine Eq.trans (chartΓIso_chartPushforwardTwistMap 𝒜 ℬ ψ hψ hd hf n _) ?_
  refine Eq.trans (standardOpenEquiv_pushforwardTwistMap 𝒜 ℬ ψ hψ hd hf n _) ?_
  exact congrArg _ (chartΓIso_hom_apply 𝒜 (twistGrading (S := A) 𝒜 n) hf hd y).symm

end ChartTranspose

/-! ### The chart transpose is invertible, in degree one -/

section DegreeOne

universe v v'

variable {A B : Type u} {R : Type v} {R' : Type v'}
  [CommRing A] [CommRing B] [CommRing R] [CommRing R'] [Algebra R A] [Algebra R' B]
  (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R' B) [_root_.GradedAlgebra 𝒜]
  [_root_.GradedAlgebra ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ) (hψ : ℬ₊ ≤ 𝒜₊.map ψ) {f : A} (hf : f ∈ 𝒜 1) (n : ℤ)

/-- `twistDegreeZeroMap` as a morphism of `𝒜₍f₎`-modules into the restriction of scalars of `ℬ(n)₍ψ
f₎`. -/
def twistDegreeZeroSemilinear :
    ModuleCat.of (Away 𝒜 f)
        (GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 n) f) ⟶
      (ModuleCat.restrictScalars (Away.map ψ f)).obj
        (ModuleCat.of (Away ℬ (ψ f))
          (GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ n) (ψ f))) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (Away.map ψ f)).obj
      (ModuleCat.of (Away ℬ (ψ f))
        (GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ n) (ψ f))))
    { toFun := twistDegreeZeroMap 𝒜 ℬ ψ f n
      map_add' := fun a b ↦ map_add (twistDegreeZeroMap 𝒜 ℬ ψ f n) a b
      map_smul' := twistDegreeZeroMap_smul 𝒜 ℬ ψ f n }

/-- The morphism `ℬ₍ψ f₎ ⊗_{𝒜₍f₎} 𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎` of `ℬ₍ψ f₎`-modules given by
`twistDegreeZeroMap`. -/
def twistDegreeZeroExtension :
    (ModuleCat.extendScalars (Away.map ψ f)).obj
        (ModuleCat.of (Away 𝒜 f)
          (GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 n) f)) ⟶
      ModuleCat.of (Away ℬ (ψ f))
        (GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ n) (ψ f)) :=
  (ModuleCat.extendScalars (Away.map ψ f)).map (twistDegreeZeroSemilinear 𝒜 ℬ ψ n) ≫
    (ModuleCat.extendRestrictScalarsAdj (Away.map ψ f)).counit.app
      (ModuleCat.of (Away ℬ (ψ f))
        (GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ n) (ψ f)))

/-- The extension of scalars of the chart comparison, on a pure tensor. -/
theorem twistDegreeZeroExtension_tmul
    (z : GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 n) f) :
    twistDegreeZeroExtension 𝒜 ℬ ψ n
        ((1 : Away ℬ (ψ f)) ⊗ₜ[Away 𝒜 f, Away.map ψ f] z) =
      twistDegreeZeroMap 𝒜 ℬ ψ f n z := by
  refine Eq.trans (ConcreteCategory.comp_apply _ _ _) ?_
  exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul (f := Away.map ψ f)
    (ModuleCat.of (Away ℬ (ψ f))
      (GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ n) (ψ f)))
    (twistDegreeZeroMap 𝒜 ℬ ψ f n z)

/-- The transpose of the comparison map of twists on the chart of a homogeneous element of degree
one is an isomorphism. -/
theorem isIso_transpose_chartAdjointTwistMap :
    IsIso (transpose (CommRingCat.ofHom (Away.map ψ f))
      ((pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf Nat.one_pos)).obj (twistingSheaf 𝒜 n))
      ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) Nat.one_pos)).obj
        (twistingSheaf ℬ n))
      (chartAdjointTwistMap 𝒜 ℬ ψ hψ Nat.one_pos hf n)) := by
  have := isQuasicoherent_pullback_awayι_twistingSheaf 𝒜 Nat.one_pos hf n
  have := isQuasicoherent_pullback_awayι_twistingSheaf ℬ Nat.one_pos (ψ.map_mem hf) n
  have : IsIso (twistDegreeZeroExtension 𝒜 ℬ ψ n) :=
    DCAG.AlgebraicGeometry.TwistChartDegreeOne.isIso_of_tmul_eq_twistDegreeZeroMap 𝒜 ℬ ψ hf n _
      (twistDegreeZeroExtension_tmul 𝒜 ℬ ψ n)
  refine isIso_transpose_of_isIso_extension _ _ _ _
    ((ModuleCat.extendScalars (Away.map ψ f)).map
        (chartΓIso 𝒜 (twistGrading (S := A) 𝒜 n) hf Nat.one_pos).hom ≫
      twistDegreeZeroExtension 𝒜 ℬ ψ n ≫
      (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) Nat.one_pos).inv) ?_
  intro m
  refine Eq.trans (ConcreteCategory.comp_apply _ _ _) ?_
  refine Eq.trans (ConcreteCategory.comp_apply _ _ _) ?_
  refine Eq.trans (congrArg (ConcreteCategory.hom
      (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) Nat.one_pos).inv)
    (twistDegreeZeroExtension_tmul 𝒜 ℬ ψ n _)) ?_
  refine Eq.trans (congrArg (ConcreteCategory.hom
      (chartΓIso ℬ (twistGrading (S := B) ℬ n) (ψ.map_mem hf) Nat.one_pos).inv)
    (chartΓIso_moduleSpecΓ_chartAdjointTwistMap 𝒜 ℬ ψ hψ Nat.one_pos hf n m).symm) ?_
  exact Iso.hom_inv_id_apply _ _

/-- The inverse image of the comparison map of twists on the chart of a homogeneous element of
degree one is an isomorphism. -/
theorem isIso_pullback_awayι_map_twistMap :
    IsIso ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) Nat.one_pos)).map
      (DCAG.ProjTwistComparison.twistMap ψ hψ n)) :=
  (isIso_pullback_awayι_map_twistMap_iff 𝒜 ℬ ψ hψ Nat.one_pos hf n).mpr
    (isIso_transpose_chartAdjointTwistMap 𝒜 ℬ ψ hψ hf n)

end DegreeOne

/-! ### The twist transport for the polynomial grading -/

section Poly

open DCAG.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In every degree, the inverse image along `DCAG.ProjectiveCohomology.projModelMap` of the
twisting sheaf of the integral model is isomorphic to the twisting sheaf of `Proj S[T₀, …, Tₙ]`. -/
theorem hasPolyTwistTransport (S : Type u) [CommRing S] (m : ℕ) :
    HasPolyTwistTransport S m :=
  hasPolyTwistTransport_of_forall_pullback_awayι S m fun e _g hg ↦
    isIso_pullback_awayι_map_twistMap (polyGrading (ULift.{u} ℤ) m) (polyGrading S m)
      (polyGradedMap (Fin (m + 1)) (integralCoeffHom S))
      (irrelevant_le_map_polyGradedMap (Fin (m + 1)) (integralCoeffHom S)) hg e

end Poly

end DCAG.AlgebraicGeometry.TwistChartLocality
