/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedClassifying.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpenRepresents
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTriplePullback
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic

/-!
# The classifying morphism of a triple in charts, and its functoriality in the graded ring

Let `A = ⨁ 𝒜 n` be a graded ring, `d ≥ 1`, `L` an invertible module on a scheme `Y` and
`ψ : A^{(d)} ⟶ Γ_*(Y, L)` a graded map whose values in degree `d` generate `L`.  [Stacks, Tag 01N8]
attaches to `(d, L, ψ)` a morphism `r_ψ : Y ⟶ Proj A`.  On `Y_{ψ(f)}` it is the chart
`a / fⁿ ↦ ψ(a) / ψ(f)ⁿ` of `f`.

For a graded ring map `φ : A → B` and `ψ : B^{(d)} ⟶ Γ_*(Y, L)` such that the values of
`ψ ∘ φ` in degree `d` generate `L`, the morphism `r_ψ` followed by `Proj(φ)` is `r_{ψ ∘ φ}`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartGradedClassifying.comapVeronese`: the graded map `ψ ∘ φ`.

## Main results

* `DCAG.AlgebraicGeometry.ProjChartGradedClassifying.classifyingHom_eq_glued`: the classifying
  morphism is glued from the charts.
* `DCAG.AlgebraicGeometry.ProjChartGradedClassifying.ι_classifyingHom`: its restriction to
  `Y_{ψ(f)}` is the chart of `f`.
* `DCAG.AlgebraicGeometry.ProjChartGradedClassifying.toProj_classifyingHom_comp_projMap`:
  functoriality in the graded ring.
* `DCAG.AlgebraicGeometry.ProjChartGradedClassifying.toProj_classifyingHom_comp_projInclusionMap`:
  the case of the sections of a graded algebra over two affine opens `Z ⊆ V`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry HomogeneousLocalization HomogeneousIdeal Graded
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartCocycle
open DCAG.AlgebraicGeometry.ProjChartCocycleMatch
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjTripleClassifying
open DCAG.AlgebraicGeometry.RelativeProj (projInclusionMap)
open DCAG.AlgebraicGeometry.RelativeProjBridge (SheafGradedAlgebra)
open DCAG.MorphismToProj (HomogeneousRatios)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowerTrivialize (resTop)

universe u w

namespace DCAG.AlgebraicGeometry.ProjChartGradedClassifying

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### The classifying morphism is the glued chart morphism -/

section Glued

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L]

/-- The nonvanishing open of `ψ(g)` as a section of `L` lies in that of `ψ(g)` as a section of
`L ^⊗ 1`. -/
theorem le_nonvanishingOpen_psiSection (ψ : VeroneseSections 𝒜 d L) (g : 𝒜 d) :
    nonvanishingOpen Y L (psiSection 𝒜 ψ g)
      ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1) :=
  (nonvanishingOpen_psiSection 𝒜 ψ g).le

/-- The morphism glued from the charts of `ψ`, with the isomorphism glued from the trivializations,
is compatible with `ψ`. -/
theorem isCompatible_glued (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) :
    IsCompatible 𝒜 ψ
      ⟨glued 𝒜 ψ hd (le_nonvanishingOpen_psiSection 𝒜 ψ) hgen,
        alphaGlued 𝒜 ψ hd (le_nonvanishingOpen_psiSection 𝒜 ψ) hgen ≪≫ unitorPow L⟩ := by
  have hWle := le_nonvanishingOpen_psiSection 𝒜 ψ
  refine ⟨fun x ↦ ?_, fun f V hV n y hy a hay ↦ ?_⟩
  · rw [twistCast_hom_app_psiPullbackHom 𝒜 _ x (by simpa using x.2), Iso.trans_hom,
      Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
      alphaGlued_hom_app_top 𝒜 ψ hd hWle hgen ⟨(x : A), by simpa using x.2⟩]
    exact congrArg _ (ψ.toFun_eq_pow (by simpa using x.2) 1 x (pow_one _).symm).symm
  · have hVle : V ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow f.2 1) :=
      hV.trans (preimage_basicOpen_glued 𝒜 ψ hd hWle hgen f).le
    have hVW : V ≤ nonvanishingOpen Y L (psiSection 𝒜 ψ f) :=
      hVle.trans (nonvanishingOpen_psiSection 𝒜 ψ f).ge
    have hPhi : V.ι ≫ toProj 𝒜 (glued 𝒜 ψ hd hWle hgen)
        = (ψ.homogeneousRatios f.2 hVle).chartToProj hd := by
      rw [← Y.homOfLE_ι hVW, Category.assoc,
        ι_comp_toProj 𝒜 ψ hd hWle (ι_glued 𝒜 ψ hd hWle hgen) f,
        homOfLE_chartToProj 𝒜 ψ f.2 hd (hWle f) hVW]
    rw [ProjChartGluing.appLE_awayToSection (ψ.homogeneousRatios f.2 hVle) hd hPhi hV]
    exact ψ.resTop_eq_lift_smul f.2 hVle hd n y hy a hay

/-- The morphism of [Stacks, Tag 01N8] is the morphism glued from the charts of `ψ`. -/
theorem classifyingHom_eq_glued (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) :
    classifyingHom 𝒜 hd ψ hgen = glued 𝒜 ψ hd (le_nonvanishingOpen_psiSection 𝒜 ψ) hgen :=
  (eq_classifyingHom_of_isCompatible 𝒜 hd ψ hgen _ (isCompatible_glued 𝒜 hd ψ hgen)).symm

/-- The morphism `Y ⟶ U_d` of [Stacks, Tag 01N8] restricts to the chart of `g` on `Y_{ψ(g)}`. -/
theorem ι_classifyingHom (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) (g : 𝒜 d) :
    (nonvanishingOpen Y L (psiSection 𝒜 ψ g)).ι ≫ classifyingHom 𝒜 hd ψ hgen
      = ψ.toDegreeOpen g.2 (le_nonvanishingOpen_psiSection 𝒜 ψ g) hd := by
  rw [classifyingHom_eq_glued 𝒜 hd ψ hgen]
  exact ι_glued 𝒜 ψ hd (le_nonvanishingOpen_psiSection 𝒜 ψ) hgen g

/-- The morphism `Y ⟶ Proj A` of [Stacks, Tag 01N8] restricts to the chart of `g` on `Y_{ψ(g)}`. -/
theorem ι_toProj_classifyingHom (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) (g : 𝒜 d) :
    (nonvanishingOpen Y L (psiSection 𝒜 ψ g)).ι ≫ toProj 𝒜 (classifyingHom 𝒜 hd ψ hgen)
      = (ψ.homogeneousRatios g.2 (le_nonvanishingOpen_psiSection 𝒜 ψ g)).chartToProj hd := by
  rw [toProj, ← Category.assoc, ι_classifyingHom 𝒜 hd ψ hgen g,
    VeroneseSections.toDegreeOpen, ← toProj]
  exact HomogeneousRatios.toProj_toDegreeOpen _ hd

/-- The morphism `Y ⟶ Proj A` of [Stacks, Tag 01N8] restricts to the chart of `g` on every open
contained in `Y_{ψ(g)}`. -/
private theorem homOfLE_toProj_classifyingHom (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) (g : 𝒜 d) {V : Y.Opens}
    (hVW : V ≤ nonvanishingOpen Y L (psiSection 𝒜 ψ g))
    (hV : V ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1)) :
    V.ι ≫ toProj 𝒜 (classifyingHom 𝒜 hd ψ hgen)
      = (ψ.homogeneousRatios g.2 hV).chartToProj hd := by
  rw [← Y.homOfLE_ι hVW, Category.assoc, ι_toProj_classifyingHom 𝒜 hd ψ hgen g]
  exact homOfLE_chartToProj 𝒜 ψ g.2 hd (le_nonvanishingOpen_psiSection 𝒜 ψ g) hVW

end Glued

/-! ### The graded map pulled back along a homomorphism of graded rings -/

section Comap

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (φ : 𝒜 →+*ᵍ ℬ)
  {Y : Scheme.{u}} {L : Y.Modules} [DCAG.Ample.IsInvertibleModule Y L] {d : ℕ}
  (ψ : VeroneseSections ℬ d L)

/-- The graded map `ψ ∘ φ : A^{(d)} → Γ_*(Y, L)`, for a graded ring map `φ : A → B` and a graded map
`ψ : B^{(d)} → Γ_*(Y, L)`. -/
def comapVeronese : VeroneseSections 𝒜 d L where
  toFun n := (ψ.toFun n).comp (φ.gradedAddHom (n * d))
  map_mul n m a b ab hab := by
    refine ψ.map_mul n m (φ.gradedAddHom (n * d) a) (φ.gradedAddHom (m * d) b)
      (φ.gradedAddHom ((n + m) * d) ab) ?_
    change φ (ab : A) = φ (a : A) * φ (b : A)
    rw [hab, map_mul]

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- The value of `ψ ∘ φ` at `a` is `ψ(φ a)`. -/
theorem comapVeronese_toFun (n : ℕ) (a : 𝒜 (n * d)) :
    (comapVeronese φ ψ).toFun n a = ψ.toFun n ⟨φ (a : A), map_mem φ a.2⟩ := rfl

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- The section `(ψ ∘ φ)(f)ⁿ` is `ψ(φ f)ⁿ`. -/
theorem comapVeronese_pow {f : A} (hf : f ∈ 𝒜 d) (n : ℕ) :
    (comapVeronese φ ψ).pow hf n = ψ.pow (map_mem φ hf) n := by
  rw [VeroneseSections.pow, comapVeronese_toFun]
  exact ψ.toFun_eq_pow (map_mem φ hf) n _ (map_pow φ f n)

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- The global section of `L` attached by `ψ ∘ φ` to `f` is the one attached by `ψ` to `φ f`. -/
theorem psiSection_comapVeronese (f : 𝒜 d) :
    psiSection 𝒜 (comapVeronese φ ψ) f = psiSection ℬ ψ ⟨φ (f : A), map_mem φ f.2⟩ :=
  congrArg _ (comapVeronese_pow φ ψ f.2 1)

/-- If the values of `ψ ∘ φ` in degree `d` generate `L`, then so do those of `ψ`. -/
theorem iSup_nonvanishingOpen_psiSection_comapVeronese
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 (comapVeronese φ ψ) f) = ⊤) :
    ⨆ g : ℬ d, nonvanishingOpen Y L (psiSection ℬ ψ g) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← hgen]
  refine iSup_le fun f ↦ le_iSup_of_le ⟨φ (f : A), map_mem φ f.2⟩ (le_of_eq ?_)
  rw [psiSection_comapVeronese φ ψ f]

/-! ### The chart of a homogeneous element is functorial in the graded ring -/

section Chart

variable (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) {V : Y.Opens}
  (hV : V ≤ nonvanishingOpen Y (tensorPow L 1) ((comapVeronese φ ψ).pow hf 1))
  (hV' : V ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow (map_mem φ hf) 1))

include hd hV hV'

/-- The ring map `A_{(f)} ⟶ Γ(V, 𝒪_Y)` of `ψ ∘ φ` is `A_{(f)} ⟶ B_{(φ f)}` followed by the ring map
of `ψ`. -/
theorem lift_comapVeronese :
    ((comapVeronese φ ψ).homogeneousRatios hf hV).lift hd
      = (((ψ.homogeneousRatios (map_mem φ hf) hV').lift hd)).comp
          (HomogeneousLocalization.Away.map φ f) := by
  refine DCAG.ProjGlobalSectionsAppTop.away_ringHom_ext 𝒜 hf fun n x hx ↦ ?_
  have hxm : x ∈ 𝒜 (n * d) := by simpa [smul_eq_mul] using hx
  have hmem : φ x ∈ ℬ (n • d) := map_mem φ hx
  have hfn : (f : A) ^ n ∈ 𝒜 (n * d) := HomogeneousRatios.pow_mem hf n
  have hpn : (φ f : B) ^ n ∈ ℬ (n * d) := HomogeneousRatios.pow_mem (map_mem φ hf) n
  rw [HomogeneousRatios.lift_mk _ hd n x hx ⟨x, hxm⟩ rfl]
  change _ = ((ψ.homogeneousRatios (map_mem φ hf) hV').lift hd)
    (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n x hx))
  rw [HomogeneousLocalization.Away.map_mk,
    HomogeneousRatios.lift_mk _ hd n (φ x) hmem ⟨φ x, map_mem φ hxm⟩ rfl]
  exact ratioOf_psi_congr ψ (map_mem φ hfn) (map_mem φ hxm) hpn (map_mem φ hxm)
    ((comapVeronese φ ψ).le_nonvanishingOpen hf hV n)
    (ψ.le_nonvanishingOpen (map_mem φ hf) hV' n) rfl (map_pow φ f n) rfl

variable (hφ : irrelevant ℬ ≤ (irrelevant 𝒜).map φ)

include hφ

/-- The chart `V ⟶ Proj A` of `f` for `ψ ∘ φ` is the chart `V ⟶ Proj B` of `φ f` for `ψ`, followed
by `Proj(φ)`. -/
theorem chartToProj_comapVeronese :
    ((comapVeronese φ ψ).homogeneousRatios hf hV).chartToProj hd
      = (ψ.homogeneousRatios (map_mem φ hf) hV').chartToProj hd
          ≫ AlgebraicGeometry.Proj.map φ hφ := by
  simp only [HomogeneousRatios.chartToProj, HomogeneousRatios.toSpecAway, Category.assoc,
    lift_comapVeronese φ ψ hd hf hV hV', CommRingCat.ofHom_comp, Spec.map_comp]
  rw [AlgebraicGeometry.Proj.awayι_comp_map]

end Chart

/-! ### The classifying morphism is functorial in the graded ring -/

/-- On the nonvanishing open of `ψ(φ f)`, the morphism `Y ⟶ Proj B` of `ψ` followed by `Proj(φ)` is
the morphism `Y ⟶ Proj A` of `ψ ∘ φ`. -/
private theorem ι_toProj_classifyingHom_comp_projMap
    (hφ : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) (hd : 0 < d)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 (comapVeronese φ ψ) f) = ⊤)
    (f : 𝒜 d) :
    (nonvanishingOpen Y L (psiSection 𝒜 (comapVeronese φ ψ) f)).ι
        ≫ toProj ℬ (classifyingHom ℬ hd ψ
            (iSup_nonvanishingOpen_psiSection_comapVeronese φ ψ hgen))
          ≫ AlgebraicGeometry.Proj.map φ hφ
      = (nonvanishingOpen Y L (psiSection 𝒜 (comapVeronese φ ψ) f)).ι
          ≫ toProj 𝒜 (classifyingHom 𝒜 hd (comapVeronese φ ψ) hgen) := by
  have hVψ : nonvanishingOpen Y L (psiSection 𝒜 (comapVeronese φ ψ) f)
      ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow (map_mem φ f.2) 1) := by
    rw [← comapVeronese_pow φ ψ f.2 1]
    exact le_nonvanishingOpen_psiSection 𝒜 (comapVeronese φ ψ) f
  have hVW : nonvanishingOpen Y L (psiSection 𝒜 (comapVeronese φ ψ) f)
      ≤ nonvanishingOpen Y L (psiSection ℬ ψ ⟨φ (f : A), map_mem φ f.2⟩) :=
    le_of_eq (congrArg _ (psiSection_comapVeronese φ ψ f))
  rw [← Category.assoc,
    homOfLE_toProj_classifyingHom ℬ hd ψ
      (iSup_nonvanishingOpen_psiSection_comapVeronese φ ψ hgen)
      ⟨φ (f : A), map_mem φ f.2⟩ hVW hVψ,
    ← chartToProj_comapVeronese φ ψ hd f.2
      (le_nonvanishingOpen_psiSection 𝒜 (comapVeronese φ ψ) f) hVψ hφ]
  exact (ι_toProj_classifyingHom 𝒜 hd (comapVeronese φ ψ) hgen f).symm

/-- The morphism `Y ⟶ Proj B` attached to `ψ` by [Stacks, Tag 01N8], followed by `Proj(φ)`, is the
morphism `Y ⟶ Proj A` attached to `ψ ∘ φ`. -/
theorem toProj_classifyingHom_comp_projMap (hφ : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) (hd : 0 < d)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 (comapVeronese φ ψ) f) = ⊤) :
    toProj ℬ (classifyingHom ℬ hd ψ
          (iSup_nonvanishingOpen_psiSection_comapVeronese φ ψ hgen))
        ≫ AlgebraicGeometry.Proj.map φ hφ
      = toProj 𝒜 (classifyingHom 𝒜 hd (comapVeronese φ ψ) hgen) :=
  Scheme.Cover.hom_ext (opensCover 𝒜 hgen) _ _ fun f ↦
    ι_toProj_classifyingHom_comp_projMap φ ψ hφ hd hgen f

end Comap

/-! ### The change of chart -/

section Base

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) {Z V : S.Opens} (h : Z ≤ V)
  (hZ : IsAffineOpen Z) (hV : IsAffineOpen V)
  {Y : Scheme.{u}} {L : Y.Modules} [DCAG.Ample.IsInvertibleModule Y L] {d : ℕ}
  (ψ : VeroneseSections (A.grading Z) d L)

/-- Let `Z ⊆ V` be affine opens of `S` and `𝒜` a quasi-coherent graded algebra on `S`.  The morphism
`Y ⟶ Proj 𝒜(Z)` attached to `ψ` by [Stacks, Tag 01N8], followed by the morphism
`Proj 𝒜(Z) ⟶ Proj 𝒜(V)` of [Stacks, Tag 01NO], is the morphism `Y ⟶ Proj 𝒜(V)` attached to `ψ`
composed with `𝒜(V) → 𝒜(Z)`. -/
theorem toProj_classifyingHom_comp_projInclusionMap (hd : 0 < d)
    (hgen : ⨆ f : A.grading V d,
      nonvanishingOpen Y L (psiSection (A.grading V) (comapVeronese (A.res h) ψ) f) = ⊤) :
    toProj (A.grading Z) (classifyingHom (A.grading Z) hd ψ
          (iSup_nonvanishingOpen_psiSection_comapVeronese (A.res h) ψ hgen))
        ≫ projInclusionMap A Z V h hZ hV
      = toProj (A.grading V)
          (classifyingHom (A.grading V) hd (comapVeronese (A.res h) ψ) hgen) := by
  have hres : irrelevant (A.grading Z) ≤ (irrelevant (A.grading V)).map (A.res h) :=
    RelativeProjGeneral.irrelevant_le_map_res_of_le_opens A.toGradedAlgebra
      (U := ⟨Z, hZ⟩) (V := ⟨V, hV⟩) h
  have hmap : projInclusionMap A Z V h hZ hV = AlgebraicGeometry.Proj.map (A.res h) hres :=
    RelativeProjGeneral.transition_eq_map_of_le_opens A.toGradedAlgebra
      (U := ⟨Z, hZ⟩) (V := ⟨V, hV⟩) h _
  rw [hmap]
  exact toProj_classifyingHom_comp_projMap (A.res h) ψ hres hd hgen

end Base

end DCAG.AlgebraicGeometry.ProjChartGradedClassifying
