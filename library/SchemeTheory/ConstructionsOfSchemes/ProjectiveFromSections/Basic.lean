/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Consumers
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic

/-!
# A morphism to projective space from generating global sections

Let `X` be a scheme, `L` an invertible `𝒪_X`-module and `s₀, …, sₙ` global sections of `L`. On the
locus `X_{sᵢ}` the ratios `sₖ / sᵢ` generate the unit ideal, and on `X_{sᵢ} ∩ X_{sⱼ}` the two
families of ratios differ by the unit `sⱼ / sᵢ`. If the `sᵢ` generate `L`, the morphisms to `ℙⁿ`
they define glue [Stacks, Tag 01NE].

## Main definitions

* `chartRatio`: the ratio `sₖ / sᵢ`, as a global function on the open subscheme `X_{sᵢ}`.
* `chartTransUnit`: the unit `sⱼ / sᵢ` on `X_{sᵢ} ∩ X_{sⱼ}`.

## Main results

* `homOfLE_appTop_topIso_inv`: restriction of global functions of an open subscheme is restriction
  of sections of `𝒪_X`.
* `exists_hom_of_cover`: morphisms to `ℙⁿ_ℤ` given on the opens of a cover by families of functions
  that differ by units on the overlaps glue.
* `span_range_chartRatio`: the ratios `sₖ / sᵢ` generate the unit ideal of `Γ(X_{sᵢ}, 𝒪)`.
* `chartRatio_agree`: on `X_{sᵢ} ∩ X_{sⱼ}`, the ratio `sₖ / sᵢ` is `(sⱼ / sᵢ) · (sₖ / sⱼ)`.
* `exists_hom_projectiveSpaceAtUniverse`: if the opens `X_{sᵢ}` cover `X`, there is a morphism `X ⟶
  ℙⁿ_ℤ` given on `X_{sᵢ}` by the ratios `sₖ / sᵢ`.
* `exists_hom_projectiveSpaceAtUniverse_of_generatesStalks`: if the germs of the `sᵢ` generate every
  stalk of `L`, there is a morphism `X ⟶ ℙⁿ_ℤ` given on `X_{sᵢ}` by the ratios `sₖ / sᵢ`.
* `exists_hom_projectiveSpaceOver_of_generatesStalks`: if the germs of the `sᵢ` generate every stalk
  of `L`, every morphism `f : X ⟶ S` lifts to a morphism `X ⟶ ℙⁿ_S` over `S` given on `X_{sᵢ}` by
  the ratios `sₖ / sᵢ`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.ModuleSectionExtension (resR)

universe u

namespace DCAG.ProjectiveFromSections

variable {X : Scheme.{u}}

/-- The restriction to `U` of the function on `V` given by a section `a` is the function given by
the restriction of `a`. -/
theorem homOfLE_appTop_topIso_inv {U V : X.Opens} (h : U ≤ V) (a : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv a) = U.topIso.inv (resR h a) :=
  CategoryTheory.ConcreteCategory.congr_hom
    (DCAG.SectionsToProjectiveSpace.topIso_inv_homOfLE_appTop h) a

/-! ### Glueing morphisms to projective space -/

section Glue

open DCAG.SectionsToProjectiveSpace DCAG.ProjGlobalSectionsAppTop

/-- Two families of sections that differ by a unit on `U ⊓ V` define the same morphism to `ℙⁿ_ℤ`
there. -/
private theorem homOfLE_comp_eq_of_unit_mul {n : ℕ} {U V : X.Opens}
    {s : Fin (n + 1) → Γ(U.toScheme, ⊤)} {t : Fin (n + 1) → Γ(V.toScheme, ⊤)}
    (hs : Ideal.span (Set.range s) = ⊤) (ht : Ideal.span (Set.range t) = ⊤)
    (u : Γ((U ⊓ V : X.Opens).toScheme, ⊤)ˣ)
    (hu : ∀ k, resOfLE (inf_le_left : U ⊓ V ≤ U) (s k) =
      (u : Γ((U ⊓ V : X.Opens).toScheme, ⊤)) * resOfLE (inf_le_right : U ⊓ V ≤ V) (t k)) :
    X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ toProjectiveSpaceAtUniverse s hs =
      X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ toProjectiveSpaceAtUniverse t ht := by
  have ht' := span_range_comp (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).appTop.hom t ht
  rw [comp_toProjectiveSpaceAtUniverse _ s hs (span_range_comp _ _ hs),
    comp_toProjectiveSpaceAtUniverse _ t ht ht']
  exact (toProjectiveSpaceAtUniverse_congr (funext hu) _
    (by rw [span_range_unit_smul]; exact ht')).trans
      (toProjectiveSpaceAtUniverse_unit_mul u _ ht' _)

/-- Let the opens `U i` cover `X`, let `t i` be a family of sections of `𝒪_X` over `U i` that
generates the unit ideal, and let two of these families differ by a unit on each overlap. The
morphisms of the `t i` glue to a morphism `X ⟶ ℙⁿ_ℤ`. -/
theorem exists_hom_of_cover {n : ℕ} (U : Fin (n + 1) → X.Opens) (hU : IsOpenCover U)
    (t : ∀ i, Fin (n + 1) → Γ((U i).toScheme, ⊤))
    (ht : ∀ i, Ideal.span (Set.range (t i)) = ⊤)
    (hagree : ∀ i j, ∃ u : Γ((U i ⊓ U j : X.Opens).toScheme, ⊤)ˣ, ∀ k,
      resOfLE (inf_le_left : U i ⊓ U j ≤ U i) (t i k) =
        (u : Γ((U i ⊓ U j : X.Opens).toScheme, ⊤)) *
          resOfLE (inf_le_right : U i ⊓ U j ≤ U j) (t j k)) :
    ∃ g : X ⟶ projectiveSpaceAtUniverse.{u} n,
      ∀ i, (U i).ι ≫ g = toProjectiveSpaceAtUniverse (t i) (ht i) := by
  refine ⟨(X.openCoverOfIsOpenCover U hU).glueMorphisms
    (fun i ↦ toProjectiveSpaceAtUniverse (t i) (ht i)) fun i j ↦ ?_,
    fun i ↦ (X.openCoverOfIsOpenCover U hU).ι_glueMorphisms _ _ i⟩
  change pullback.fst (U i).ι (U j).ι ≫ toProjectiveSpaceAtUniverse (t i) (ht i) =
    pullback.snd (U i).ι (U j).ι ≫ toProjectiveSpaceAtUniverse (t j) (ht j)
  rw [← cancel_epi (isPullback_opens_inf (U i) (U j)).isoPullback.hom, ← Category.assoc,
    ← Category.assoc, (isPullback_opens_inf (U i) (U j)).isoPullback_hom_fst,
    (isPullback_opens_inf (U i) (U j)).isoPullback_hom_snd]
  obtain ⟨u, hu⟩ := hagree i j
  exact homOfLE_comp_eq_of_unit_mul (ht i) (ht j) u hu

end Glue

/-! ### The chart families -/

variable {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L] {n : ℕ}

/-- The ratio `sₖ / sᵢ`, as a global function on the open subscheme `X_{sᵢ}`. -/
def chartRatio (s : Fin (n + 1) → Γ(L, ⊤)) (i k : Fin (n + 1)) :
    Γ((nvCover s i).toScheme, ⊤) :=
  (nvCover s i).topIso.inv (ratio s i k)

/-- On `X_{sᵢ}` the ratio `sᵢ / sᵢ` is `1`. -/
@[simp] theorem chartRatio_self (s : Fin (n + 1) → Γ(L, ⊤)) (i : Fin (n + 1)) :
    chartRatio s i i = 1 := by
  rw [chartRatio, ratio_self]; exact map_one _

/-- The ratios `sₖ / sᵢ` generate the unit ideal of `Γ(X_{sᵢ}, 𝒪)`. -/
theorem span_range_chartRatio (s : Fin (n + 1) → Γ(L, ⊤)) (i : Fin (n + 1)) :
    Ideal.span (Set.range (chartRatio s i)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← chartRatio_self s i]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The unit `sⱼ / sᵢ` on `X_{sᵢ} ∩ X_{sⱼ}`. -/
def chartTransUnit (s : Fin (n + 1) → Γ(L, ⊤)) (i j : Fin (n + 1)) :
    Γ((nvCover s i ⊓ nvCover s j : X.Opens).toScheme, ⊤)ˣ where
  val := (nvCover s i ⊓ nvCover s j : X.Opens).topIso.inv
    (resR (inf_le_left : nvCover s i ⊓ nvCover s j ≤ nvCover s i) (ratio s i j))
  inv := (nvCover s i ⊓ nvCover s j : X.Opens).topIso.inv
    (resR (inf_le_right : nvCover s i ⊓ nvCover s j ≤ nvCover s j) (ratio s j i))
  val_inv := by
    rw [← map_mul, resO_ratio_mul_resO_ratio]; exact map_one _
  inv_val := by
    rw [← map_mul, mul_comm, resO_ratio_mul_resO_ratio]; exact map_one _

/-- The unit `chartTransUnit s i j` is the restriction of the ratio `sⱼ / sᵢ`. -/
@[simp] theorem chartTransUnit_val (s : Fin (n + 1) → Γ(L, ⊤)) (i j : Fin (n + 1)) :
    (chartTransUnit s i j : Γ((nvCover s i ⊓ nvCover s j : X.Opens).toScheme, ⊤)) =
      (nvCover s i ⊓ nvCover s j : X.Opens).topIso.inv
        (resR (inf_le_left : nvCover s i ⊓ nvCover s j ≤ nvCover s i) (ratio s i j)) := rfl

/-- On `X_{sᵢ} ∩ X_{sⱼ}`, the ratio `sₖ / sᵢ` is `(sⱼ / sᵢ) · (sₖ / sⱼ)`. -/
theorem chartRatio_agree (s : Fin (n + 1) → Γ(L, ⊤)) (i j : Fin (n + 1)) (k : Fin (n + 1)) :
    DCAG.SectionsToProjectiveSpace.resOfLE
        (inf_le_left : nvCover s i ⊓ nvCover s j ≤ nvCover s i) (chartRatio s i k) =
      (chartTransUnit s i j : Γ((nvCover s i ⊓ nvCover s j : X.Opens).toScheme, ⊤)) *
        DCAG.SectionsToProjectiveSpace.resOfLE
          (inf_le_right : nvCover s i ⊓ nvCover s j ≤ nvCover s j) (chartRatio s j k) := by
  simp only [DCAG.SectionsToProjectiveSpace.resOfLE, chartRatio, chartTransUnit_val,
    homOfLE_appTop_topIso_inv]
  rw [← map_mul, ← ratio_cocycle s inf_le_left inf_le_right k]

/-! ### The morphism to projective space -/

/-- If the opens `X_{sᵢ}` cover `X`, there is a morphism `X ⟶ ℙⁿ_ℤ` given on `X_{sᵢ}` by the ratios
`sₖ / sᵢ`. -/
theorem exists_hom_projectiveSpaceAtUniverse (s : Fin (n + 1) → Γ(L, ⊤))
    (hs : IsOpenCover (nvCover s)) :
    ∃ g : X ⟶ projectiveSpaceAtUniverse.{u} n, ∀ i,
      (nvCover s i).ι ≫ g =
        DCAG.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse (chartRatio s i)
          (span_range_chartRatio s i) :=
  exists_hom_of_cover (nvCover s) hs (chartRatio s) (span_range_chartRatio s)
    fun i j ↦ ⟨chartTransUnit s i j, chartRatio_agree s i j⟩

/-- If the germs of the `sᵢ` generate every stalk of `L`, there is a morphism `X ⟶ ℙⁿ_ℤ` given on
`X_{sᵢ}` by the ratios `sₖ / sᵢ`. -/
theorem exists_hom_projectiveSpaceAtUniverse_of_generatesStalks
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) :
    ∃ g : X ⟶ projectiveSpaceAtUniverse.{u} n, ∀ i,
      (nvCover s i).ι ≫ g =
        DCAG.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse (chartRatio s i)
          (span_range_chartRatio s i) :=
  exists_hom_projectiveSpaceAtUniverse s (isOpenCover_nvCover_of_generatesStalks s hs)

/-- If the germs of the `sᵢ` generate every stalk of `L`, every morphism `f : X ⟶ S` lifts to a
morphism `X ⟶ ℙⁿ_S` over `S` given on `X_{sᵢ}` by the ratios `sₖ / sᵢ`. -/
theorem exists_hom_projectiveSpaceOver_of_generatesStalks
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) {S : Scheme.{u}} (f : X ⟶ S) :
    ∃ p : X ⟶ projectiveSpaceOver n S,
      p ≫ pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f ∧
      ∀ i, (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
        DCAG.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse (chartRatio s i)
          (span_range_chartRatio s i) := by
  obtain ⟨g, hg⟩ := exists_hom_projectiveSpaceAtUniverse_of_generatesStalks s hs
  refine ⟨DCAG.AmpleProjectiveImmersion.liftOver f g,
    DCAG.AmpleProjectiveImmersion.liftOver_fst f g, fun i ↦ ?_⟩
  rw [DCAG.AmpleProjectiveImmersion.liftOver_snd f g]
  exact hg i

end DCAG.ProjectiveFromSections

end
