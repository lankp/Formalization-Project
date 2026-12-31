/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/Glue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.ExtremalEpi
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.HomogeneousRescale
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.UnitRescale
public import SchemeTheory.MorphismsOfSchemes.RationalFunctions.Basic

/-!
# The morphism to projective space defined by generating sections

Let `L` be an invertible module on a scheme `X` and `s₀, …, sₙ` global sections whose nonvanishing
loci `X_{sᵢ}` cover `X`. The morphisms `X_{sᵢ} ⟶ ℙⁿ` defined by the ratios `sₖ / sᵢ` glue to a
morphism `φ_{(L, s)} : X ⟶ ℙⁿ` [Stacks, Tag 01NE].

## Main definitions

* `ratioOn`: the ratio `sₖ / sᵢ`, as a function on an open `V` contained in `X_{sᵢ}`.
* `homOn`: the ring homomorphism `ℤ[T₀, …, Tₙ] → Γ(V, 𝒪)`, `Tₖ ↦ sₖ / sᵢ`, for an open `V` contained
  in `X_{sᵢ}`.
* `transitionUnit`: the ratio `sⱼ / sᵢ` as a unit on an open where neither section vanishes.
* `morphismAtUniverse`: the morphism `φ_{(L, s)} : X ⟶ ℙⁿ`, given on `X_{sᵢ}` by the functions
  `s₀/sᵢ, …, sₙ/sᵢ`.

## Main results

* `homOn_eq_transitionUnit_pow_mul`: on homogeneous polynomials of degree `d`, the homomorphisms `Tₖ
  ↦ sₖ / sᵢ` and `Tₖ ↦ sₖ / sⱼ` differ by the factor `(sⱼ / sᵢ) ^ d`.
* `homOfLE_comp_chartMorphism_eq`: on an open where neither `sᵢ` nor `sⱼ` vanishes, the morphisms to
  `ℙⁿ` defined by the ratios `sₖ / sᵢ` and `sₖ / sⱼ` agree.
* `nonvanishingChart_ι_morphismAtUniverse`: on `X_{sᵢ}` the morphism `φ_{(L, s)}` is given by the
  functions `s₀/sᵢ, …, sₙ/sᵢ`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Limits
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.ProjectiveSpaceSections

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L]

/-- The composite of the homomorphism from `ULift ℤ` with a ring homomorphism is the homomorphism
from `ULift ℤ`. -/
theorem baseHom_comp {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) :
    h.comp (baseHom R) = baseHom S := by
  ext x
  simp [baseHom]

section RatioOn

variable {n : ℕ} (s : Fin (n + 1) → L.sections) (i k : Fin (n + 1))

/-- The ratio `sₖ / sᵢ`, as a function on an open `V` contained in `X_{sᵢ}`. -/
noncomputable def ratioOn {V : X.Opens} (hV : V ≤ nonvanishingChart L (s i)) :
    Γ(V.toScheme, ⊤) :=
  V.topIso.inv.hom
    (SheafOfModules.divBySection (X := X.toRingedSpace) L (s i) hV ((s k).eval (op V)))

/-- The ring homomorphism `ℤ[T₀, …, Tₙ] → Γ(V, 𝒪)`, `Tₖ ↦ sₖ / sᵢ`, for an open `V` contained in
`X_{sᵢ}`. -/
noncomputable def homOn {V : X.Opens} (hV : V ≤ nonvanishingChart L (s i)) :
    MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ) →+* Γ(V.toScheme, ⊤) :=
  MvPolynomial.eval₂Hom (baseHom _) (fun m ↦ ratioOn L s i m hV)

/-- The restriction to `V` of the ratio `sₖ / sᵢ` on `X_{sᵢ}` is the ratio on `V`. -/
theorem appTop_homOfLE_chartRatio {V : X.Opens} (hV : V ≤ nonvanishingChart L (s i)) :
    (X.homOfLE hV).appTop.hom (chartRatio L s i k) = ratioOn L s i k hV :=
  (homOfLE_appTop_topIso_inv hV _).trans
    (congrArg V.topIso.inv.hom
      ((SheafOfModules.map_divBySection L (s i) hV le_rfl _).trans
        (congrArg (SheafOfModules.divBySection (X := X.toRingedSpace) L (s i) hV)
          (SheafOfModules.secRestr_sections_eval L (s k) hV))))

/-- The homomorphism `chartHom` followed by restriction to `V` is `homOn`. -/
theorem appTop_homOfLE_comp_chartHom {V : X.Opens} (hV : V ≤ nonvanishingChart L (s i)) :
    (X.homOfLE hV).appTop.hom.comp (chartHom L s i) = homOn L s i hV := by
  rw [chartHom, MvPolynomial.comp_eval₂Hom, baseHom_comp, homOn]
  exact congrArg (MvPolynomial.eval₂Hom (baseHom _))
    (funext fun m ↦ appTop_homOfLE_chartRatio L s i m hV)

end RatioOn

section Overlap

variable {n : ℕ} (s : Fin (n + 1) → L.sections) (i j : Fin (n + 1)) {V : X.Opens}

/-- On an open where neither `sᵢ` nor `sⱼ` vanishes, the ratio `sⱼ / sᵢ` is a unit. -/
theorem isUnit_ratioOn (hVi : V ≤ nonvanishingChart L (s i))
    (hVj : V ≤ nonvanishingChart L (s j)) : IsUnit (ratioOn L s i j hVi) :=
  (SheafOfModules.isUnit_divBySection (X := X.toRingedSpace) L (s i) (s j) hVi hVj).map
    V.topIso.inv.hom

/-- The ratio `sⱼ / sᵢ` as a unit on an open where neither section vanishes. -/
noncomputable def transitionUnit (hVi : V ≤ nonvanishingChart L (s i))
    (hVj : V ≤ nonvanishingChart L (s j)) : Γ(V.toScheme, ⊤)ˣ :=
  (isUnit_ratioOn L s i j hVi hVj).unit

/-- The underlying element of `transitionUnit` is the ratio `sⱼ / sᵢ`. -/
@[simp] theorem transitionUnit_val (hVi : V ≤ nonvanishingChart L (s i))
    (hVj : V ≤ nonvanishingChart L (s j)) :
    (transitionUnit L s i j hVi hVj : Γ(V.toScheme, ⊤)) = ratioOn L s i j hVi :=
  rfl

/-- On an open where neither `sᵢ` nor `sⱼ` vanishes, `sₖ / sᵢ = (sⱼ / sᵢ) · (sₖ / sⱼ)`. -/
theorem ratioOn_eq_transitionUnit_mul (hVi : V ≤ nonvanishingChart L (s i))
    (hVj : V ≤ nonvanishingChart L (s j)) (k : Fin (n + 1)) :
    ratioOn L s i k hVi
      = (transitionUnit L s i j hVi hVj : Γ(V.toScheme, ⊤)) * ratioOn L s j k hVj := by
  rw [transitionUnit_val, ratioOn, ratioOn, ratioOn,
    SheafOfModules.divBySection_trans L (s i) (s j) hVi hVj, map_mul, mul_comm]

/-- On homogeneous polynomials of degree `d`, the homomorphisms `Tₖ ↦ sₖ / sᵢ` and `Tₖ ↦ sₖ / sⱼ`
differ by the factor `(sⱼ / sᵢ) ^ d`. -/
theorem homOn_eq_transitionUnit_pow_mul (hVi : V ≤ nonvanishingChart L (s i))
    (hVj : V ≤ nonvanishingChart L (s j)) (d : ℕ)
    (a : MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ))
    (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) d) :
    homOn L s i hVi a
      = (transitionUnit L s i j hVi hVj : Γ(V.toScheme, ⊤)) ^ d * homOn L s j hVj a := by
  rw [homOn, homOn,
    funext fun m ↦ ratioOn_eq_transitionUnit_mul L s i j hVi hVj m]
  exact ((MvPolynomial.mem_homogeneousSubmodule d a).1 ha).eval₂Hom_const_mul _ _ _

/-- On an open where neither `sᵢ` nor `sⱼ` vanishes, the morphisms to `ℙⁿ` defined by the ratios `sₖ
/ sᵢ` and `sₖ / sⱼ` agree. -/
theorem homOfLE_comp_chartMorphism_eq (hVi : V ≤ nonvanishingChart L (s i))
    (hVj : V ≤ nonvanishingChart L (s j)) :
    X.homOfLE hVi ≫ chartMorphism L s i = X.homOfLE hVj ≫ chartMorphism L s j := by
  have hff' : ∀ (d : ℕ), ∀ a ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) d,
      ((X.homOfLE hVi).appTop.hom.comp (chartHom L s i)) a
        = (transitionUnit L s i j hVi hVj : Γ(V.toScheme, ⊤)) ^ d
          * ((X.homOfLE hVj).appTop.hom.comp (chartHom L s j)) a := by
    intro d a ha
    rw [appTop_homOfLE_comp_chartHom L s i hVi, appTop_homOfLE_comp_chartHom L s j hVj]
    exact homOn_eq_transitionUnit_pow_mul L s i j hVi hVj d a ha
  exact (Proj.comp_fromOfGlobalSections _ (X.homOfLE hVi) (chartHom L s i)
      (map_irrelevant_chartHom_eq_top L s i)
      (Proj.map_irrelevant_comp_appTop_eq_top _ _ _ (map_irrelevant_chartHom_eq_top L s i))).trans
    (((Proj.fromOfGlobalSections_congr_unit _ _ _ (transitionUnit L s i j hVi hVj)
        hff' _ _).symm).trans
      (Proj.comp_fromOfGlobalSections _ (X.homOfLE hVj) (chartHom L s j)
        (map_irrelevant_chartHom_eq_top L s j)
        (Proj.map_irrelevant_comp_appTop_eq_top _ _ _
          (map_irrelevant_chartHom_eq_top L s j))).symm)

end Overlap

section Glue

variable {n : ℕ} (s : Fin (n + 1) → L.sections)
  (hs : (⨆ i, nonvanishingChart L (s i)) = ⊤)

/-- The cover of `X` by the nonvanishing loci of the `sᵢ`. -/
noncomputable def chartCover : X.OpenCover :=
  X.openCoverOfIsOpenCover (fun i ↦ nonvanishingChart L (s i)) hs

/-- The morphisms `X_{sᵢ} ⟶ ℙⁿ` and `X_{sⱼ} ⟶ ℙⁿ` agree on the fibre product over `X`. -/
theorem pullback_fst_comp_chartMorphism (i j : Fin (n + 1)) :
    pullback.fst (nonvanishingChart L (s i)).ι (nonvanishingChart L (s j)).ι
        ≫ chartMorphism L s i
      = pullback.snd (nonvanishingChart L (s i)).ι (nonvanishingChart L (s j)).ι
        ≫ chartMorphism L s j := by
  rw [← cancel_epi (isPullback_opens_inf (nonvanishingChart L (s i))
      (nonvanishingChart L (s j))).isoPullback.hom, ← Category.assoc, ← Category.assoc,
    IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
  exact homOfLE_comp_chartMorphism_eq L s i j inf_le_left inf_le_right

/-- The morphism `φ_{(L, s)} : X ⟶ ℙⁿ`, given on `X_{sᵢ}` by the functions `s₀/sᵢ, …, sₙ/sᵢ`. -/
noncomputable def morphismAtUniverse : X ⟶ projectiveSpaceAtUniverse.{u} n :=
  (chartCover L s hs).glueMorphisms (fun i ↦ chartMorphism L s i)
    fun i j ↦ pullback_fst_comp_chartMorphism L s i j

/-- On `X_{sᵢ}` the morphism `φ_{(L, s)}` is given by the functions `s₀/sᵢ, …, sₙ/sᵢ`. -/
@[simp] theorem nonvanishingChart_ι_morphismAtUniverse (i : Fin (n + 1)) :
    (nonvanishingChart L (s i)).ι ≫ morphismAtUniverse L s hs = chartMorphism L s i :=
  (chartCover L s hs).ι_glueMorphisms _ _ i

end Glue

end DCAG.ProjectiveSpaceSections

end
