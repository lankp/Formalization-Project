/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAffineCohomologyBaseChangeCanonicalIsIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeLinear
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeTranspose

/-!
# The base change map on cohomology over affine bases is an isomorphism

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules
open DCAG.FlatDevissage
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.TensorByBaseModule hiding ringSheaf
open scoped ChangeOfRings

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS)

/-- The map `H^i(X, 𝓕) ⊗_A B ⟶ H^i(X', 𝓕')` takes `s ⊗ h` to `s` times the pullback of `h`. -/
theorem affineCohomologyBaseChangeMap_hom_tmul (hg : IsFlat B S hS D.g.hom)
    (hY : IsAffineSpace B S hS D.Y.1) (hY' : IsAffineSpace B S hS D.Y'.1) (i : ℕ)
    (s : RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS D.Y'.1 D.Y'.2).O).obj)
    (h : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      ↥(D.affineCohomologyOverBase i)) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (D.affineCohomologyBaseChangeMap hg hY hY' i).hom
        (s ⊗ₜ[RingCat.sectionsSubring
            (ringSheaf (smallEtaleRingedSite B S hS D.Y.1 D.Y.2).O).obj,
          globalSectionsRingHomSite B S hS D.g] h) =
      s • (D.affineCohomologyPullbackOverBase hg hY hY' i).hom h :=
  rfl

variable (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
  (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom]

/-- The `A`-linear isomorphism `H^i(X, 𝓕) ⊗_A B ≅ H^i(X', 𝓕')` takes `h ⊗ b` to `b` times the
pullback of `h`. -/
theorem affineCohomologyBaseChangeIso_hom_tmul
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ)
    (h : D.affineCohomologyOverBaseChart V₀ i) (b : baseChartRing B S hS D.Y' V₀') :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom
        (h ⊗ₜ[baseChartRing B S hS D.Y V₀] b) =
      baseChartBaseRingHom B S hS D.Y' (isTerminalOfIsIsoChart B S hS D.Y' V₀') b •
        (D.affineCohomologyPullbackOverBase hg
          (isAffineSpace_of_isIso_chart B S hS D.Y V₀)
          (isAffineSpace_of_isIso_chart B S hS D.Y' V₀') i).hom h := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  have hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
  have hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
  refine Eq.trans ?_ (Eq.trans
    (D.affineCohomologyBaseChangeIso_hom_tmul_mul V₀ V₀' hg hqc hqs i b 1 h) ?_)
  · exact congrArg (fun z : baseChartRing B S hS D.Y' V₀' ↦
      (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom
        (h ⊗ₜ[baseChartRing B S hS D.Y V₀] z)) (mul_one b).symm
  · exact congrArg (fun y : ↥(D.affineCohomologyTarget i) ↦
      baseChartBaseRingHom B S hS D.Y' (isTerminalOfIsIsoChart B S hS D.Y' V₀') b • y)
      ((D.affineCohomologyBaseChangeIso_hom_tmul_one V₀ V₀' hg hqc hqs i h).trans
        (D.affineCohomologyPullbackOverBase_hom_apply hg hY hY' i h).symm)

/-- The base change map, composed with `chartTensorToSource`, is the `A`-linear isomorphism. -/
theorem affineCohomologyBaseChangeMap_chartTensorToSource
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ)
    (z : have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
      ↥((tensorLeftFunctor.{u, u + 1, u} (D.affineCohomologyOverBaseChart V₀ i)).obj
        (D.baseModule V₀ V₀'))) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    (D.affineCohomologyBaseChangeMap hg
          (isAffineSpace_of_isIso_chart B S hS D.Y V₀)
          (isAffineSpace_of_isIso_chart B S hS D.Y' V₀') i).hom
        (D.chartTensorToSource V₀ V₀' i z) =
      (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom z := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  have hY : IsAffineSpace B S hS D.Y.1 := isAffineSpace_of_isIso_chart B S hS D.Y V₀
  have hY' : IsAffineSpace B S hS D.Y'.1 := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
  refine TensorProduct.inductionOn (motive := fun z ↦
    (D.affineCohomologyBaseChangeMap hg hY hY' i).hom (D.chartTensorToSource V₀ V₀' i z) =
      (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom z) z ?_ ?_
  · intro h b
    refine Eq.trans (congrArg (D.affineCohomologyBaseChangeMap hg hY hY' i).hom
      ((D.chartTensorToSource_tmul V₀ V₀' i h b).trans
        (D.smul_affineCohomologySourceUnit i
          (baseChartBaseRingHom B S hS D.Y'
            (isTerminalOfIsIsoChart B S hS D.Y' V₀') b) h))) ?_
    exact (D.affineCohomologyBaseChangeMap_hom_tmul hg hY hY' i _ h).trans
      (D.affineCohomologyBaseChangeIso_hom_tmul V₀ V₀' hg hqc hqs i h b).symm
  · intro z₁ z₂ h₁ h₂
    refine Eq.trans (congrArg (D.affineCohomologyBaseChangeMap hg hY hY' i).hom
      (map_add (D.chartTensorToSource V₀ V₀' i) z₁ z₂)) ?_
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)

/-- Let the bases be affine, `g` flat and `f` quasi-compact and quasi-separated. Then the map
`H^i(X, 𝓕) ⊗_A B ⟶ H^i(X', 𝓕')` is an isomorphism. -/
theorem isIso_affineCohomologyBaseChangeMap
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
    have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
    have := enoughInjectives_modules B S hS D.X.1 D.X.2
    IsIso (D.affineCohomologyBaseChangeMap hg
      (isAffineSpace_of_isIso_chart B S hS D.Y V₀)
      (isAffineSpace_of_isIso_chart B S hS D.Y' V₀') i) := by
  have := hasInjectiveResolutions_modules B S hS D.X.1 D.X.2
  have := hasInjectiveResolutions_modules B S hS D.X'.1 D.X'.2
  have := enoughInjectives_modules B S hS D.X.1 D.X.2
  have hstep := D.affineCohomologyBaseChangeMap_chartTensorToSource V₀ V₀' hg hqc hqs i
  have hsurj := D.chartTensorToSource_surjective V₀ V₀' i
  have hbij : Function.Bijective
      (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom.hom :=
    (ConcreteCategory.isIso_iff_bijective
      (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).hom).mp inferInstance
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨zx, rfl⟩ := hsurj x
    obtain ⟨zy, rfl⟩ := hsurj y
    exact congrArg (D.chartTensorToSource V₀ V₀' i)
      (hbij.injective ((hstep zx).symm.trans (hxy.trans (hstep zy))))
  · intro y
    obtain ⟨z, hz⟩ := hbij.surjective y
    exact ⟨D.chartTensorToSource V₀ V₀' i z, (hstep z).trans hz⟩

end BaseChangeDiagram

end AlgebraicGeometry.Space
