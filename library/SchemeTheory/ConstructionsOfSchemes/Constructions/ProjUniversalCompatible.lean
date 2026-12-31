/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjUniversalCompatible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.UniversalVeroneseSections
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.PullbackUnitSection

/-!
# The universal family on `U_d` is compatible with the identity

Let `A = ⨁ 𝒜 n` be a graded ring, `d ≥ 1` and `U_d ⊆ Proj A` the union of the standard opens `D₊(f)`
with `f` of degree `d`. The universal family is `d`, the module `𝒪_{U_d}(d)` and the graded map that
sends `f` of degree `nd` to the section `f` of `𝒪_{U_d}(d)^{⊗ n}` ([Stacks, Tag 01N9]). It is
compatible with the identity of `U_d`.

## Main results

* `DCAG.AlgebraicGeometry.ProjUniversalCompatible.isCompatible_universalVeroneseSections`

## References

* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open HomogeneousLocalization (Away)
open DCAG.AlgebraicGeometry.CommonDegreeTwist (restrictedTwist restrictedDegreeSection)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjChartCocycleMatch (twistDeg resTop_pullbackSectionHom)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents (universalTwist)
open DCAG.AlgebraicGeometry.ProjDegreeOpenUniversalTriple
open DCAG.AlgebraicGeometry.ProjTwistSections (degreeSection_apply)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen (twist theta thetaNat twistOneIso)
open DCAG.AlgebraicGeometry.ThetaMul (theta_one_eq)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowerTrivialize (resTop)

universe u w

namespace DCAG.AlgebraicGeometry.ProjUniversalCompatible

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮] (d : ℕ)

/-! ### The comparison of the tensor powers in degree one -/

/-- If `α.hom = u ≫ e` and `e ≫ e' = 𝟙`, then `α.inv ≫ u = e'`. -/
private theorem inv_comp_of_hom_eq {C : Type*} [Category C] {X Y Z : C} (α : X ≅ Y) (u : X ⟶ Z)
    (e : Z ⟶ Y) (e' : Y ⟶ Z) (h : α.hom = u ≫ e) (he : e ≫ e' = 𝟙 Z) :
    α.inv ≫ u = e' :=
  calc α.inv ≫ u = α.inv ≫ (u ≫ e) ≫ e' := by rw [Category.assoc, he, Category.comp_id]
    _ = α.inv ≫ α.hom ≫ e' := by rw [h]
    _ = e' := α.inv_hom_id_assoc e'

/-- The comparison `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(nd)` for `n = 1` is the left unitor, up to the
equality `1 * d = d`. -/
private theorem thetaNat_one_hom :
    (thetaNat 𝒮 d 1).hom
      = (unitorPow (universalTwist 𝒮 d)).hom ≫
        eqToHom (congrArg (fun j : ℕ ↦ restrictedTwist 𝒮 (degreeOpen 𝒮 d) (j : ℤ))
          (one_mul d).symm) := by
  rw [show (thetaNat 𝒮 d 1).hom
        = (theta 𝒮 d 1).hom ≫ eqToHom (congrArg (restrictedTwist 𝒮 (degreeOpen 𝒮 d))
            (show (d : ℤ) * (1 : ℕ) = ((1 * d : ℕ) : ℤ) from by push_cast; ring)) from rfl,
    theta_one_eq,
    show (twistOneIso 𝒮 d).hom
        = (unitorPow (universalTwist 𝒮 d)).hom ≫
          eqToHom (congrArg (restrictedTwist 𝒮 (degreeOpen 𝒮 d))
            (show (d : ℤ) = (d : ℤ) * 1 from by ring)) from rfl]
  exact Eq.trans (Category.assoc _ _ _)
    (congrArg (fun z ↦ (unitorPow (universalTwist 𝒮 d)).hom ≫ z) (eqToHom_trans _ _))

/-- The inverse of `𝒪_{U_d}(d)^{⊗ 1} ≅ 𝒪_{U_d}(1 * d)`, followed by the left unitor, is the
identification given by `1 * d = d`. -/
private theorem thetaNat_one_inv_comp :
    (thetaNat 𝒮 d 1).inv ≫ (unitorPow (universalTwist 𝒮 d)).hom
      = eqToHom (congrArg (fun j : ℕ ↦ restrictedTwist 𝒮 (degreeOpen 𝒮 d) (j : ℤ))
          (one_mul d)) :=
  inv_comp_of_hom_eq _ _ _ _ (thetaNat_one_hom 𝒮 d)
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- For `k = d`, the identification `𝒪_{U_d}(k) = 𝒪_{U_d}(d)` carries the section attached to `x` to
the section attached to `x`. -/
private theorem eqToHom_app_restrictedDegreeSection {k : ℕ} (hk : k = d) (x : 𝒮 k)
    (hx : (x : S) ∈ 𝒮 d) :
    Scheme.Modules.Hom.app
        (eqToHom (congrArg (fun j : ℕ ↦ restrictedTwist 𝒮 (degreeOpen 𝒮 d) (j : ℤ)) hk)) ⊤
        (restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) k x)
      = restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) d ⟨(x : S), hx⟩ := by
  subst hk
  simp

/-- The value of a composite on a global section. -/
private theorem val_app_app {X : Scheme.{u}} {M N P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P)
    (s : Γ(M, ⊤)) : ψ.app ⊤ (φ.val.app (op ⊤) s) = Scheme.Modules.Hom.app (φ ≫ ψ) ⊤ s :=
  (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app φ ψ) s).symm

/-- The value of `ψ^d` in degree one at `x`, read in `𝒪_{U_d}(d)`, is the global section of `𝒪(d)`
attached to `x`, pulled back along the identity of `U_d`. -/
theorem unitorPow_hom_app_universalVeroneseSections (x : 𝒮 (1 * d)) (hx : (x : S) ∈ 𝒮 d) :
    (unitorPow (universalTwist 𝒮 d)).hom.app ⊤ ((universalVeroneseSections 𝒮 d).toFun 1 x)
      = pullbackDegreeSection 𝒮 (𝟙 (degreeOpen 𝒮 d).toScheme) ⟨(x : S), hx⟩ := by
  have h : pullbackDegreeSection 𝒮 (𝟙 (degreeOpen 𝒮 d).toScheme) ⟨(x : S), hx⟩
      = restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) d ⟨(x : S), hx⟩ :=
    pullbackDegreeSection_eq_pullbackGlobalSection 𝒮 _ _
  rw [universalVeroneseSections_toFun, h]
  refine Eq.trans ?_ ((congrArg
    (fun φ ↦ Scheme.Modules.Hom.app φ ⊤ (restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) (1 * d) x))
    (thetaNat_one_inv_comp 𝒮 d)).trans
      (eqToHom_app_restrictedDegreeSection 𝒮 d (one_mul d) x hx))
  exact val_app_app (thetaNat 𝒮 d 1).inv (unitorPow (universalTwist 𝒮 d)).hom _

/-! ### The local identity on `Proj 𝒜` and on `U_d` -/

section ProjSide

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- On `D₊(f)`, for `f` of degree `d` and `a` of degree `nd`, the section of `𝒪(nd)` attached to `a`
is `a / fⁿ` times the one attached to `fⁿ`. -/
private theorem resTop_degreeSection_eq_smul_pow {f : S} (hf : f ∈ 𝒮 d) (n : ℕ) (x : S)
    (hx : x ∈ 𝒮 (n • d)) (a : 𝒮 (n * d)) (ha : (a : S) = x) (b : 𝒮 (n * d))
    (hb : (b : S) = f ^ n) :
    resTop (twistDeg 𝒮 (d := n * d)) (degreeSection 𝒮 (n * d) a)
          (AlgebraicGeometry.Proj.basicOpen 𝒮 f)
      = (AlgebraicGeometry.Proj.awayToSection 𝒮 f).hom (Away.mk 𝒮 hf n x hx) •
        resTop (twistDeg 𝒮 (d := n * d)) (degreeSection 𝒮 (n * d) b)
          (AlgebraicGeometry.Proj.basicOpen 𝒮 f) := by
  refine Subtype.ext (funext fun z ↦ ?_)
  have hs : ∀ c : 𝒮 (n * d),
      (resTop (twistDeg 𝒮 (d := n * d)) (degreeSection 𝒮 (n * d) c)
        (AlgebraicGeometry.Proj.basicOpen 𝒮 f)).1 z = Localization.mk (c : S) 1 :=
    fun c ↦ degreeSection_apply 𝒮 (n * d) c _
  have hR : ((AlgebraicGeometry.Proj.awayToSection 𝒮 f).hom (Away.mk 𝒮 hf n x hx) •
        resTop (twistDeg 𝒮 (d := n * d)) (degreeSection 𝒮 (n * d) b)
          (AlgebraicGeometry.Proj.basicOpen 𝒮 f)).1 z =
      HomogeneousLocalization.val
          (((AlgebraicGeometry.Proj.awayToSection 𝒮 f).hom (Away.mk 𝒮 hf n x hx)).1 z) *
        (resTop (twistDeg 𝒮 (d := n * d)) (degreeSection 𝒮 (n * d) b)
          (AlgebraicGeometry.Proj.basicOpen 𝒮 f)).1 z := rfl
  have hval : HomogeneousLocalization.val
      (((AlgebraicGeometry.Proj.awayToSection 𝒮 f).hom (Away.mk 𝒮 hf n x hx)).1 z) =
      Localization.mk x ⟨f ^ n, _⟩ := rfl
  rw [hs a, hR, hval, hs b, Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [ha, hb]; ring))

end ProjSide

/-- The section of `𝒪_{U_d}(k)` attached to `a` of degree `k` is the pullback of the global section
of `𝒪(k)` attached to `a` along `U_d ⟶ Proj A`. -/
theorem restrictedDegreeSection_eq_pullbackSectionHom (k : ℕ) (a : 𝒮 k) :
    restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) k a
      = pullbackSectionHom (degreeOpen 𝒮 d).ι (twistingSheaf 𝒮 (k : ℤ)) ⊤ ⊤ (by simp)
          (degreeSection 𝒮 k a) :=
  (DCAG.PullbackUnitSection.pullbackSectionHom_top_eq (degreeOpen 𝒮 d).ι
    (twistingSheaf 𝒮 (k : ℤ)) (by simp) (degreeSection 𝒮 k a)).symm

/-- On an open `V` of `U_d` that lies in `D₊(f)`, the section of `𝒪_{U_d}(nd)` attached to `a` is
`a / fⁿ` times the one attached to `fⁿ`. -/
private theorem resTop_restrictedDegreeSection_eq_smul {f : S} (hf : f ∈ 𝒮 d) (n : ℕ) (x : S)
    (hx : x ∈ 𝒮 (n • d)) (a : 𝒮 (n * d)) (ha : (a : S) = x) (b : 𝒮 (n * d))
    (hb : (b : S) = f ^ n) {V : (degreeOpen 𝒮 d).toScheme.Opens}
    (hV : V ≤ (degreeOpen 𝒮 d).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮 f) :
    resTop (restrictedTwist 𝒮 (degreeOpen 𝒮 d) ((n * d : ℕ) : ℤ))
        (restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) (n * d) a) V
      = (degreeOpen 𝒮 d).ι.appLE (AlgebraicGeometry.Proj.basicOpen 𝒮 f) V hV
          ((AlgebraicGeometry.Proj.awayToSection 𝒮 f).hom (Away.mk 𝒮 hf n x hx))
        • resTop (restrictedTwist 𝒮 (degreeOpen 𝒮 d) ((n * d : ℕ) : ℤ))
            (restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) (n * d) b) V := by
  have hres : ∀ c : 𝒮 (n * d),
      resTop (restrictedTwist 𝒮 (degreeOpen 𝒮 d) ((n * d : ℕ) : ℤ))
          (restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) (n * d) c) V
        = pullbackSectionHom (degreeOpen 𝒮 d).ι (twistingSheaf 𝒮 ((n * d : ℕ) : ℤ))
            (AlgebraicGeometry.Proj.basicOpen 𝒮 f) V hV
            (resTop (twistDeg 𝒮 (d := n * d)) (degreeSection 𝒮 (n * d) c)
              (AlgebraicGeometry.Proj.basicOpen 𝒮 f)) := fun c ↦
    Eq.trans
      (congrArg (fun z ↦ resTop (restrictedTwist 𝒮 (degreeOpen 𝒮 d) ((n * d : ℕ) : ℤ)) z V)
        (restrictedDegreeSection_eq_pullbackSectionHom 𝒮 d (n * d) c))
      (Eq.trans
        (resTop_pullbackSectionHom (degreeOpen 𝒮 d).ι (twistingSheaf 𝒮 ((n * d : ℕ) : ℤ)) ⊤
          (by simp) (by simp) le_top (degreeSection 𝒮 (n * d) c))
        (pullbackSectionHom_map (degreeOpen 𝒮 d).ι (twistingSheaf 𝒮 ((n * d : ℕ) : ℤ)) ⊤
          (AlgebraicGeometry.Proj.basicOpen 𝒮 f) le_top V hV (by simp)
          (degreeSection 𝒮 (n * d) c)).symm)
  rw [hres a, hres b, resTop_degreeSection_eq_smul_pow 𝒮 d hf n x hx a ha b hb]
  exact pullbackSectionHom_smul _ _ _ _ _ _ _

/-- On an open `V` of `U_d` that lies in `D₊(f)`, `ψ^d(a)` is `a / fⁿ` times `ψ^d(f)ⁿ`. -/
theorem resTop_universalVeroneseSections_eq_smul (f : 𝒮 d)
    (V : (degreeOpen 𝒮 d).toScheme.Opens)
    (hV : V ≤ (degreeOpen 𝒮 d).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮 (f : S))
    (n : ℕ) (y : S) (hy : y ∈ 𝒮 (n • d)) (a : 𝒮 (n * d)) (hay : (a : S) = y) :
    resTop (MonoidalCategory.tensorPow (universalTwist 𝒮 d) n)
        ((universalVeroneseSections 𝒮 d).toFun n a) V
      = (degreeOpen 𝒮 d).ι.appLE (AlgebraicGeometry.Proj.basicOpen 𝒮 (f : S)) V hV
          ((AlgebraicGeometry.Proj.awayToSection 𝒮 (f : S)).hom (Away.mk 𝒮 f.2 n y hy))
        • resTop (MonoidalCategory.tensorPow (universalTwist 𝒮 d) n)
            ((universalVeroneseSections 𝒮 d).pow f.2 n) V := by
  have hfn : ((f : S) ^ n) ∈ 𝒮 (n * d) :=
    DCAG.MorphismToProj.HomogeneousRatios.pow_mem f.2 n
  have hT : ∀ c : 𝒮 (n * d),
      resTop (MonoidalCategory.tensorPow (universalTwist 𝒮 d) n)
          ((universalVeroneseSections 𝒮 d).toFun n c) V
        = (thetaNat 𝒮 d n).inv.app V
            (resTop (restrictedTwist 𝒮 (degreeOpen 𝒮 d) ((n * d : ℕ) : ℤ))
              (restrictedDegreeSection 𝒮 (degreeOpen 𝒮 d) (n * d) c) V) := fun c ↦
    DCAG.TensorPowerTrivialize.resTop_app (thetaNat 𝒮 d n).inv _ V
  rw [hT a,
    show (universalVeroneseSections 𝒮 d).pow f.2 n
        = (universalVeroneseSections 𝒮 d).toFun n ⟨(f : S) ^ n, hfn⟩ from rfl,
    hT ⟨(f : S) ^ n, hfn⟩,
    resTop_restrictedDegreeSection_eq_smul 𝒮 d f.2 n y hy a hay ⟨(f : S) ^ n, hfn⟩ rfl]
  exact Scheme.Modules.Hom.app_smul _ _ _

/-! ### The universal family and the identity -/

/-- The universal family `universalVeroneseSections` is compatible with the identity of `U_d` and
the identity of `𝒪_{U_d}(d)`. -/
theorem isCompatible_universalVeroneseSections :
    IsCompatible (A := S) 𝒮 (universalVeroneseSections 𝒮 d)
      ⟨𝟙 (degreeOpen 𝒮 d).toScheme, Iso.refl _⟩ :=
  ⟨fun x ↦ by
      have hx : (x : S) ∈ 𝒮 d := by simpa using x.2
      rw [twistCast_hom_app_psiPullbackHom 𝒮 (𝟙 (degreeOpen 𝒮 d).toScheme) x hx]
      exact (unitorPow_hom_app_universalVeroneseSections 𝒮 d x hx).symm,
    fun f V hV n y hy a hay ↦
      resTop_universalVeroneseSections_eq_smul 𝒮 d f V hV n y hy a hay⟩

end DCAG.AlgebraicGeometry.ProjUniversalCompatible
