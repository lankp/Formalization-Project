/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartAlphaInstance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartAlphaGluing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartGluing
public import SchemeTheory.PropertiesOfSchemes.AmpleProjOpenImmersion

/-!
# The isomorphism of the pulled back twist with the invertible module

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `X = Proj(A)`, `d > 0`, and let `U_d = ⋃_{f ∈ 𝒜 d} D₊(f) ⊆
X`. Let `Y` be a scheme, `L` an invertible `𝒪_Y`-module, `ψ : A^{(d)} → Γ_*(Y, L)` a graded map and
`φ : Y ⟶ U_d` the morphism glued from the charts of `ψ`. Then `φ⁎𝒪_{U_d}(d)` is invertible, and
there is an isomorphism `α : φ⁎𝒪_{U_d}(d) ≅ L` that sends the pullback of the section of `f ∈ 𝒜 d`
to `ψ(f)` ([Stacks, Tag 01N8]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.pullbackDegreeSection`: `m f`: the pullback along
  `φ : Y ⟶ U_d` of the global section of `𝒪_X(d)` given by a homogeneous element `f` of degree `d`.
* `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.alpha`: The isomorphism `α : φ⁎𝒪_{U_d}(d) ≅ L^{⊗
  1}` of [Stacks, Tag 01N8], glued from division by `m f` and multiplication by `ψ(f)`. The
  hypothesis `hmatch` states that the sections `m f` and `ψ(f)` have the same transition functions.

## Main results

* `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.isInvertibleModule_pullbackTwist`: `φ⁎𝒪_{U_d}(d)`
  is an invertible `𝒪_Y`-module. For `φ = 𝟙` this is the module of the universal family of [Stacks,
  Tag 01N9].
* `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.le_nonvanishingOpen_pullbackDegreeSection`: If `φ`
  maps an open `W` of `Y` into the standard open `D₊(f)`, then the section `m f` does not vanish on
  `W`.
* `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.alpha_hom_app_top`: `α` sends the pullback of the
  section of `f` to `ψ(f)`, for every `f ∈ 𝒜 d`.
* `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.mem_nonvanishingLocus_pullbackSectionHom`: The
  pullback of a global section does not vanish at the points over those at which the section does
  not vanish ([Stacks, Tag 0H78]).
* `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.mem_nonvanishingLocus_degreeSection`: On the
  invertible locus `W_d`, the global section of `𝒪_X(d)` given by a homogeneous `f` of degree `d`
  does not vanish at any point of `D₊(f)` ([Stacks, Tag 01MV]).

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Equation 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.ProjChartAlphaInstance

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### The nonvanishing locus of a pulled back section -/

/-- The pullback of a global section does not vanish at the points over those at which the section
does not vanish ([Stacks, Tag 0H78]). -/
theorem mem_nonvanishingLocus_pullbackSectionHom {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤) (s : Γ(M, ⊤)) {y : Y}
    (hy : f.base y ∈ DCAG.Ample.nonvanishingLocus M s) :
    y ∈ DCAG.Ample.nonvanishingLocus ((Scheme.Modules.pullback f).obj M)
      (pullbackSectionHom f M ⊤ ⊤ h s) := by
  have hsec : pullbackSectionHom f M ⊤ ⊤ h s =
      DCAG.NonvanishingPullback.pullbackGlobalSection f M s := by
    change ((Scheme.Modules.pullback f).obj M).presheaf.map
        (eqToHom (show f ⁻¹ᵁ (⊤ : X.Opens) = ⊤ from rfl)).op
        (DCAG.NonvanishingPullback.pullbackGlobalSection f M s) = _
    exact Functor.map_id_apply _ _ _
  rw [hsec]
  exact (DCAG.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff f M s y).mpr hy

section Proj

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### The nonvanishing locus of a section of degree `d` -/

/-- On the invertible locus `W_d`, the global section of `𝒪_X(d)` given by a homogeneous `f` of
degree `d` does not vanish at any point of `D₊(f)` ([Stacks, Tag 01MV]). -/
theorem mem_nonvanishingLocus_degreeSection {d k : ℕ} (hk : k = 1 * d) (f : 𝒜 k)
    {x : ProjectiveSpectrum.top 𝒜}
    (hx : x ∈ DCAG.AlgebraicGeometry.ProjInvertibleLocus.whereInvertible 𝒜 d)
    (hf : x ∈ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) :
    x ∈ DCAG.Ample.nonvanishingLocus (X := AlgebraicGeometry.Proj 𝒜)
      (twistingSheaf 𝒜 (k : ℤ)) (degreeSection 𝒜 k f) := by
  subst hk
  exact (DCAG.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_degreeSection_iff'
    𝒜 d 1 f hx).mpr hf

/-! ### Invertibility of the pulled-back twist -/

variable {Y : Scheme.{u}} {d : ℕ}

/-- `𝒪_{U_d}(d)` is an invertible `𝒪_{U_d}`-module ([Stacks, Tag 01MU]). See also [EGA, II 2.6.1].
-/
instance isInvertibleModule_restrict_twistingSheaf_degreeOpen :
    DCAG.Ample.IsInvertibleModule (degreeOpen 𝒜 d).toScheme
      ((Scheme.Modules.pullback (degreeOpen 𝒜 d).ι).obj (twistingSheaf 𝒜 (d : ℤ))) := by
  have h := isInvertible_pullback_twistingSheaf_degreeOpen 𝒜 d 1
  rwa [mul_one] at h

/-- `φ⁎𝒪_{U_d}(d)` is an invertible `𝒪_Y`-module. For `φ = 𝟙` this is the module of the universal
family of [Stacks, Tag 01N9]. -/
@[stacks 01N9 "the universal family (d, 𝒪_{U_d}(d), ψ^d): 𝒪_{U_d}(d) is an invertible \
𝒪_{U_d}-module"]
instance isInvertibleModule_pullbackTwist (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) :
    DCAG.Ample.IsInvertibleModule Y (pullbackTwist 𝒜 φ (d : ℤ)) :=
  letI : DCAG.Ample.IsInvertibleModule Y
      ((Scheme.Modules.pullback (degreeOpen 𝒜 d).ι ⋙ Scheme.Modules.pullback φ).obj
        (twistingSheaf 𝒜 (d : ℤ))) :=
    DCAG.InvertiblePullback.isInvertibleModule_pullback φ _
  DCAG.AlgebraicGeometry.ProjAmpleTwist.isInvertibleModule_of_iso
    ((Scheme.Modules.pullbackComp φ (degreeOpen 𝒜 d).ι).app (twistingSheaf 𝒜 (d : ℤ)))

/-! ### The pulled-back degree-`d` sections -/

/-- `m f`: the pullback along `φ : Y ⟶ U_d` of the global section of `𝒪_X(d)` given by a homogeneous
element `f` of degree `d`. -/
def pullbackDegreeSection (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (f : 𝒜 d) :
    Γ(pullbackTwist 𝒜 φ (d : ℤ), ⊤) :=
  pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 (d : ℤ)) ⊤ ⊤ (by simp)
    (degreeSection 𝒜 d f)

/-- A morphism through `U_d` lands in `U_d`. -/
theorem mem_degreeOpen_toProj (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (y : Y) :
    (toProj 𝒜 φ).base y ∈ degreeOpen 𝒜 d :=
  (Scheme.Opens.range_ι (U := degreeOpen 𝒜 d)).le ⟨φ.base y, rfl⟩

/-- If `φ` maps an open `W` of `Y` into the standard open `D₊(f)`, then the section `m f` does not
vanish on `W`. -/
theorem le_nonvanishingOpen_pullbackDegreeSection (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (f : 𝒜 d)
    {W : Y.Opens} (hW : W ≤ toProj 𝒜 φ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) :
    W ≤ nonvanishingOpen Y (pullbackTwist 𝒜 φ (d : ℤ)) (pullbackDegreeSection 𝒜 φ f) := by
  intro y hy
  refine mem_nonvanishingLocus_pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 (d : ℤ)) _
    (degreeSection 𝒜 d f) ?_
  exact mem_nonvanishingLocus_degreeSection 𝒜 (one_mul d).symm f
    (degreeOpen_le_whereInvertible 𝒜 d (mem_degreeOpen_toProj 𝒜 φ y)) (hW hy)

end Proj

/-! ### The isomorphism `α` -/

section Alpha

open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjChartAlpha

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L]

/-- For `φ` glued from the charts of `ψ`, the section `m f` does not vanish on `W f`. -/
theorem le_nonvanishingOpen_pullbackDegreeSection_of_glue (hd : 0 < d)
    (ψ : VeroneseSections 𝒜 d L) {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {W : 𝒜 d → Y.Opens}
    (hWle : ∀ g : 𝒜 d, W g ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1))
    (hcover : ⨆ g : 𝒜 d, W g = ⊤)
    (hglue : ∀ g : 𝒜 d, (W g).ι ≫ φ = ψ.toDegreeOpen g.2 (hWle g) hd) (f : 𝒜 d) :
    W f ≤ nonvanishingOpen Y (pullbackTwist 𝒜 φ (d : ℤ)) (pullbackDegreeSection 𝒜 φ f) :=
  le_nonvanishingOpen_pullbackDegreeSection 𝒜 φ f
    ((hWle f).trans
      (DCAG.AlgebraicGeometry.ProjChartGluing.preimage_basicOpen_eq_nonvanishingOpen 𝒜 hd ψ
        hWle hcover hglue f).ge)

/-- The isomorphism `α : φ⁎𝒪_{U_d}(d) ≅ L^{⊗ 1}` of [Stacks, Tag 01N8], glued from division by `m f`
and multiplication by `ψ(f)`. The hypothesis `hmatch` states that the sections `m f` and `ψ(f)` have
the same transition functions. -/
def alpha (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {W : 𝒜 d → Y.Opens}
    (hWle : ∀ g : 𝒜 d, W g ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1))
    (hcover : ⨆ g : 𝒜 d, W g = ⊤)
    (hglue : ∀ g : 𝒜 d, (W g).ι ≫ φ = ψ.toDegreeOpen g.2 (hWle g) hd)
    (hmatch : Matching (pullbackDegreeSection 𝒜 φ) (fun g : 𝒜 d ↦ ψ.pow g.2 1) W) :
    pullbackTwist 𝒜 φ (d : ℤ) ≅ tensorPow L 1 :=
  glueIso (pullbackDegreeSection 𝒜 φ) (fun g : 𝒜 d ↦ ψ.pow g.2 1) W
    (le_nonvanishingOpen_pullbackDegreeSection_of_glue 𝒜 hd ψ hWle hcover hglue) hWle hcover
    hmatch

/-- `α` sends the pullback of the section of `f` to `ψ(f)`, for every `f ∈ 𝒜 d`. -/
theorem alpha_hom_app_top (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {W : 𝒜 d → Y.Opens}
    (hWle : ∀ g : 𝒜 d, W g ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1))
    (hcover : ⨆ g : 𝒜 d, W g = ⊤)
    (hglue : ∀ g : 𝒜 d, (W g).ι ≫ φ = ψ.toDegreeOpen g.2 (hWle g) hd)
    (hmatch : Matching (pullbackDegreeSection 𝒜 φ) (fun g : 𝒜 d ↦ ψ.pow g.2 1) W) (f : 𝒜 d) :
    (alpha 𝒜 hd ψ hWle hcover hglue hmatch).hom.app ⊤ (pullbackDegreeSection 𝒜 φ f) =
      ψ.pow f.2 1 :=
  glueIso_hom_app_top (pullbackDegreeSection 𝒜 φ) (fun g : 𝒜 d ↦ ψ.pow g.2 1) W
    (le_nonvanishingOpen_pullbackDegreeSection_of_glue 𝒜 hd ψ hWle hcover hglue) hWle hcover
    hmatch f

end Alpha

end DCAG.AlgebraicGeometry.ProjChartAlphaInstance
