/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjUniversal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycleMatch

/-!
# Morphisms to `Proj` from a graded map of section rings

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `X = Proj(A)`, `d > 0`, and let `U_d = ⋃_{f ∈ 𝒜 d} D₊(f) ⊆
X`. Let `Y` be a scheme, `L` an invertible `𝒪_Y`-module and `ψ : A^{(d)} → Γ_*(Y, L)` a graded ring
map whose part of degree `d` generates `L`. There is exactly one pair of a morphism `φ : Y ⟶ U_d`
and an isomorphism `α : φ⁎𝒪_{U_d}(d) ≅ L` that identifies `ψ^d_φ` with `ψ` ([Stacks, Tag 01N8]).

## Main definitions

* `DCAG.AlgebraicGeometry.MorphismToProjUniversal.unitorPow`: The left unitor `L ^⊗ 1 ≅ L`.
* `DCAG.AlgebraicGeometry.MorphismToProjUniversal.psiSection`: The global section `ψ(f)` of `L`, for
  `f` homogeneous of degree `d`.
* `DCAG.AlgebraicGeometry.MorphismToProjUniversal.twistCast`: The isomorphism `φ⁎𝒪_X(k) ≅ φ⁎𝒪_X(d)`
  for an equality `k = d` of natural numbers.
* `DCAG.AlgebraicGeometry.MorphismToProjUniversal.IsCompatible`: a pair `(φ, α)` is compatible with
  `ψ` if `ψ^d_φ` agrees with `ψ` via `α`.

## Main results

* `DCAG.AlgebraicGeometry.MorphismToProjUniversal.existsUnique_pair`: Let `A` be a graded ring, `X =
  Proj(A)`, let `d > 0` and `U_d = ⋃_{f ∈ A_d} D₊(f) ⊆ X`.
* `DCAG.AlgebraicGeometry.MorphismToProjUniversal.preimage_basicOpen_eq`: The inverse image of
  `D₊(f)` under a compatible `φ` is `Y_{ψ(f)}` ([Stacks, Tag 01N8 (a)]).
* `DCAG.AlgebraicGeometry.MorphismToProjUniversal.preimage_basicOpen_eq_nonvanishingOpen`: The
  inverse image of `D₊(f)` under a morphism through `U_d` is the nonvanishing open of the
  pulled-back degree-`d` section of `f` — both inclusions, for an arbitrary morphism and with no
  reference to any chart.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Equation 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjChartCocycle
open DCAG.AlgebraicGeometry.ProjChartCocycleMatch
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.ProjSectionsUnique (Pair pair_eq eq_of_smul_restrict_eq)
open DCAG.MorphismToProj (HomogeneousRatios)
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowerTrivialize (resTop)

universe u w

namespace DCAG.AlgebraicGeometry.MorphismToProjUniversal

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### The first transport: `L ^⊗ 1` and `L` -/

/-- The left unitor `L ^⊗ 1 ≅ L`. -/
def unitorPow {Y : Scheme.{u}} (L : Y.Modules) : MonoidalCategory.tensorPow L 1 ≅ L := λ_ L

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L]

/-- The global section `ψ(f)` of `L`, for `f` homogeneous of degree `d`. -/
def psiSection (ψ : VeroneseSections 𝒜 d L) (f : 𝒜 d) : Γ(L, ⊤) :=
  (unitorPow L).hom.app ⊤ (ψ.pow f.2 1)

/-- The nonvanishing open of `ψ(f)` is the same in `L ^⊗ 1` and in `L`. -/
theorem nonvanishingOpen_psiSection (ψ : VeroneseSections 𝒜 d L) (f : 𝒜 d) :
    nonvanishingOpen Y L (psiSection 𝒜 ψ f)
      = nonvanishingOpen Y (MonoidalCategory.tensorPow L 1) (ψ.pow f.2 1) :=
  Opens.ext (DCAG.Ample.nonvanishingLocus_congr (unitorPow L) _)

/-! ### The second transport: the twist degrees `1 * d` and `d` -/

/-- The isomorphism `φ⁎𝒪_X(k) ≅ φ⁎𝒪_X(d)` for an equality `k = d` of natural numbers. -/
def twistCast (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) {k : ℕ} (hk : k = d) :
    pullbackTwist 𝒜 φ (k : ℤ) ≅ pullbackTwist 𝒜 φ (d : ℤ) :=
  eqToIso (congrArg (fun j : ℕ ↦ pullbackTwist 𝒜 φ (j : ℤ)) hk)

/-- The transport sends the pullback of the section of degree `k` of an element to the pullback of
its section of degree `d`. -/
theorem twistCast_hom_app_degreeSection (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) {k : ℕ}
    (hk : k = d) (x : 𝒜 k) (hx : (x : A) ∈ 𝒜 d) :
    (twistCast 𝒜 φ hk).hom.app ⊤
        (pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 (k : ℤ)) ⊤ ⊤ (by simp)
          (degreeSection 𝒜 k x))
      = pullbackDegreeSection 𝒜 φ ⟨(x : A), hx⟩ := by
  subst hk
  simp [twistCast, pullbackDegreeSection]

/-- The component of `ψ^d_φ` in degree `1` is the pullback of the section of degree `d`, after the
transport along `1 * d = d`. -/
theorem twistCast_hom_app_psiPullbackHom (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (x : 𝒜 (1 * d))
    (hx : (x : A) ∈ 𝒜 d) :
    (twistCast 𝒜 φ (one_mul d)).hom.app ⊤ (psiPullbackHom 𝒜 φ 1 x)
      = pullbackDegreeSection 𝒜 φ ⟨(x : A), hx⟩ :=
  twistCast_hom_app_degreeSection 𝒜 φ (one_mul d) x hx

/-! ### The preimage of a standard open, for an arbitrary morphism through `U_d` -/

/-- On the invertible locus `W_d`, the global section of `𝒪_X(d)` given by a homogeneous element of
degree `d` does not vanish exactly on the standard open of the element ([Stacks, Tag 01MV]). -/
@[ega "II 2.6.3" "(f)"]
theorem mem_nonvanishingLocus_degreeSection_iff {k : ℕ} (hk : k = 1 * d) (f : 𝒜 k)
    {x : ProjectiveSpectrum.top 𝒜}
    (hx : x ∈ DCAG.AlgebraicGeometry.ProjInvertibleLocus.whereInvertible 𝒜 d) :
    x ∈ DCAG.Ample.nonvanishingLocus (X := AlgebraicGeometry.Proj 𝒜)
        (twistingSheaf 𝒜 (k : ℤ)) (degreeSection 𝒜 k f) ↔
      x ∈ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) := by
  subst hk
  exact DCAG.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_degreeSection_iff'
    𝒜 d 1 f hx

/-- The pullback of the section of `f` is `DCAG.NonvanishingPullback.pullbackGlobalSection` of it.
-/
theorem pullbackDegreeSection_eq_pullbackGlobalSection
    (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (f : 𝒜 d) :
    pullbackDegreeSection 𝒜 φ f
      = DCAG.NonvanishingPullback.pullbackGlobalSection (toProj 𝒜 φ)
          (twistingSheaf 𝒜 (d : ℤ)) (degreeSection 𝒜 d f) := by
  change ((Scheme.Modules.pullback (toProj 𝒜 φ)).obj (twistingSheaf 𝒜 (d : ℤ))).presheaf.map
      (eqToHom (show toProj 𝒜 φ ⁻¹ᵁ (⊤ : (AlgebraicGeometry.Proj 𝒜).Opens) = ⊤ from rfl)).op
      (DCAG.NonvanishingPullback.pullbackGlobalSection (toProj 𝒜 φ)
        (twistingSheaf 𝒜 (d : ℤ)) (degreeSection 𝒜 d f)) = _
  exact Functor.map_id_apply _ _ _

/-- The inverse image of `D₊(f)` under a morphism through `U_d` is the nonvanishing open of the
pulled-back degree-`d` section of `f` — both inclusions, for an arbitrary morphism and with no
reference to any chart. -/
theorem preimage_basicOpen_eq_nonvanishingOpen
    (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (f : 𝒜 d) :
    toProj 𝒜 φ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)
      = nonvanishingOpen Y (pullbackTwist 𝒜 φ (d : ℤ)) (pullbackDegreeSection 𝒜 φ f) := by
  refine le_antisymm (le_nonvanishingOpen_pullbackDegreeSection 𝒜 φ f le_rfl) fun y hy ↦ ?_
  rw [DCAG.NonvanishingOpen.mem_nonvanishingOpen,
    pullbackDegreeSection_eq_pullbackGlobalSection] at hy
  refine (mem_nonvanishingLocus_degreeSection_iff 𝒜 (one_mul d).symm f
    (degreeOpen_le_whereInvertible 𝒜 d (mem_degreeOpen_toProj 𝒜 φ y))).mp ?_
  exact (DCAG.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff (toProj 𝒜 φ)
    (twistingSheaf 𝒜 (d : ℤ)) (degreeSection 𝒜 d f) y).mp hy

/-! ### Restricting a chart to a smaller open -/

/-- The chart over `W`, as a morphism to `Proj A`, restricts to the chart over a smaller open. -/
theorem homOfLE_chartToProj (ψ : VeroneseSections 𝒜 d L) {f : A} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    {W W' : Y.Opens} (hW : W ≤ nonvanishingOpen Y (MonoidalCategory.tensorPow L 1) (ψ.pow hf 1))
    (h : W' ≤ W) :
    Y.homOfLE h ≫ (ψ.homogeneousRatios hf hW).chartToProj hd
      = (ψ.homogeneousRatios hf (h.trans hW)).chartToProj hd := by
  rw [HomogeneousRatios.chartToProj, HomogeneousRatios.chartToProj, ← Category.assoc,
    HomogeneousRatios.homOfLE_toSpecAway _ hd h _ (ψ.lift_res hf hW hd h)]

/-! ### Compatibility of a pair with `ψ` -/

/-- `ψ^d_φ` agrees with `ψ` via `α`, for a pair `p = (φ, α)` as in [Stacks, Tag 01N8]:

* `α(ψ^d_φ(x)) = ψ(x)` for `x` in `A_{1 · d}`, up to `twistCast` and `unitorPow`;
* `ψ(a)|_V = φ^♯(a/f^n) · ψ(f)^n|_V` for `f` homogeneous of degree `d`, `a` of degree `nd` and every
  open `V` that `φ` maps into `D₊(f)`. -/
def IsCompatible (ψ : VeroneseSections 𝒜 d L) (p : Pair 𝒜 L d) : Prop :=
  (∀ x : 𝒜 (1 * d),
      p.2.hom.app ⊤ ((twistCast 𝒜 p.1 (one_mul d)).hom.app ⊤ (psiPullbackHom 𝒜 p.1 1 x))
        = (unitorPow L).hom.app ⊤ (ψ.toFun 1 x)) ∧
  (∀ (f : 𝒜 d) (V : Y.Opens)
      (hV : V ≤ toProj 𝒜 p.1 ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
      (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) (a : 𝒜 (n * d)), (a : A) = x →
      resTop (MonoidalCategory.tensorPow L n) (ψ.toFun n a) V
        = (toProj 𝒜 p.1).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)) V hV
            (AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n x hx))
          • resTop (MonoidalCategory.tensorPow L n) (ψ.pow f.2 n) V)

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- A compatible `α` sends the pullback of the section of `f` to `ψ(f)`. -/
theorem app_top_pullbackDegreeSection {ψ : VeroneseSections 𝒜 d L} {p : Pair 𝒜 L d}
    (h : IsCompatible 𝒜 ψ p) (f : 𝒜 d) :
    p.2.hom.app ⊤ (pullbackDegreeSection 𝒜 p.1 f) = psiSection 𝒜 ψ f := by
  have hx : (f : A) ∈ 𝒜 (1 * d) := by simp
  have hcompat := h.1 ⟨(f : A), hx⟩
  rw [twistCast_hom_app_psiPullbackHom 𝒜 p.1 ⟨(f : A), hx⟩ f.2] at hcompat
  rw [hcompat, psiSection]
  exact congrArg _ (ψ.toFun_eq_pow f.2 1 ⟨(f : A), hx⟩ (pow_one _).symm)

/-- The inverse image of `D₊(f)` under a compatible `φ` is `Y_{ψ(f)}` ([Stacks, Tag 01N8 (a)]). -/
theorem preimage_basicOpen_eq {ψ : VeroneseSections 𝒜 d L} {p : Pair 𝒜 L d}
    (h : IsCompatible 𝒜 ψ p) (f : 𝒜 d) :
    toProj 𝒜 p.1 ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)
      = nonvanishingOpen Y L (psiSection 𝒜 ψ f) := by
  rw [preimage_basicOpen_eq_nonvanishingOpen 𝒜 p.1 f,
    ← app_top_pullbackDegreeSection 𝒜 h f]
  exact (Opens.ext (DCAG.Ample.nonvanishingLocus_congr p.2 _)).symm

/-- Two compatible pairs induce the same ring map on the fractions `a/f^n`. -/
theorem appLE_eq {ψ : VeroneseSections 𝒜 d L} {p q : Pair 𝒜 L d}
    (hp : IsCompatible 𝒜 ψ p) (hq : IsCompatible 𝒜 ψ q) (f : 𝒜 d) (n : ℕ) (x : A)
    (hx : x ∈ 𝒜 (n • d)) :
    (toProj 𝒜 p.1).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
        (nonvanishingOpen Y L (psiSection 𝒜 ψ f)) (preimage_basicOpen_eq 𝒜 hp f).ge
        (AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n x hx))
      = (toProj 𝒜 q.1).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
        (nonvanishingOpen Y L (psiSection 𝒜 ψ f)) (preimage_basicOpen_eq 𝒜 hq f).ge
        (AlgebraicGeometry.Proj.awayToSection 𝒜 (f : A) (Away.mk 𝒜 f.2 n x hx)) := by
  have hmem : x ∈ 𝒜 (n * d) := by simpa [smul_eq_mul] using hx
  refine eq_of_smul_restrict_eq (MonoidalCategory.tensorPow L n) (ψ.pow f.2 n)
    ((nonvanishingOpen_psiSection 𝒜 ψ f).le.trans (ψ.le_nonvanishingOpen_pow f.2 n))
    (hp.2 f _ (preimage_basicOpen_eq 𝒜 hp f).ge n x hx ⟨x, hmem⟩ rfl)
    (hq.2 f _ (preimage_basicOpen_eq 𝒜 hq f).ge n x hx ⟨x, hmem⟩ rfl)

/-! ### The tag -/

/-- Let `A` be a graded ring, `X = Proj(A)`, let `d > 0` and `U_d = ⋃_{f ∈ A_d} D₊(f) ⊆ X`. Let `Y`
be a scheme, `L` an invertible `𝒪_Y`-module and `ψ : A^{(d)} → Γ_*(Y, L)` a graded ring map such
that the nonvanishing opens of the sections `ψ(f)`, `f ∈ A_d`, cover `Y`. There is a unique pair of
a morphism `φ : Y ⟶ U_d` and an isomorphism `α : φ⁎𝒪_{U_d}(d) ≅ L` such that `ψ^d_φ` agrees with `ψ`
via `α` ([Stacks, Tag 01N8]). -/
@[stacks 01N8]
theorem existsUnique_pair (hd : 0 < d) (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) :
    ∃! p : Pair 𝒜 L d, IsCompatible 𝒜 ψ p := by
  have hWle : ∀ g : 𝒜 d,
      nonvanishingOpen Y L (psiSection 𝒜 ψ g)
        ≤ nonvanishingOpen Y (MonoidalCategory.tensorPow L 1) (ψ.pow g.2 1) :=
    fun g ↦ (nonvanishingOpen_psiSection 𝒜 ψ g).le
  have hpair : IsCompatible 𝒜 ψ
      ⟨glued 𝒜 ψ hd hWle hgen, alphaGlued 𝒜 ψ hd hWle hgen ≪≫ unitorPow L⟩ := by
    refine ⟨fun x ↦ ?_, fun f V hV n y hy a hay ↦ ?_⟩
    · rw [twistCast_hom_app_psiPullbackHom 𝒜 _ x (by simpa using x.2), Iso.trans_hom,
        Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
        alphaGlued_hom_app_top 𝒜 ψ hd hWle hgen ⟨(x : A), by simpa using x.2⟩]
      exact congrArg _ (ψ.toFun_eq_pow (by simpa using x.2) 1 x (pow_one _).symm).symm
    · have hVle : V ≤ nonvanishingOpen Y (MonoidalCategory.tensorPow L 1) (ψ.pow f.2 1) :=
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
  refine ⟨_, hpair, fun q hq ↦ ?_⟩
  exact pair_eq 𝒜 hd q _ (preimage_basicOpen_eq 𝒜 hq) (preimage_basicOpen_eq 𝒜 hpair)
    (fun f n x hx ↦ appLE_eq 𝒜 hq hpair f n x hx) hgen
    (m := fun ξ g ↦ pullbackDegreeSection 𝒜 ξ g)
    (app_top_pullbackDegreeSection 𝒜 hq) (app_top_pullbackDegreeSection 𝒜 hpair)

end DCAG.AlgebraicGeometry.MorphismToProjUniversal
