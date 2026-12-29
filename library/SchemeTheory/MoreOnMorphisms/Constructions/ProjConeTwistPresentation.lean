/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjConeTwistPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Data.DFinsupp.BigOperators
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import SchemeTheory.Divisors.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# The twist algebras of a homogeneous spectrum and the direct images of its cone

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a nonnegatively graded ring and `P = Proj A`. The twisting sheaves
`𝒪_P(m)` all have the same underlying module, the regular module `A`, so a local section of
`𝒪_P(m)` is a function into the localizations `A_x` that is locally a fraction `a / s` with `a`
and `s` homogeneous and `deg a - deg s = m`. Multiplying such fractions adds the degrees, which
makes the family `m ↦ 𝒪_P(m)` a sheaf of `ℤ`-graded `𝒪_P`-algebras

  `⨁_{m ∈ ℤ} 𝒪_P(m)`,

and its nonnegative part a second one,

  `⨁_{m ≥ 0} 𝒪_P(m)`,

whose pieces in negative degrees vanish. These are the two algebras that present the cone
`L = Proj(⨁_{d ≥ 0} A_{≥ d})` and its punctured part `U ⊆ L` as relative spectra over `P`:
`L = Spec_P(⨁_{m ≥ 0} 𝒪_P(m))` and `U = Spec_P(⨁_{m ∈ ℤ} 𝒪_P(m))`.

We construct the two graded algebras and the inclusion of the first in the second, and on the
geometric side the two direct-image algebras `π_* 𝒪_L` and `(π|_U)_* 𝒪_U` over `P` together with
the restriction morphism between them.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjConeTwist.twistMul`: multiplication
  `𝒪_P(i) × 𝒪_P(j) → 𝒪_P(i + j)` of local sections of twisting sheaves.

## Main results

* `DCAG.AlgebraicGeometry.ProjConeTwist.mul_mem_moduleSections`: the product of a local
  fraction of degree `i` and one of degree `j` is a local fraction of degree `i + j`.

## References

* [Stacks Project, Tag 0EKG](https://stacks.math.columbia.edu/tag/0EKG)
* [Stacks Project, Tag 062R](https://stacks.math.columbia.edu/tag/062R)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ZeroObject
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjConeTwist

universe u v w

section Twist

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The action of `ℕ` on `ℤ` by addition of the cast. -/
local instance instVAddNatInt : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

/-! ### Homogeneous degrees in a shifted grading -/

omit [GradedRing 𝒜] in
/-- A homogeneous element of degree `d` lies in degree `e` of the grading shifted by `t`, as
soon as `d = e + t`. -/
theorem mem_twistGrading_of_mem {t e : ℤ} {d : ℕ} (h : (d : ℤ) = e + t) {a : A}
    (ha : a ∈ 𝒜 d) : a ∈ twistGrading (S := A) 𝒜 t e := by
  have h0 : (0 : ℤ) ≤ e + t := h ▸ Int.natCast_nonneg d
  have hd : (e + t).toNat = d := by omega
  simpa [integerGrading, h0, hd] using ha

omit [GradedRing 𝒜] in
/-- Degree `e` of the grading shifted by `t` is the homogeneous part of degree `e + t`. -/
theorem mem_of_mem_twistGrading {t e : ℤ} (h : 0 ≤ e + t) {a : A}
    (ha : a ∈ twistGrading (S := A) 𝒜 t e) : a ∈ 𝒜 (e + t).toNat := by
  simpa [integerGrading, h] using ha

omit [GradedRing 𝒜] in
/-- The pieces of a shifted grading vanish below the shift. -/
theorem eq_zero_of_mem_twistGrading {t e : ℤ} (h : e + t < 0) {a : A}
    (ha : a ∈ twistGrading (S := A) 𝒜 t e) : a = 0 := by
  simpa [integerGrading, not_le.mpr h] using ha

/-! ### Multiplication of local fractions -/

/-- The product of a local fraction of degree `i` and one of degree `j` is a local fraction of
degree `i + j`. -/
theorem mul_mem_moduleSections (i j : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a b : ∀ x : U, ModuleFiber (M := A) 𝒜 x.1)
    (ha : a ∈ moduleSections 𝒜 (twistGrading (S := A) 𝒜 i) U)
    (hb : b ∈ moduleSections 𝒜 (twistGrading (S := A) 𝒜 j) U) :
    (fun x => a x * b x) ∈ moduleSections 𝒜 (twistGrading (S := A) 𝒜 (i + j)) U := by
  intro x
  obtain ⟨V, hxV, iV, n, m, s, hm, hs, hns, hav⟩ := ha x
  obtain ⟨W, hxW, iW, k, m', s', hm', hs', hns', hbw⟩ := hb x
  refine ⟨V ⊓ W, ⟨hxV, hxW⟩, Opens.infLELeft _ _ ≫ iV, n + k, m * m', s * s', ?_,
    by simpa using SetLike.mul_mem_graded hs hs',
    fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
      (hns ⟨y.1, y.2.1⟩) (hns' ⟨y.1, y.2.2⟩), ?_⟩
  · by_cases hni : 0 ≤ (n : ℤ) + i
    · by_cases hkj : 0 ≤ (k : ℤ) + j
      · refine mem_twistGrading_of_mem 𝒜
          (d := ((n : ℤ) + i).toNat + ((k : ℤ) + j).toNat) (by omega) ?_
        exact SetLike.mul_mem_graded (mem_of_mem_twistGrading 𝒜 hni hm)
          (mem_of_mem_twistGrading 𝒜 hkj hm')
      · rw [eq_zero_of_mem_twistGrading 𝒜 (by omega) hm', mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_twistGrading 𝒜 (by omega) hm, zero_mul]
      exact zero_mem _
  · intro y
    refine (congrArg₂ (· * ·) (hav ⟨y.1, y.2.1⟩) (hbw ⟨y.1, y.2.2⟩)).trans ?_
    exact LocalizedModule.mk_mul_mk

/-- Two local sections of a twist agree as soon as they agree in every fibre. -/
theorem twistSection_ext {n : ℤ} {U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    {a b : (twistingSheaf 𝒜 n).val.obj U} (h : ∀ x, a.1 x = b.1 x) : a = b :=
  Subtype.ext (funext h)

/-- The product of a local section of `𝒪(i)` and one of `𝒪(j)`, as a local section of
`𝒪(i + j)`: the product of their values in every fibre. -/
def twistMulSection (i j : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (a : (twistingSheaf 𝒜 i).val.obj U) (b : (twistingSheaf 𝒜 j).val.obj U) :
    (twistingSheaf 𝒜 (i + j)).val.obj U :=
  ⟨fun x => a.1 x * b.1 x, mul_mem_moduleSections 𝒜 i j U.unop a.1 b.1 a.2 b.2⟩

/-- The value of `twistMulSection` at a point is the product of the two values. -/
@[simp] theorem twistMulSection_val (i j : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (a : (twistingSheaf 𝒜 i).val.obj U) (b : (twistingSheaf 𝒜 j).val.obj U) (x : U.unop) :
    (twistMulSection 𝒜 i j U a b).1 x = a.1 x * b.1 x := rfl

/-- Multiplication of twists `𝒪(i) × 𝒪(j) → 𝒪(i + j)`, as a bilinear map of sheaves of modules. -/
def twistMul (i j : ℤ) :
    SheafOfModules.BilinearMap (twistingSheaf 𝒜 i) (twistingSheaf 𝒜 j)
      (twistingSheaf 𝒜 (i + j)) where
  app U :=
    AddMonoidHom.mk'
      (fun a => AddMonoidHom.mk' (twistMulSection 𝒜 i j U a)
        (fun b c => twistSection_ext 𝒜 fun x => mul_add (a.1 x) (b.1 x) (c.1 x)))
      (fun a a' => AddMonoidHom.ext fun b =>
        twistSection_ext 𝒜 fun x => add_mul (a.1 x) (a'.1 x) (b.1 x))
  map_smul_left U r a b := by
    refine twistSection_ext 𝒜 fun x => ?_
    change (HomogeneousLocalization.val (r.1 x) • a.1 x) * b.1 x =
      HomogeneousLocalization.val (r.1 x) • (a.1 x * b.1 x)
    exact smul_mul_assoc _ _ _
  map_smul_right U r a b := by
    refine twistSection_ext 𝒜 fun x => ?_
    change a.1 x * (HomogeneousLocalization.val (r.1 x) • b.1 x) =
      HomogeneousLocalization.val (r.1 x) • (a.1 x * b.1 x)
    exact mul_smul_comm _ _ _
  naturality f a b := rfl

/-! ### The graded algebra of all integral twists -/

/-- The constant section `1` of the untwisted sheaf is a local fraction of degree zero. -/
theorem one_mem_moduleSections (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    (fun _ : U => (1 : ModuleFiber (M := A) 𝒜 _)) ∈
      moduleSections 𝒜 (twistGrading (S := A) 𝒜 0) U := fun x =>
  ⟨U, x.2, 𝟙 _, 0, 1, 1, mem_twistGrading_of_mem 𝒜 (by simp) (SetLike.one_mem_graded 𝒜),
    SetLike.one_mem_graded 𝒜, fun y => y.1.isPrime.one_notMem,
    fun _ => OreLocalization.one_def⟩

/-- The unit section of the untwisted sheaf. -/
def twistOne : (twistingSheaf 𝒜 0).sections :=
  PresheafOfModules.sectionsMk (fun U => ⟨_, one_mem_moduleSections 𝒜 U.unop⟩)
    fun {_ _} _ => rfl

/-- The unit section of the untwisted sheaf has value `1` at every point. -/
@[simp] theorem twistOne_val (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) (x : U.unop) :
    ((twistOne 𝒜).eval U).1 x = 1 := rfl

end Twist

/-! ### The two direct-image algebras of the cone -/

section ConeTwist

variable {A : Type u} {σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The action of `ℕ` on `ℤ` by addition of the cast. -/
local instance instVAddNatInt₂ : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

end ConeTwist

section TwistZero

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The action of `ℕ` on `ℤ` by addition of the cast. -/
local instance instVAddNatInt₃ : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

end TwistZero

end DCAG.AlgebraicGeometry.ProjConeTwist

end
