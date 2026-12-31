/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjConeTwistPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic

/-!
# Multiplication of twisting sheaves

Let `A` be a nonnegatively graded ring.  A local section of `𝒪(m)` on `Proj A` is locally a fraction
of homogeneous elements of degree `m`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjConeTwist.twistMul`: the multiplication `𝒪(i) × 𝒪(j) → 𝒪(i + j)`.
* `DCAG.AlgebraicGeometry.ProjConeTwist.twistOne`: the section `1` of `𝒪(0)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjConeTwist.mul_mem_moduleSections`: the product of local fractions of
  degrees `i` and `j` is a local fraction of degree `i + j`.

## References

* [Stacks Project, Tag 0EKG](https://stacks.math.columbia.edu/tag/0EKG)
* [Stacks Project, Tag 062R](https://stacks.math.columbia.edu/tag/062R)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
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
/-- A homogeneous element of degree `d = e + t` has degree `e` in the grading shifted by `t`. -/
theorem mem_twistGrading_of_mem {t e : ℤ} {d : ℕ} (h : (d : ℤ) = e + t) {a : A}
    (ha : a ∈ 𝒜 d) : a ∈ twistGrading (S := A) 𝒜 t e := by
  have h0 : (0 : ℤ) ≤ e + t := h ▸ Int.natCast_nonneg d
  have hd : (e + t).toNat = d := by lia
  simpa [integerGrading, h0, hd] using ha

omit [GradedRing 𝒜] in
/-- An element of degree `e` in the grading shifted by `t` has degree `e + t`. -/
theorem mem_of_mem_twistGrading {t e : ℤ} (h : 0 ≤ e + t) {a : A}
    (ha : a ∈ twistGrading (S := A) 𝒜 t e) : a ∈ 𝒜 (e + t).toNat := by
  simpa [integerGrading, h] using ha

omit [GradedRing 𝒜] in
/-- The grading shifted by `t` is zero in the degrees below `-t`. -/
theorem eq_zero_of_mem_twistGrading {t e : ℤ} (h : e + t < 0) {a : A}
    (ha : a ∈ twistGrading (S := A) 𝒜 t e) : a = 0 := by
  simpa [integerGrading, not_le.mpr h] using ha

/-! ### Multiplication of local fractions -/

/-- The product of local fractions of degrees `i` and `j` is a local fraction of degree `i + j`. -/
theorem mul_mem_moduleSections (i j : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a b : ∀ x : U, ModuleFiber (M := A) 𝒜 x.1)
    (ha : a ∈ moduleSections 𝒜 (twistGrading (S := A) 𝒜 i) U)
    (hb : b ∈ moduleSections 𝒜 (twistGrading (S := A) 𝒜 j) U) :
    (fun x ↦ a x * b x) ∈ moduleSections 𝒜 (twistGrading (S := A) 𝒜 (i + j)) U := by
  intro x
  obtain ⟨V, hxV, iV, n, m, s, hm, hs, hns, hav⟩ := ha x
  obtain ⟨W, hxW, iW, k, m', s', hm', hs', hns', hbw⟩ := hb x
  refine ⟨V ⊓ W, ⟨hxV, hxW⟩, Opens.infLELeft _ _ ≫ iV, n + k, m * m', s * s', ?_,
    by simpa using SetLike.mul_mem_graded hs hs',
    fun y ↦ y.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
      (hns ⟨y.1, y.2.1⟩) (hns' ⟨y.1, y.2.2⟩), ?_⟩
  · by_cases hni : 0 ≤ (n : ℤ) + i
    · by_cases hkj : 0 ≤ (k : ℤ) + j
      · refine mem_twistGrading_of_mem 𝒜
          (d := ((n : ℤ) + i).toNat + ((k : ℤ) + j).toNat) (by lia) ?_
        exact SetLike.mul_mem_graded (mem_of_mem_twistGrading 𝒜 hni hm)
          (mem_of_mem_twistGrading 𝒜 hkj hm')
      · rw [eq_zero_of_mem_twistGrading 𝒜 (by lia) hm', mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_twistGrading 𝒜 (by lia) hm, zero_mul]
      exact zero_mem _
  · intro y
    refine (congrArg₂ (· * ·) (hav ⟨y.1, y.2.1⟩) (hbw ⟨y.1, y.2.2⟩)).trans ?_
    exact LocalizedModule.mk_mul_mk

/-- Two local sections of a twisting sheaf with the same values are equal. -/
theorem twistSection_ext {n : ℤ} {U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    {a b : (twistingSheaf 𝒜 n).val.obj U} (h : ∀ x, a.1 x = b.1 x) : a = b :=
  Subtype.ext (funext h)

/-- The product of a local section of `𝒪(i)` and one of `𝒪(j)`, a local section of `𝒪(i + j)`. -/
def twistMulSection (i j : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (a : (twistingSheaf 𝒜 i).val.obj U) (b : (twistingSheaf 𝒜 j).val.obj U) :
    (twistingSheaf 𝒜 (i + j)).val.obj U :=
  ⟨fun x ↦ a.1 x * b.1 x, mul_mem_moduleSections 𝒜 i j U.unop a.1 b.1 a.2 b.2⟩

/-- The value of the product at a point is the product of the values. -/
@[simp] theorem twistMulSection_val (i j : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (a : (twistingSheaf 𝒜 i).val.obj U) (b : (twistingSheaf 𝒜 j).val.obj U) (x : U.unop) :
    (twistMulSection 𝒜 i j U a b).1 x = a.1 x * b.1 x := rfl

/-- The multiplication `𝒪(i) × 𝒪(j) → 𝒪(i + j)`, a bilinear map of sheaves of modules. -/
def twistMul (i j : ℤ) :
    SheafOfModules.BilinearMap (twistingSheaf 𝒜 i) (twistingSheaf 𝒜 j)
      (twistingSheaf 𝒜 (i + j)) where
  app U :=
    AddMonoidHom.mk'
      (fun a ↦ AddMonoidHom.mk' (twistMulSection 𝒜 i j U a)
        (fun b c ↦ twistSection_ext 𝒜 fun x ↦ mul_add (a.1 x) (b.1 x) (c.1 x)))
      (fun a a' ↦ AddMonoidHom.ext fun b ↦
        twistSection_ext 𝒜 fun x ↦ add_mul (a.1 x) (a'.1 x) (b.1 x))
  map_smul_left U r a b := by
    refine twistSection_ext 𝒜 fun x ↦ ?_
    change (HomogeneousLocalization.val (r.1 x) • a.1 x) * b.1 x =
      HomogeneousLocalization.val (r.1 x) • (a.1 x * b.1 x)
    exact smul_mul_assoc _ _ _
  map_smul_right U r a b := by
    refine twistSection_ext 𝒜 fun x ↦ ?_
    change a.1 x * (HomogeneousLocalization.val (r.1 x) • b.1 x) =
      HomogeneousLocalization.val (r.1 x) • (a.1 x * b.1 x)
    exact mul_smul_comm _ _ _
  naturality f a b := rfl

/-! ### The graded algebra of all integral twists -/

/-- The constant section `1` is a local fraction of degree zero. -/
theorem one_mem_moduleSections (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    (fun _ : U ↦ (1 : ModuleFiber (M := A) 𝒜 _)) ∈
      moduleSections 𝒜 (twistGrading (S := A) 𝒜 0) U := fun x ↦
  ⟨U, x.2, 𝟙 _, 0, 1, 1, mem_twistGrading_of_mem 𝒜 (by simp) (SetLike.one_mem_graded 𝒜),
    SetLike.one_mem_graded 𝒜, fun y ↦ y.1.isPrime.one_notMem,
    fun _ ↦ OreLocalization.one_def⟩

/-- The section `1` of `𝒪(0)`. -/
def twistOne : (twistingSheaf 𝒜 0).sections :=
  PresheafOfModules.sectionsMk (fun U ↦ ⟨_, one_mem_moduleSections 𝒜 U.unop⟩)
    fun {_ _} _ ↦ rfl

/-- The section `1` of `𝒪(0)` has the value `1` at each point. -/
@[simp] theorem twistOne_val (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) (x : U.unop) :
    ((twistOne 𝒜).eval U).1 x = 1 := rfl

end Twist

/-! ### The two direct-image algebras of the cone -/

end DCAG.AlgebraicGeometry.ProjConeTwist
