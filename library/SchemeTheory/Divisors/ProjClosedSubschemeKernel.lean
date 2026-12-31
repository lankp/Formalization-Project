/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ProjClosedSubschemeKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import SchemeTheory.Divisors.ProjIdealOfClosedSubscheme

/-!
# The ideal of a closed subscheme of `Proj` as a kernel

Let `S = ⨁_{n ≥ 0} 𝒮 n` be a graded ring and `i : Z ⟶ Proj 𝒮` a closed immersion. The homogeneous
ideal of `Z` is the kernel

`I(Z) = Ker(S ⟶ ⨁_{n ≥ 0} Γ(Z, 𝒪_Z(n)))`:

an element of `S` lies in it if and only if the sections defined by all its homogeneous components
pull back to zero on `Z`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeft`: multiplication by a homogeneous element
  of degree `k`, as a morphism `𝒪_{Proj 𝒮}(n) ⟶ 𝒪_{Proj 𝒮}(k + n)` of twisting sheaves

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeft_degreeSection`: multiplication by `a`
  carries the canonical section of `𝒪(n)` attached to a homogeneous element `b` of degree `n` to the
  one attached to `a * b`
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.pullbackGlobalSections_degreeSection_mul_eq_zero`
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_idealOfClosedSubscheme_iff`

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {F G : Y.Modules} (φ : F ⟶ G)

namespace ProjectiveSpectrum.Proj

open DCAG.AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- Multiplying an element of degree `j` of `integerGrading 𝒮` by a homogeneous element of
degree `k` gives an element of degree `k + j`. -/
theorem mul_mem_integerGrading {k : ℕ} {a : S} (ha : a ∈ 𝒮 k) {j : ℤ} {x : S}
    (hx : x ∈ integerGrading (S := S) 𝒮 j) :
    a * x ∈ integerGrading (S := S) 𝒮 ((k : ℤ) + j) := by
  by_cases hj : 0 ≤ j
  · have hx' : x ∈ 𝒮 j.toNat := by simpa [integerGrading, hj] using hx
    have ht : (0 : ℤ) ≤ (k : ℤ) + j := by lia
    have heq : ((k : ℤ) + j).toNat = k + j.toNat := by lia
    simpa [integerGrading, ht, heq, homogeneousSubmodule] using SetLike.mul_mem_graded ha hx'
  · have hx0 : x = 0 := by
      rw [integerGrading_neg 𝒮 j (by lia)] at hx
      simpa using hx
    rw [hx0, mul_zero]
    exact zero_mem _

/-- Multiplication by a homogeneous element of degree `k`, as a morphism
`𝒪_{Proj 𝒮}(n) ⟶ 𝒪_{Proj 𝒮}(k + n)` of twisting sheaves. -/
noncomputable def twistMulLeft {k : ℕ} (a : 𝒮 k) (n : ℕ) :
    twistingSheaf 𝒮 (n : ℤ) ⟶ twistingSheaf 𝒮 ((k + n : ℕ) : ℤ) :=
  ProjSheafFunctoriality.associatedModuleSheafMap 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ))
    (twistGrading (S := S) 𝒮 ((k + n : ℕ) : ℤ)) (LinearMap.mulLeft S (a : S)) <| by
      intro j x hx
      have h := mul_mem_integerGrading 𝒮 a.2 (j := j + (n : ℤ)) hx
      have he : (k : ℤ) + (j + (n : ℤ)) = j + ((k + n : ℕ) : ℤ) := by push_cast; ring
      rw [he] at h
      exact h

private theorem twistMulLeft_degreeSection_val {k : ℕ} (a : 𝒮 k) (n : ℕ) (b : 𝒮 n) :
    (twistMulLeft 𝒮 a n).val.app (op ⊤) (degreeSection 𝒮 n b) =
      degreeSection 𝒮 (k + n) ⟨(a : S) * (b : S), SetLike.mul_mem_graded a.2 b.2⟩ :=
  ProjStalkGlobalSections.degreeZeroToGlobalSections_naturality 𝒮
    (twistGrading (S := S) 𝒮 (n : ℤ)) (twistGrading (S := S) 𝒮 ((k + n : ℕ) : ℤ))
    (LinearMap.mulLeft S (a : S)) _ _

/-- Multiplication by `a` carries the canonical section of `𝒪(n)` attached to a homogeneous
element `b` of degree `n` to the one attached to `a * b`. -/
theorem twistMulLeft_degreeSection {k : ℕ} (a : 𝒮 k) (n : ℕ) (b : 𝒮 n) :
    Scheme.Modules.Hom.app (X := Proj 𝒮) (M := twistingSheaf 𝒮 (n : ℤ))
        (N := twistingSheaf 𝒮 ((k + n : ℕ) : ℤ)) (twistMulLeft 𝒮 a n) ⊤
        (degreeSection 𝒮 n b) =
      degreeSection 𝒮 (k + n) ⟨(a : S) * (b : S), SetLike.mul_mem_graded a.2 b.2⟩ :=
  twistMulLeft_degreeSection_val 𝒮 a n b

/-- If the section of `𝒪(n)` attached to a homogeneous element `b` pulls back to zero along
`i`, then so does the section of `𝒪(k + n)` attached to `a * b`, for every homogeneous `a`. -/
theorem pullbackGlobalSections_degreeSection_mul_eq_zero {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    {k n : ℕ} (a : 𝒮 k) (b : 𝒮 n)
    (hb : pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n b) = 0) :
    pullbackGlobalSections i (twistingSheaf 𝒮 ((k + n : ℕ) : ℤ))
        (degreeSection 𝒮 (k + n) ⟨(a : S) * (b : S), SetLike.mul_mem_graded a.2 b.2⟩) = 0 := by
  rw [← twistMulLeft_degreeSection 𝒮 a n b]
  calc pullbackGlobalSections i (twistingSheaf 𝒮 ((k + n : ℕ) : ℤ))
        (Scheme.Modules.Hom.app (X := Proj 𝒮) (M := twistingSheaf 𝒮 (n : ℤ))
          (N := twistingSheaf 𝒮 ((k + n : ℕ) : ℤ)) (twistMulLeft 𝒮 a n) ⊤
          (degreeSection 𝒮 n b))
      = (Scheme.Modules.Hom.app (X := Proj 𝒮) (M := twistingSheaf 𝒮 (n : ℤ))
            (N := twistingSheaf 𝒮 ((k + n : ℕ) : ℤ)) (twistMulLeft 𝒮 a n) ⊤ ≫
          pullbackGlobalSections i (twistingSheaf 𝒮 ((k + n : ℕ) : ℤ)))
          (degreeSection 𝒮 n b) := (CategoryTheory.comp_apply _ _ _).symm
    _ = (pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ)) ≫
          Scheme.Modules.Hom.app
            ((Scheme.Modules.pullback i).map (twistMulLeft 𝒮 a n)) ⊤)
          (degreeSection 𝒮 n b) :=
        ConcreteCategory.congr_hom
          (DCAG.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app i
            (F := twistingSheaf 𝒮 (n : ℤ)) (G := twistingSheaf 𝒮 ((k + n : ℕ) : ℤ))
            (twistMulLeft 𝒮 a n)).symm _
    _ = Scheme.Modules.Hom.app ((Scheme.Modules.pullback i).map (twistMulLeft 𝒮 a n)) ⊤
          (pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n b)) :=
        CategoryTheory.comp_apply _ _ _
    _ = 0 := by rw [hb, map_zero]

/-- The canonical section of `𝒪(n)` attached to the zero element of degree `n` is zero. -/
theorem degreeSection_zero (n : ℕ) : degreeSection 𝒮 n 0 = 0 := by
  unfold degreeSection
  exact map_zero _

/-- The canonical section of `𝒪(n)` attached to a sum of two homogeneous elements of degree `n`
is the sum of their sections. -/
theorem degreeSection_add (n : ℕ) (b c : 𝒮 n) :
    degreeSection 𝒮 n (b + c) = degreeSection 𝒮 n b + degreeSection 𝒮 n c := by
  unfold degreeSection
  change ProjStalkGlobalSections.degreeZeroToGlobalSections 𝒮
    (twistGrading (S := S) 𝒮 (n : ℤ)) ⟨(b : S) + (c : S), _⟩ = _
  rw [← map_add]
  congr 1

/-- If the section of `𝒪(n)` attached to `b` pulls back to zero along `i` and `m = k + n`, then so
does the section of `𝒪(m)` attached to `a * b` for every `a` of degree `k`. -/
theorem pullbackGlobalSections_degreeSection_eq_zero_of_mul {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    {k n m : ℕ} (hm : m = k + n) (a : 𝒮 k) (b : 𝒮 n) (c : 𝒮 m)
    (hc : (c : S) = (a : S) * (b : S))
    (hb : pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n b) = 0) :
    pullbackGlobalSections i (twistingSheaf 𝒮 (m : ℤ)) (degreeSection 𝒮 m c) = 0 := by
  subst hm
  rw [show c = ⟨(a : S) * (b : S), SetLike.mul_mem_graded a.2 b.2⟩ from Subtype.ext hc]
  exact pullbackGlobalSections_degreeSection_mul_eq_zero 𝒮 i a b hb

/-- The section of `𝒪(n)` attached to a homogeneous element that is zero pulls back to zero. -/
private theorem pullbackGlobalSections_degreeSection_eq_zero_of_eq_zero {Z : Scheme.{u}}
    (i : Z ⟶ Proj 𝒮) {n : ℕ} (b : 𝒮 n) (hb : b = 0) :
    pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n b) = 0 := by
  rw [hb, degreeSection_zero]
  exact map_zero _

/-- The elements of `S` all of whose homogeneous components have twisted section vanishing on
`Z`, as an additive submonoid. -/
private def vanishingSections {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) : AddSubmonoid S where
  carrier := {x : S | ∀ n : ℕ, pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ))
    (degreeSection 𝒮 n (DirectSum.decompose 𝒮 x n)) = 0}
  zero_mem' := by
    intro n
    exact pullbackGlobalSections_degreeSection_eq_zero_of_eq_zero 𝒮 i _ (by simp)
  add_mem' := by
    intro x y hx hy n
    rw [show (DirectSum.decompose 𝒮 (x + y) n : 𝒮 n) =
      DirectSum.decompose 𝒮 x n + DirectSum.decompose 𝒮 y n from by simp]
    refine ((congrArg
      (ConcreteCategory.hom (pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ))))
      (degreeSection_add 𝒮 n (DirectSum.decompose 𝒮 x n)
        (DirectSum.decompose 𝒮 y n))).trans (map_add _ _ _)).trans ?_
    rw [hx n, hy n, add_zero]

private lemma vanishingSections_mul_homogeneous {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    {j : ℕ} {c : S} (hc : c ∈ 𝒮 j) {x : S} (hx : x ∈ vanishingSections 𝒮 i) :
    c * x ∈ vanishingSections 𝒮 i := by
  change ∀ n : ℕ, pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ))
    (degreeSection 𝒮 n (DirectSum.decompose 𝒮 (c * x) n)) = 0
  intro n
  by_cases h : j ≤ n
  · exact pullbackGlobalSections_degreeSection_eq_zero_of_mul 𝒮 i
      (show n = j + (n - j) by lia) ⟨c, hc⟩ (DirectSum.decompose 𝒮 x (n - j)) _
      (DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒮 hc h) (hx (n - j))
  · exact pullbackGlobalSections_degreeSection_eq_zero_of_eq_zero 𝒮 i _
      (Subtype.ext (DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒮 hc h))

private lemma vanishingSections_mul {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) (r : S) {x : S}
    (hx : x ∈ vanishingSections 𝒮 i) : r * x ∈ vanishingSections 𝒮 i := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒮 r, Finset.sum_mul]
  exact AddSubmonoid.sum_mem _ fun j _ ↦
    vanishingSections_mul_homogeneous 𝒮 i (DirectSum.decompose 𝒮 r j).2 hx

/-- An element of `S` lies in the ideal of a closed subscheme `Z ⊆ Proj 𝒮` exactly when, for
every `n`, the section of `𝒪(n)` attached to its degree-`n` homogeneous component pulls back to
zero on `Z`. -/
@[stacks 0BXK "ideal_of_a_closed_subscheme"]
theorem mem_idealOfClosedSubscheme_iff {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    [IsClosedImmersion i] (a : S) :
    a ∈ idealOfClosedSubscheme 𝒮 i ↔
      ∀ n : ℕ, pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ))
        (degreeSection 𝒮 n (DirectSum.decompose 𝒮 a n)) = 0 := by
  classical
  constructor
  · intro ha
    change a ∈ vanishingSections 𝒮 i
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, b, rfl, hb⟩ := hy
      change ∀ n : ℕ, pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ))
        (degreeSection 𝒮 n (DirectSum.decompose 𝒮 (b : S) n)) = 0
      intro n
      by_cases hn : n = m
      · subst hn
        rw [show (DirectSum.decompose 𝒮 (b : S) n : 𝒮 n) = b from
          Subtype.ext (DirectSum.decompose_of_mem_same 𝒮 b.2)]
        exact hb
      · exact pullbackGlobalSections_degreeSection_eq_zero_of_eq_zero 𝒮 i _
          (Subtype.ext (DirectSum.decompose_of_mem_ne 𝒮 b.2 (Ne.symm hn)))
    | zero => exact (vanishingSections 𝒮 i).zero_mem
    | add y z _ _ hy hz => exact (vanishingSections 𝒮 i).add_mem hy hz
    | smul r y _ hy => exact vanishingSections_mul 𝒮 i r hy
  · intro h
    rw [← DirectSum.sum_support_decompose 𝒮 a]
    exact Submodule.sum_mem _ fun n _ ↦
      mem_idealOfClosedSubscheme 𝒮 i n (DirectSum.decompose 𝒮 a n) (h n)

end ProjectiveSpectrum.Proj

end AlgebraicGeometry

end
