/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TateDifferentialGradedResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.RingTheory.Ideal.NatInt
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DifferentialGradedResolution
public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.Existence

/-!
# Tate resolutions as differential graded resolutions

Let `𝒜` be a graded `R`-algebra in degrees `n ≥ 0` with a differential of degree `-1` and an
augmentation to `S`. If the augmented complex is exact, then `𝒜` in degrees `-n` is a differential
graded resolution of `S`. This applies to Tate resolutions.

## Main definitions

* `DividedPowers.TateResolution.regradedAugmentationHom`: the augmentation as a homomorphism of
  differential graded algebras.
* `DividedPowers.TateResolution.dgaResolutionOfAugmentation`: the differential graded resolution
  given by an exact augmented complex.
* `DividedPowers.TateResolution.Resolution.toDGAResolution`: the differential graded resolution
  given by a Tate resolution.

## Main results

* `DividedPowers.TateResolution.bijective_cohomologyMap_regradedAugmentationHom`: the augmentation
  is a quasi-isomorphism.

## References

* [Stacks Project, Tag 0BZB](https://stacks.math.columbia.edu/tag/0BZB)
* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
-/

@[expose] public noncomputable section

universe u

/-! ### Degrees without cohomology -/

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R]

/-- The cohomology in a degree is zero if the algebra is zero in this degree. -/
theorem subsingleton_cohomology_of_grading_eq_bot (E : DifferentialGradedAlgebra.{u, u} R)
    {k : ℤ} (hk : E.grading k = ⊥) : Subsingleton (E.Cohomology k) := by
  constructor
  refine Quotient.ind₂ fun a b ↦ ?_
  have ha : (a.1 : E.A) = 0 := (Submodule.eq_bot_iff _).mp hk _ a.1.2
  have hb : (b.1 : E.A) = 0 := (Submodule.eq_bot_iff _).mp hk _ b.1.2
  exact (Cohomology.mk_eq_mk_iff E k a b).mpr ⟨0, by simp [ha, hb]⟩

/-- The cohomology in a degree is zero if every cocycle is a coboundary. -/
theorem subsingleton_cohomology_of_exact (E : DifferentialGradedAlgebra.{u, u} R) {k : ℤ}
    (h : ∀ a ∈ E.grading k, E.d a = 0 → ∃ c ∈ E.grading (k - 1), E.d c = a) :
    Subsingleton (E.Cohomology k) := by
  constructor
  refine Quotient.ind₂ fun a b ↦ ?_
  obtain ⟨c, hc, hdc⟩ := h ((a.1 : E.A) - b.1) (Submodule.sub_mem _ a.1.2 b.1.2) (by
    rw [map_sub, show E.d (a.1 : E.A) = 0 from a.2, show E.d (b.1 : E.A) = 0 from b.2, sub_zero])
  exact (Cohomology.mk_eq_mk_iff E k a b).mpr ⟨⟨c, hc⟩, hdc.symm⟩

/-- A homomorphism between algebras without cohomology in a degree is bijective on cohomology in
this degree. -/
theorem Hom.bijective_cohomologyMap_of_subsingleton
    {E F : DifferentialGradedAlgebra.{u, u} R} (φ : E.Hom F) (k : ℤ)
    (hE : Subsingleton (E.Cohomology k)) (hF : Subsingleton (F.Cohomology k)) :
    Function.Bijective (φ.cohomologyMap k) :=
  ⟨fun x y _ ↦ hE.allEq x y,
    fun _ ↦ ⟨Quotient.mk _ ⟨0, by simp⟩, hF.allEq _ _⟩⟩

end DifferentialGradedAlgebra

/-! ### Algebras in degree zero -/

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]

/-- Cocycles of an algebra in degree zero with the same class are equal. -/
theorem degreeZero_cocycle_eq_of_cohomology_mk_eq (k : ℤ)
    {a b : (degreeZero R S).Cocycle k}
    (h : (Quotient.mk _ a : (degreeZero R S).Cohomology k) = Quotient.mk _ b) :
    (a.1 : (degreeZero R S).A) = (b.1 : (degreeZero R S).A) := by
  obtain ⟨c, hc⟩ := (Cohomology.mk_eq_mk_iff (degreeZero R S) k a b).mp h
  have h0 : (degreeZero R S).d (c : (degreeZero R S).A) = 0 := rfl
  rw [h0] at hc
  exact sub_eq_zero.mp hc

/-- Equal cocycles of an algebra in degree zero have the same class. -/
theorem degreeZero_cohomology_mk_eq_of_cocycle_eq (k : ℤ)
    {a b : (degreeZero R S).Cocycle k}
    (h : (a.1 : (degreeZero R S).A) = (b.1 : (degreeZero R S).A)) :
    (Quotient.mk _ a : (degreeZero R S).Cohomology k) = Quotient.mk _ b :=
  (Cohomology.mk_eq_mk_iff (degreeZero R S) k a b).mpr ⟨0, by simp [h]⟩

/-- A homomorphism to an algebra in degree zero is bijective on cohomology in degree zero if it is
surjective on cocycles and its kernel consists of coboundaries. -/
theorem Hom.bijective_cohomologyMap_degreeZero {E : DifferentialGradedAlgebra.{u, u} R}
    (φ : E.Hom (degreeZero R S))
    (hsurj : ∀ s : S, ∃ a ∈ E.grading 0, E.d a = 0 ∧ φ.toAlgebraHom a = s)
    (hexact : ∀ a ∈ E.grading 0, φ.toAlgebraHom a = 0 →
      ∃ c ∈ E.grading (0 - 1), E.d c = a) :
    Function.Bijective (φ.cohomologyMap 0) := by
  constructor
  · refine Quotient.ind₂ fun a b hab ↦ ?_
    rw [Hom.cohomologyMap_mk, Hom.cohomologyMap_mk] at hab
    have hval := degreeZero_cocycle_eq_of_cohomology_mk_eq 0 hab
    rw [Hom.cocycleMap_val, Hom.cocycleMap_val] at hval
    obtain ⟨c, hc, hdc⟩ := hexact ((a.1 : E.A) - b.1) (Submodule.sub_mem _ a.1.2 b.1.2) (by
      rw [map_sub, hval, sub_self])
    exact (Cohomology.mk_eq_mk_iff E 0 a b).mpr ⟨⟨c, hc⟩, hdc.symm⟩
  · refine Quotient.ind fun b ↦ ?_
    obtain ⟨a, hamem, hda, ha⟩ := hsurj (b.1 : (degreeZero R S).A)
    refine ⟨Quotient.mk _ ⟨⟨a, hamem⟩, hda⟩, ?_⟩
    rw [Hom.cohomologyMap_mk]
    exact degreeZero_cohomology_mk_eq_of_cocycle_eq 0 (by rwa [Hom.cocycleMap_val])

end DifferentialGradedAlgebra

namespace DividedPowers.TateResolution

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {A : Type u} [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
  (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] (ε : A →ₐ[R] S)

/-! ### The augmentation -/

/-- The augmentation as a homomorphism of differential graded algebras to `S` in degree zero. -/
def regradedAugmentationHom
    (hpos : ∀ (n : ℕ) (a : A), 0 < n → a ∈ 𝒜 n → ε a = 0)
    (hd : ∀ a : A, ε (d a) = 0) :
    (regradedDifferentialGradedAlgebra 𝒜 d).Hom
      (DifferentialGradedAlgebra.degreeZero R S) where
  toAlgebraHom := ε
  map_grading n a ha := by
    have ha' : a ∈ cohomologicalGrade 𝒜 n := ha
    change ε a ∈ DifferentialGradedAlgebra.degreeZeroGrading R S n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [DifferentialGradedAlgebra.degreeZeroGrading_zero]
      exact Submodule.mem_top
    · rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot R S hn, Submodule.mem_bot]
      rcases lt_or_ge 0 n with hn0 | hn0
      · rw [eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 hn0 ha', map_zero]
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by lia⟩
        rw [cohomologicalGrade_neg_natCast] at ha'
        exact hpos k a (by lia) ha'
  map_d a := (hd a).trans rfl

/-- If the augmentation is surjective and zero in positive degrees, then every element of `S` is the
image of an element of degree zero. -/
theorem exists_mem_grade_zero_augmentation_eq
    (hpos : ∀ (n : ℕ) (a : A), 0 < n → a ∈ 𝒜 n → ε a = 0)
    (hsurj : Function.Surjective ε) (s : S) : ∃ a ∈ 𝒜 0, ε a = s := by
  classical
  obtain ⟨x, rfl⟩ := hsurj s
  refine ⟨((DirectSum.decompose 𝒜 x 0 : 𝒜 0) : A), (DirectSum.decompose 𝒜 x 0).2, ?_⟩
  have hx : (∑ i ∈ (DirectSum.decompose 𝒜 x).support,
      ((DirectSum.decompose 𝒜 x i : 𝒜 i) : A)) = x :=
    DirectSum.sum_support_decompose 𝒜 x
  have hsum : (∑ i ∈ (DirectSum.decompose 𝒜 x).support,
      ε ((DirectSum.decompose 𝒜 x i : 𝒜 i) : A)) = ε x := by
    rw [← map_sum, hx]
  rw [← hsum]
  symm
  refine Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) (fun h0 ↦ ?_)
  · exact hpos i _ (by lia) (DirectSum.decompose 𝒜 x i).2
  · simp [DFinsupp.notMem_support_iff.mp h0]

/-- Exactness in homological degree `n` is exactness in cohomological degree `-n`. -/
private theorem exists_mem_cohomologicalGrade_pred (𝒜 : ℕ → Submodule R A) (d : A →ₗ[R] A)
    {P : A → Prop} (n : ℕ)
    (h : ∀ a ∈ 𝒜 n, P a → ∃ b ∈ 𝒜 (n + 1), d b = a) {a : A}
    (ha : a ∈ cohomologicalGrade 𝒜 (-(n : ℤ))) (hP : P a) :
    ∃ c ∈ cohomologicalGrade 𝒜 (-(n : ℤ) - 1), d c = a := by
  rw [cohomologicalGrade_neg_natCast] at ha
  obtain ⟨c, hc, hdc⟩ := h a ha hP
  refine ⟨c, ?_, hdc⟩
  rwa [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, cohomologicalGrade_neg_natCast]

/-- The augmentation of an exact augmented complex is a quasi-isomorphism. -/
theorem bijective_cohomologyMap_regradedAugmentationHom
    (hpos : ∀ (n : ℕ) (a : A), 0 < n → a ∈ 𝒜 n → ε a = 0)
    (hd : ∀ a : A, ε (d a) = 0)
    (hsurj : Function.Surjective ε)
    (hzero : ∀ a ∈ 𝒜 0, ε a = 0 → ∃ b ∈ 𝒜 1, d b = a)
    (hexact : ∀ (n : ℕ) (a : A), 0 < n → a ∈ 𝒜 n → d a = 0 → ∃ b ∈ 𝒜 (n + 1), d b = a)
    (k : ℤ) :
    Function.Bijective ((regradedAugmentationHom 𝒜 d ε hpos hd).cohomologyMap k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine DifferentialGradedAlgebra.Hom.bijective_cohomologyMap_degreeZero _ ?_ ?_
    · intro s
      obtain ⟨a, hamem, ha⟩ := exists_mem_grade_zero_augmentation_eq 𝒜 ε hpos hsurj s
      refine ⟨a, ?_, ?_, ha⟩
      · change a ∈ cohomologicalGrade 𝒜 0
        rwa [cohomologicalGrade_zero]
      · exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) hamem
    · intro a ha hεa
      exact exists_mem_cohomologicalGrade_pred 𝒜 d (P := fun a ↦ ε a = 0) 0
        (fun a ha h ↦ hzero a ha h) (a := a) ha hεa
  · refine DifferentialGradedAlgebra.Hom.bijective_cohomologyMap_of_subsingleton _ k ?_ ?_
    · rcases lt_or_ge 0 k with hk0 | hk0
      · exact DifferentialGradedAlgebra.subsingleton_cohomology_of_grading_eq_bot _
          (cohomologicalGrade_of_pos 𝒜 hk0)
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by lia⟩
        exact DifferentialGradedAlgebra.subsingleton_cohomology_of_exact _ fun a ha hda ↦
          exists_mem_cohomologicalGrade_pred 𝒜 d (P := fun a ↦ d a = 0) n
            (fun a ha h ↦ hexact n a (by lia) ha h) ha hda
    · exact DifferentialGradedAlgebra.subsingleton_cohomology_of_grading_eq_bot _
        (DifferentialGradedAlgebra.degreeZeroGrading_eq_bot R S hk)

/-! ### The resolution given by an augmentation -/

/-- An exact augmented graded algebra as a differential graded resolution of `S`. -/
def dgaResolutionOfAugmentation
    (hpos : ∀ (n : ℕ) (a : A), 0 < n → a ∈ 𝒜 n → ε a = 0)
    (hd : ∀ a : A, ε (d a) = 0)
    (hsurj : Function.Surjective ε)
    (hzero : ∀ a ∈ 𝒜 0, ε a = 0 → ∃ b ∈ 𝒜 1, d b = a)
    (hexact : ∀ (n : ℕ) (a : A), 0 < n → a ∈ 𝒜 n → d a = 0 → ∃ b ∈ 𝒜 (n + 1), d b = a) :
    Dualizing.DGAResolution R S where
  E := regradedDifferentialGradedAlgebra 𝒜 d
  toTarget := regradedAugmentationHom 𝒜 d ε hpos hd
  quasiIso := bijective_cohomologyMap_regradedAugmentationHom 𝒜 d ε hpos hd hsurj hzero hexact

/-! ### Tate resolutions -/

namespace Resolution

section General

variable {σ : Type u} {φ : MvPolynomial σ R →ₐ[R] S} (T : Resolution R S σ φ)

/-- The algebra of a Tate resolution as a differential graded algebra in degrees `≤ 0`. -/
def regradedAlgebra : DifferentialGradedAlgebra.{u, u} R :=
  letI : Ring T.A := T.ring
  letI : Algebra R T.A := T.algebra
  letI : GradedAlgebra T.grade := T.graded
  letI : IsDifferentialGradedAlgebra T.grade T.differential := T.dga
  regradedDifferentialGradedAlgebra T.grade T.differential

/-- A Tate resolution as a differential graded resolution. -/
def toDGAResolution : Dualizing.DGAResolution R S :=
  letI : Ring T.A := T.ring
  letI : Algebra R T.A := T.algebra
  letI : GradedAlgebra T.grade := T.graded
  letI : IsDifferentialGradedAlgebra T.grade T.differential := T.dga
  dgaResolutionOfAugmentation T.grade T.differential T.augmentation
    (fun n a hn ha ↦ T.augmentation_positive n a hn ha)
    (fun a ↦ T.augmentation_differential a)
    T.augmentation_surjective
    (fun a ha hεa ↦ T.exact_zero a ha hεa)
    (fun n a hn ha hda ↦ T.exact_positive n a hn ha hda)

end General

end Resolution

end DividedPowers.TateResolution

end
