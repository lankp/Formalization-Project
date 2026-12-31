/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradeHomologyMap
public import Preliminaries.HomologicalAlgebra.CyclesModuleCat

/-!
# The homology sequence of a short exact sequence of graded modules with differentials

Let $\mathcal A_n \subseteq A$, $\mathcal B_n \subseteq B$ and $\mathcal C_n \subseteq C$,
$n \ge 0$, be graded submodules with differentials of degree $-1$, and let $f : A \to B$ and
$g : B \to C$ be linear maps that commute with the differentials and give in each degree a short
exact sequence $0 \to \mathcal A_n \to \mathcal B_n \to \mathcal C_n \to 0$.  Then
$$\dots \to H_{n+1}(\mathcal B) \to H_{n+1}(\mathcal C) \xrightarrow{\delta} H_n(\mathcal A) \to
  H_n(\mathcal B) \to H_n(\mathcal C) \to \dots$$
is exact.

## Main definitions

* `DividedPowers.TateResolution.gradeComplex`: the chain complex of the submodules
  $\mathcal A_n$.
* `DividedPowers.TateResolution.gradeComplexHomologyEquiv`: its homology is AxiomMath's
  `gradeHomology`, the cycles modulo the boundaries.
* `DividedPowers.TateResolution.IsShortExactPair`: `f` and `g` are chain maps that form a short
  exact sequence.
* `DividedPowers.TateResolution.IsShortExactPair.connecting`: the connecting map $\delta$.
* `DividedPowers.TateResolution.shiftGrade`: the submodules $\mathcal A_{n - e}$.
* `DividedPowers.TateResolution.shiftGradeHomologyEquiv`: their homology is the shifted homology.

## Main results

In the namespace `DividedPowers.TateResolution.IsShortExactPair`:

* `shortExact`: the short exact sequence of chain complexes.
* `connecting_mk`: the connecting map on classes.
* `exact_homologyMap`, `exact_homologyMap_connecting`, `exact_connecting_homologyMap`: the homology
  sequence is exact.

## Implementation notes

The exactness is Mathlib's `CategoryTheory.ShortComplex.ShortExact.homology_exact₁`,
`homology_exact₂` and `homology_exact₃`.  The submodules need not be the graded pieces of a graded
algebra: this allows the pieces $\mathcal C_n = \mathcal A_{n - e}$ of a shifted algebra, which
are zero for $n < e$.

## Tags

homology exact sequence, differential graded algebra, connecting homomorphism
-/

@[expose] public section

open CategoryTheory

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} [CommRing R]

/-! ### The complex of a graded family of submodules -/

section Complex

variable {A : Type v} [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A) (dA : A →ₗ[R] A)

/-- A linear endomorphism `dA` is a differential on the submodules `𝒜 n`: it maps `𝒜 (n + 1)` to
`𝒜 n`, it is zero on `𝒜 0`, and its square is zero. -/
structure IsGradeDifferential : Prop where
  /-- The differential has degree `-1`. -/
  map_mem (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n + 1)) : dA x ∈ 𝒜 n
  /-- The differential vanishes in degree `0`. -/
  map_zero_grade (x : A) (hx : x ∈ 𝒜 0) : dA x = 0
  /-- The square of the differential is zero. -/
  map_map (n : ℕ) (x : A) (hx : x ∈ 𝒜 n) : dA (dA x) = 0

/-- The differential of a differential graded algebra is a differential on its homogeneous pieces.
-/
theorem IsDifferentialGradedAlgebra.isGradeDifferential [GradedAlgebra 𝒜]
    [IsDifferentialGradedAlgebra 𝒜 dA] : IsGradeDifferential 𝒜 dA where
  map_mem _ _ hx := IsDifferentialGradedAlgebra.d_mem hx
  map_zero_grade _ hx := IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) hx
  map_map _ x _ := IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) (d := dA) x

variable {𝒜 dA} (h𝒜 : IsGradeDifferential 𝒜 dA)

/-- The chain complex of the submodules `𝒜 n` with the differential `dA`. -/
noncomputable def gradeComplex : ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (𝒜 n))
    (fun n ↦ ModuleCat.ofHom (dA.restrict (h𝒜.map_mem n)))
    fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (h𝒜.map_map (n + 2) x x.2))

/-- An element of `𝒜 n`, as an element of the complex. -/
def gradeComplex.mk {n : ℕ} (x : 𝒜 n) : (gradeComplex h𝒜).X n := x

/-- The differential of the complex on an element of $\mathcal A_{n+1}$. -/
theorem gradeComplex_d_mk {n : ℕ} (x : 𝒜 (n + 1)) :
    (gradeComplex h𝒜).d (n + 1) n (gradeComplex.mk h𝒜 x) =
      gradeComplex.mk h𝒜 ⟨dA x, h𝒜.map_mem n x x.2⟩ := by
  have h : (gradeComplex h𝒜).d (n + 1) n = ModuleCat.ofHom (dA.restrict (h𝒜.map_mem n)) :=
    ChainComplex.of_d (fun n ↦ ModuleCat.of R (𝒜 n))
      (fun n ↦ ModuleCat.ofHom (dA.restrict (h𝒜.map_mem n))) n
  exact ConcreteCategory.congr_hom h _

/-- An element is a cycle of the complex if and only if its differential vanishes. -/
theorem gradeComplex_d_mk_eq_zero_iff {n : ℕ} (x : 𝒜 n) :
    (gradeComplex h𝒜).d n ((ComplexShape.down ℕ).next n) (gradeComplex.mk h𝒜 x) = 0 ↔
      dA x = 0 := by
  cases n with
  | zero =>
    refine iff_of_true ?_ (h𝒜.map_zero_grade x x.2)
    exact ConcreteCategory.congr_hom (HomologicalComplex.shape _ _ _ (by simp)) _
  | succ n =>
    rw [ChainComplex.next_nat_succ, gradeComplex_d_mk]
    exact Subtype.ext_iff

/-- A cycle of degree `n`, as a cycle of the complex. -/
noncomputable def gradeComplexCycles (n : ℕ) :
    ModuleCat.of R (gradeCycles 𝒜 dA n) ⟶ (gradeComplex h𝒜).cycles n :=
  (gradeComplex h𝒜).liftCycles (ModuleCat.ofHom (gradeCycles 𝒜 dA n).subtype) _ rfl
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (gradeComplex_d_mk_eq_zero_iff h𝒜 _).mpr x.2))

/-- The cycle of the complex given by `x` is `x`. -/
theorem iCycles_gradeComplexCycles {n : ℕ} (x : gradeCycles 𝒜 dA n) :
    (gradeComplex h𝒜).iCycles n (gradeComplexCycles h𝒜 n x) = gradeComplex.mk h𝒜 (x : 𝒜 n) :=
  ConcreteCategory.congr_hom ((gradeComplex h𝒜).liftCycles_i
    (A := ModuleCat.of R (gradeCycles 𝒜 dA n)) (ModuleCat.ofHom (gradeCycles 𝒜 dA n).subtype)
    ((ComplexShape.down ℕ).next n) rfl _) x

/-- Every cycle of the complex comes from a cycle of degree `n`. -/
theorem gradeComplexCycles_surjective (n : ℕ) :
    Function.Surjective (gradeComplexCycles h𝒜 n) := by
  intro c
  let x : 𝒜 n := (gradeComplex h𝒜).iCycles n c
  have hx : dA x = 0 := (gradeComplex_d_mk_eq_zero_iff h𝒜 x).mp
    (ConcreteCategory.congr_hom (((gradeComplex h𝒜).iCycles_d n _)) c)
  exact ⟨⟨x, hx⟩, HomologicalComplex.iCycles_injective _ n
    (iCycles_gradeComplexCycles h𝒜 _)⟩

/-- The homology class of a cycle of degree `n`. -/
noncomputable def gradeComplexClass (n : ℕ) :
    gradeCycles 𝒜 dA n →ₗ[R] (gradeComplex h𝒜).homology n :=
  (gradeComplexCycles h𝒜 n ≫ (gradeComplex h𝒜).homologyπ n).hom

/-- Every homology class is the class of a cycle. -/
theorem gradeComplexClass_surjective (n : ℕ) : Function.Surjective (gradeComplexClass h𝒜 n) :=
  ((ModuleCat.epi_iff_surjective ((gradeComplex h𝒜).homologyπ n)).1 inferInstance).comp
    (gradeComplexCycles_surjective h𝒜 n)

/-- The class of a cycle is zero if and only if the cycle is a boundary. -/
theorem gradeComplexClass_eq_zero_iff {n : ℕ} (x : gradeCycles 𝒜 dA n) :
    gradeComplexClass h𝒜 n x = 0 ↔ ∃ y ∈ 𝒜 (n + 1), dA y = ((x : 𝒜 n) : A) := by
  let K := gradeComplex h𝒜
  have hS : (ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ (n + 1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n + 1) n (by simp))
  have key (y : 𝒜 (n + 1)) : K.toCycles (n + 1) n (gradeComplex.mk h𝒜 y) =
      gradeComplexCycles h𝒜 n x ↔ dA y = ((x : 𝒜 n) : A) := by
    have h : K.iCycles n (K.toCycles (n + 1) n (gradeComplex.mk h𝒜 y)) =
        K.d (n + 1) n (gradeComplex.mk h𝒜 y) :=
      ConcreteCategory.congr_hom ((K.toCycles_i (n + 1) n)) _
    rw [← (HomologicalComplex.iCycles_injective K n).eq_iff, h, gradeComplex_d_mk,
      iCycles_gradeComplexCycles]
    exact Subtype.ext_iff
  refine (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS) _).trans ⟨?_, ?_⟩
  · rintro ⟨(y : 𝒜 (n + 1)), hy⟩
    exact ⟨y, y.2, (key y).mp hy⟩
  · rintro ⟨y, hy, hdy⟩
    exact ⟨gradeComplex.mk h𝒜 ⟨y, hy⟩, (key ⟨y, hy⟩).mpr hdy⟩

/-- The homology of the complex of the submodules `𝒜 n` is the module of cycles modulo
boundaries. -/
noncomputable def gradeComplexHomologyEquiv (n : ℕ) :
    gradeHomology 𝒜 dA n ≃ₗ[R] (gradeComplex h𝒜).homology n :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ (gradeComplexClass h𝒜 n) fun x hx ↦ LinearMap.mem_ker.mpr
      ((gradeComplexClass_eq_zero_iff h𝒜 x).mpr ((mem_gradeBoundaries_iff 𝒜 dA).mp hx)))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q
      refine Submodule.Quotient.induction_on _ q fun x hx ↦ ?_
      exact (gradeHomology_mk_eq_zero_iff 𝒜 dA x).mpr
        ((gradeComplexClass_eq_zero_iff h𝒜 x).mp hx), fun c ↦ by
      obtain ⟨x, rfl⟩ := gradeComplexClass_surjective h𝒜 n c
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩

/-- The isomorphism `gradeComplexHomologyEquiv` sends the class of a cycle to its class. -/
@[simp]
theorem gradeComplexHomologyEquiv_mk {n : ℕ} (x : gradeCycles 𝒜 dA n) :
    gradeComplexHomologyEquiv h𝒜 n (Submodule.Quotient.mk x) = gradeComplexClass h𝒜 n x :=
  rfl

end Complex

/-! ### Chain maps -/

section Map

variable {A B : Type v} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {dA : A →ₗ[R] A} (h𝒜 : IsGradeDifferential 𝒜 dA)
  {ℬ : ℕ → Submodule R B} {dB : B →ₗ[R] B} (hℬ : IsGradeDifferential ℬ dB) (f : A →ₗ[R] B)

/-- A linear map `f` is a chain map from the submodules `𝒜 n` to the submodules `ℬ n`. -/
structure IsGradeChainMap (𝒜 : ℕ → Submodule R A) (dA : A →ₗ[R] A) (ℬ : ℕ → Submodule R B)
    (dB : B →ₗ[R] B) (f : A →ₗ[R] B) : Prop where
  /-- The map preserves the degrees. -/
  map_mem (n : ℕ) (x : A) (hx : x ∈ 𝒜 n) : f x ∈ ℬ n
  /-- The map commutes with the differentials. -/
  map_differential (n : ℕ) (x : A) (hx : x ∈ 𝒜 n) : dB (f x) = f (dA x)

variable {f} (hf : IsGradeChainMap 𝒜 dA ℬ dB f)

/-- The map of chain complexes given by a chain map. -/
noncomputable def gradeComplexMap : gradeComplex h𝒜 ⟶ gradeComplex hℬ where
  f n := ModuleCat.ofHom (f.restrict (hf.map_mem n))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change (gradeComplex hℬ).d (j + 1) j (gradeComplex.mk hℬ (f.restrict (hf.map_mem _) x)) =
      gradeComplex.mk hℬ
        (f.restrict (hf.map_mem _) ((gradeComplex h𝒜).d (j + 1) j (gradeComplex.mk h𝒜 x)))
    refine (gradeComplex_d_mk hℬ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun t : 𝒜 j ↦ gradeComplex.mk hℬ (f.restrict (hf.map_mem j) t))
      (gradeComplex_d_mk h𝒜 x)).symm
    exact Subtype.ext (hf.map_differential _ _ (x : 𝒜 (j + 1)).2)

include hf in
/-- A chain map sends boundaries to boundaries. -/
theorem IsGradeChainMap.exists_differential_eq (n : ℕ) (y : A) (hy : y ∈ 𝒜 (n + 1)) :
    ∃ w ∈ ℬ (n + 1), dB w = f (dA y) :=
  ⟨f y, hf.map_mem _ _ hy, hf.map_differential _ _ hy⟩

/-- The map on homology given by a chain map. -/
def IsGradeChainMap.homologyMap (n : ℕ) : gradeHomology 𝒜 dA n →ₗ[R] gradeHomology ℬ dB n :=
  gradeHomologyMap 𝒜 dA ℬ dB f n n (fun x hx _ ↦ hf.map_mem n x hx)
    (fun x hx hdx ↦ (hf.map_differential n x hx).trans (by rw [hdx, map_zero]))
    (hf.exists_differential_eq n)

/-- The map on the homology of the complexes is the map `homologyMap` on cycles modulo
boundaries. -/
theorem homologyMap_gradeComplexMap (n : ℕ) (q : gradeHomology 𝒜 dA n) :
    HomologicalComplex.homologyMap (gradeComplexMap h𝒜 hℬ hf) n
        (gradeComplexHomologyEquiv h𝒜 n q) =
      gradeComplexHomologyEquiv hℬ n (hf.homologyMap n q) := by
  refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
  let φ := gradeComplexMap h𝒜 hℬ hf
  have h₁ : HomologicalComplex.homologyMap φ n ((gradeComplex h𝒜).homologyπ n
      (gradeComplexCycles h𝒜 n x)) = (gradeComplex hℬ).homologyπ n
        (HomologicalComplex.cyclesMap φ n (gradeComplexCycles h𝒜 n x)) :=
    ConcreteCategory.congr_hom ((HomologicalComplex.homologyπ_naturality φ n)) _
  refine h₁.trans (congrArg ((gradeComplex hℬ).homologyπ n)
    (HomologicalComplex.iCycles_injective _ n ?_))
  have h₂ : (gradeComplex hℬ).iCycles n
      (HomologicalComplex.cyclesMap φ n (gradeComplexCycles h𝒜 n x)) =
        φ.f n ((gradeComplex h𝒜).iCycles n (gradeComplexCycles h𝒜 n x)) :=
    ConcreteCategory.congr_hom ((HomologicalComplex.cyclesMap_i φ n)) _
  exact (h₂.trans (congrArg (φ.f n) (iCycles_gradeComplexCycles h𝒜 x))).trans
    (iCycles_gradeComplexCycles hℬ
      (gradeCyclesMapOfLinearMap 𝒜 dA ℬ dB f n n _ _ x)).symm

end Map

/-! ### The homology sequence -/

section Sequence

variable {A B C : Type v} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C] [Algebra R C]
  {𝒜 : ℕ → Submodule R A} {dA : A →ₗ[R] A} {ℬ : ℕ → Submodule R B} {dB : B →ₗ[R] B}
  {𝒞 : ℕ → Submodule R C} {dC : C →ₗ[R] C} {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- The chain maps `f` and `g` give in every degree a short exact sequence
$0 \to \mathcal A_n \to \mathcal B_n \to \mathcal C_n \to 0$ of modules with differentials. -/
structure IsShortExactPair (𝒜 : ℕ → Submodule R A) (dA : A →ₗ[R] A) (ℬ : ℕ → Submodule R B)
    (dB : B →ₗ[R] B) (𝒞 : ℕ → Submodule R C) (dC : C →ₗ[R] C) (f : A →ₗ[R] B)
    (g : B →ₗ[R] C) : Prop where
  /-- `dA` is a differential. -/
  left : IsGradeDifferential 𝒜 dA
  /-- `dB` is a differential. -/
  middle : IsGradeDifferential ℬ dB
  /-- `dC` is a differential. -/
  right : IsGradeDifferential 𝒞 dC
  /-- `f` is a chain map. -/
  chainMap_left : IsGradeChainMap 𝒜 dA ℬ dB f
  /-- `g` is a chain map. -/
  chainMap_right : IsGradeChainMap ℬ dB 𝒞 dC g
  /-- `f` is injective in every degree. -/
  injective (n : ℕ) (x : A) (hx : x ∈ 𝒜 n) (h : f x = 0) : x = 0
  /-- The image of `f` is the kernel of `g` in every degree. -/
  exact (n : ℕ) (y : B) (hy : y ∈ ℬ n) : g y = 0 ↔ ∃ x ∈ 𝒜 n, f x = y
  /-- `g` is surjective in every degree. -/
  surjective (n : ℕ) (c : C) (hc : c ∈ 𝒞 n) : ∃ y ∈ ℬ n, g y = c

namespace IsShortExactPair

variable (h : IsShortExactPair 𝒜 dA ℬ dB 𝒞 dC f g)

/-- The short complex of chain complexes $\mathcal A \to \mathcal B \to \mathcal C$. -/
noncomputable def shortComplex : ShortComplex (ChainComplex (ModuleCat.{v} R) ℕ) where
  f := gradeComplexMap h.left h.middle h.chainMap_left
  g := gradeComplexMap h.middle h.right h.chainMap_right
  zero := by
    ext n x
    exact Subtype.ext ((h.exact n _ (h.chainMap_left.map_mem n _ (x : 𝒜 n).2)).mpr
      ⟨_, (x : 𝒜 n).2, rfl⟩)

/-- The sequence of chain complexes $0 \to \mathcal A \to \mathcal B \to \mathcal C \to 0$ is short
exact. -/
theorem shortExact : h.shortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hex : (h.shortComplex.map (HomologicalComplex.eval _ _ n)).Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro y
    refine Subtype.ext_iff.trans ((h.exact n _ (y : ℬ n).2).trans ⟨?_, ?_⟩)
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(⟨x, hx⟩ : 𝒜 n), Subtype.ext hxy⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, (x : 𝒜 n).2, Subtype.ext_iff.mp hx⟩
  refine { exact := hex, mono_f := ?_, epi_g := ?_ }
  · refine (ModuleCat.mono_iff_injective _).mpr ((injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_)
    exact Subtype.ext (h.injective n _ (x : 𝒜 n).2 (Subtype.ext_iff.mp hx))
  · refine (ModuleCat.epi_iff_surjective _).mpr fun c ↦ ?_
    obtain ⟨y, hy, hyc⟩ := h.surjective n _ (c : 𝒞 n).2
    exact ⟨(⟨y, hy⟩ : ℬ n), Subtype.ext hyc⟩

/-- The connecting map $H_{n+1}(\mathcal C) \to H_n(\mathcal A)$. -/
noncomputable def connecting (n : ℕ) :
    gradeHomology 𝒞 dC (n + 1) →ₗ[R] gradeHomology 𝒜 dA n :=
  (gradeComplexHomologyEquiv h.left n).symm.toLinearMap ∘ₗ
    (h.shortExact.δ (n + 1) n rfl).hom ∘ₗ
      (gradeComplexHomologyEquiv h.right (n + 1)).toLinearMap

/-- The map `connecting` is the connecting map of the short exact sequence of complexes. -/
theorem gradeComplexHomologyEquiv_connecting (n : ℕ) (q : gradeHomology 𝒞 dC (n + 1)) :
    gradeComplexHomologyEquiv h.left n (h.connecting n q) =
      h.shortExact.δ (n + 1) n rfl (gradeComplexHomologyEquiv h.right (n + 1) q) :=
  LinearEquiv.apply_symm_apply _ _

/-- Let `c` be a cycle of degree `n + 1` of $\mathcal C$, `y` an element of $\mathcal B$ with
image `c`, and `a` the cycle of $\mathcal A$ whose image is the differential of `y`.  The connecting
map sends the class of `c` to the class of `a`. -/
theorem connecting_mk {n : ℕ} (c : gradeCycles 𝒞 dC (n + 1)) (y : B) (hy : y ∈ ℬ (n + 1))
    (hyc : g y = ((c : 𝒞 (n + 1)) : C)) (a : gradeCycles 𝒜 dA n)
    (ha : f ((a : 𝒜 n) : A) = dB y) :
    h.connecting n (Submodule.Quotient.mk c) = Submodule.Quotient.mk a := by
  apply (gradeComplexHomologyEquiv h.left n).injective
  rw [gradeComplexHomologyEquiv_connecting]
  let y' : ℬ (n + 1) := ⟨y, hy⟩
  have hx₃ : (gradeComplex h.right).d (n + 1) n (gradeComplex.mk h.right (c : 𝒞 (n + 1))) = 0 :=
    (gradeComplex_d_mk h.right _).trans (Subtype.ext c.2)
  have hx₁ : (h.shortComplex.f.f n) (gradeComplex.mk h.left (a : 𝒜 n)) =
      (gradeComplex h.middle).d (n + 1) n (gradeComplex.mk h.middle y') :=
    (Subtype.ext ha : _ = gradeComplex.mk h.middle ⟨dB y, h.middle.map_mem n y hy⟩).trans
      (gradeComplex_d_mk h.middle y').symm
  have key := h.shortExact.δ_apply (n + 1) n rfl (gradeComplex.mk h.right (c : 𝒞 (n + 1))) hx₃
    (gradeComplex.mk h.middle y') (Subtype.ext hyc) (gradeComplex.mk h.left (a : 𝒜 n)) hx₁ _ rfl
  refine Eq.trans (congrArg (fun t ↦ h.shortExact.δ (n + 1) n rfl
    ((gradeComplex h.right).homologyπ (n + 1) t)) ?_) (key.trans (congrArg
      ((gradeComplex h.left).homologyπ n) ?_))
  · exact HomologicalComplex.iCycles_injective _ _ ((iCycles_gradeComplexCycles h.right c).trans
      ((gradeComplex h.right).i_cyclesMk _ _ _ _).symm)
  · exact HomologicalComplex.iCycles_injective _ _ (((gradeComplex h.left).i_cyclesMk _ _ _ _).trans
      (iCycles_gradeComplexCycles h.left a).symm)

/-- The homology sequence is exact at $H_n(\mathcal B)$. -/
theorem exact_homologyMap (n : ℕ) :
    Function.Exact (h.chainMap_left.homologyMap n) (h.chainMap_right.homologyMap n) := by
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := gradeComplexHomologyEquiv h.left n) (e₂ := gradeComplexHomologyEquiv h.middle n)
    (e₃ := gradeComplexHomologyEquiv h.right n) ?_ ?_).mp
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (h.shortExact.homology_exact₂ n))
  · exact LinearMap.ext fun q ↦ homologyMap_gradeComplexMap _ _ h.chainMap_left n q
  · exact LinearMap.ext fun q ↦ homologyMap_gradeComplexMap _ _ h.chainMap_right n q

/-- The homology sequence is exact at $H_{n+1}(\mathcal C)$. -/
theorem exact_homologyMap_connecting (n : ℕ) :
    Function.Exact (h.chainMap_right.homologyMap (n + 1)) (h.connecting n) := by
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := gradeComplexHomologyEquiv h.middle (n + 1))
    (e₂ := gradeComplexHomologyEquiv h.right (n + 1))
    (e₃ := gradeComplexHomologyEquiv h.left n) ?_ ?_).mp
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (h.shortExact.homology_exact₃ (n + 1) n rfl))
  · exact LinearMap.ext fun q ↦ homologyMap_gradeComplexMap _ _ h.chainMap_right (n + 1) q
  · exact LinearMap.ext fun q ↦ (h.gradeComplexHomologyEquiv_connecting n q).symm

/-- The homology sequence is exact at $H_n(\mathcal A)$. -/
theorem exact_connecting_homologyMap (n : ℕ) :
    Function.Exact (h.connecting n) (h.chainMap_left.homologyMap n) := by
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := gradeComplexHomologyEquiv h.right (n + 1))
    (e₂ := gradeComplexHomologyEquiv h.left n)
    (e₃ := gradeComplexHomologyEquiv h.middle n) ?_ ?_).mp
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (h.shortExact.homology_exact₁ (n + 1) n rfl))
  · exact LinearMap.ext fun q ↦ (h.gradeComplexHomologyEquiv_connecting n q).symm
  · exact LinearMap.ext fun q ↦ homologyMap_gradeComplexMap _ _ h.chainMap_left n q

end IsShortExactPair

end Sequence

/-! ### Shifted submodules -/

section Shift

variable {A : Type v} [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A) (dA : A →ₗ[R] A) (e : ℕ)

/-- The submodules `𝒜 n` shifted up by `e`: in degree `n` the submodule `𝒜 (n - e)`, and zero for
`n < e`. -/
def shiftGrade (n : ℕ) : Submodule R A :=
  if e ≤ n then 𝒜 (n - e) else ⊥

variable {𝒜 e} in
/-- Membership in a shifted submodule. -/
theorem mem_shiftGrade_iff {n : ℕ} {x : A} :
    x ∈ shiftGrade 𝒜 e n ↔ x ∈ if e ≤ n then 𝒜 (n - e) else (⊥ : Submodule R A) :=
  Iff.rfl

/-- The shifted submodule in degree $n + e$ is $\mathcal A_n$. -/
theorem shiftGrade_add (n : ℕ) : shiftGrade 𝒜 e (n + e) = 𝒜 n := by
  simp [shiftGrade]

variable {𝒜 e} in
/-- Membership in the shifted submodule of degree $m = n + e$. -/
theorem mem_shiftGrade_iff_of_eq_add {m n : ℕ} (hm : m = n + e) {x : A} :
    x ∈ shiftGrade 𝒜 e m ↔ x ∈ 𝒜 n := by
  rw [hm, shiftGrade_add]

/-- The shifted submodules are zero in the degrees below `e`. -/
theorem shiftGrade_of_lt {n : ℕ} (hn : n < e) : shiftGrade 𝒜 e n = ⊥ :=
  ite_eq_right (by lia)

variable {𝒜 dA} in
/-- A differential on the submodules `𝒜 n` is one on the shifted submodules. -/
theorem IsGradeDifferential.shiftGrade (h : IsGradeDifferential 𝒜 dA) :
    IsGradeDifferential (shiftGrade 𝒜 e) dA where
  map_mem n x hx := by
    by_cases hn : e ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show m + e + 1 = m + 1 + e by lia, shiftGrade_add] at hx
      rw [shiftGrade_add]
      exact h.map_mem m x hx
    · obtain rfl | hne := eq_or_ne e (n + 1)
      · have h₀ := shiftGrade_add 𝒜 (n + 1) 0
        rw [zero_add] at h₀
        rw [h₀] at hx
        rw [h.map_zero_grade x hx]
        exact zero_mem _
      · rw [shiftGrade_of_lt 𝒜 e (by lia), Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact zero_mem _
  map_zero_grade x hx := by
    obtain rfl | hne := Nat.eq_zero_or_pos e
    · exact h.map_zero_grade x (by simpa [mem_shiftGrade_iff] using hx)
    · rw [shiftGrade_of_lt 𝒜 e hne, Submodule.mem_bot] at hx
      rw [hx, map_zero]
  map_map n x hx := by
    by_cases hn : e ≤ n
    · exact h.map_map _ x (by simpa [mem_shiftGrade_iff, hn] using hx)
    · rw [shiftGrade_of_lt 𝒜 e (by lia), Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]

/-- The homology of the shifted submodules is zero in the degrees below `e`. -/
theorem subsingleton_gradeHomology_shiftGrade {n : ℕ} (hn : n < e) :
    Subsingleton (gradeHomology (shiftGrade 𝒜 e) dA n) := by
  have : Subsingleton (shiftGrade 𝒜 e n) :=
    (Submodule.subsingleton_iff_eq_bot).mpr (shiftGrade_of_lt 𝒜 e hn)
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- The homology of the shifted submodules is the shifted homology. -/
noncomputable def shiftGradeHomologyEquiv {m n : ℕ} (hm : m = n + e) :
    gradeHomology (shiftGrade 𝒜 e) dA m ≃ₗ[R] gradeHomology 𝒜 dA n :=
  have h (k) : shiftGrade 𝒜 e (k + e) = 𝒜 k := shiftGrade_add 𝒜 e k
  LinearEquiv.ofBijective
    (gradeHomologyMap (shiftGrade 𝒜 e) dA 𝒜 dA LinearMap.id m n
      (fun x hx _ ↦ by subst hm; rwa [h] at hx) (fun _ _ hdx ↦ hdx)
      fun y hy ↦ ⟨y, by subst hm; rwa [show n + e + 1 = n + 1 + e by lia, h] at hy, rfl⟩)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q
      refine Submodule.Quotient.induction_on _ q fun x hx ↦ ?_
      rw [gradeHomologyMap_mk, gradeHomology_mk_eq_zero_iff] at hx
      obtain ⟨y, hy, hdy⟩ := hx
      exact (gradeHomology_mk_eq_zero_iff _ _ x).mpr
        ⟨y, by subst hm; rwa [show n + e + 1 = n + 1 + e by lia, h], hdy⟩, fun q ↦ by
      refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
      exact ⟨Submodule.Quotient.mk (gradeCycles.ofMem _ dA (x : 𝒜 n)
        (by subst hm; rw [h]; exact (x : 𝒜 n).2) x.2), rfl⟩⟩

variable {𝒜 dA e} in
/-- The isomorphism of `shiftGradeHomologyEquiv` does not change the cycles. -/
theorem shiftGradeHomologyEquiv_mk {m n : ℕ} (hm : m = n + e)
    (x : gradeCycles (DividedPowers.TateResolution.shiftGrade 𝒜 e) dA m) (y : gradeCycles 𝒜 dA n)
    (hy : ((y : 𝒜 n) : A) = ((x : shiftGrade 𝒜 e m) : A)) :
    shiftGradeHomologyEquiv 𝒜 dA e hm (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  congrArg Submodule.Quotient.mk (gradeCycles.ext hy.symm)

end Shift

end DividedPowers.TateResolution
