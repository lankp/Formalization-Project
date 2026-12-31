/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/QuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjQuasiCompact
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp

/-!
# Quasi-compactness of a relative `Proj`, and of a blowup in a finite-type ideal

The structure morphism of a relative `Proj` is quasi-compact if each of its charts is a
quasi-compact scheme. The blowup of a scheme in a quasi-coherent ideal of finite type is
quasi-compact over the scheme.

## Main definitions

* `DCAG.Blowup.reesSectionAmbient`: the ambient function of a degree `n` section of the Rees algebra
  of `I` over the affine open `V`: its image in `Γ(X, V)` under the identification of the degree `n`
  sections with `I(V)ⁿ`
* `DCAG.Blowup.reesSectionLift`: a degree `n` section of the Rees algebra of `I` over `V` whose
  ambient function is the given element of `I(V)ⁿ`
* `DCAG.Blowup.reesLiftIdeal`: the ideal of `Γ(X, V)` of the functions whose chosen lift to degree
  `n` of the Rees algebra lies in the ideal `T`

## Main results

* `DCAG.RelativeProj.Situation.quasiCompact_relativeProjToBase`: the structure morphism of a
  relative `Proj` with quasi-compact charts is quasi-compact
* `DCAG.Blowup.compactSpace_proj_reesSectionRingGrading`: the `Proj` of the Rees algebra over an
  affine open on which the ideal is finitely generated is quasi-compact
* `DCAG.Blowup.quasiCompact_blowUpToBase`: the blowup of a scheme in a finite-type quasi-coherent
  ideal sheaf is quasi-compact over the scheme

## References

* [Stacks Project, Tag 01MD](https://stacks.math.columbia.edu/tag/01MD)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 02NS](https://stacks.math.columbia.edu/tag/02NS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.RelativeProj.Situation

/-- The structure morphism of a relative `Proj` with quasi-compact charts is quasi-compact. -/
public theorem quasiCompact_relativeProjToBase (s : Situation.{u})
    (hc : ∀ W : s.base.affineOpens, CompactSpace (Proj (s.sectionRingGrading W.1))) :
    QuasiCompact (relativeProjToBase s) := by
  rw [AlgebraicGeometry.quasiCompact_iff_forall_isAffineOpen]
  intro V hV
  have hpre : relativeProjToBase s ⁻¹ᵁ V = ((chartData s).chartι ⟨V, hV⟩).opensRange :=
    (chartData s).toBase_preimage_coe ⟨V, hV⟩
  rw [hpre]
  have := hc ⟨V, hV⟩
  exact isCompact_range (Scheme.Hom.continuous _)

end DCAG.RelativeProj.Situation

namespace DCAG.Blowup

open DCAG.RelativeProj

variable {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.affineOpens)

/-! ### The ambient function of a section of the Rees algebra -/

/-- The ambient function of a degree `n` section of the Rees algebra of `I` over the affine open
`V`: its image in `Γ(X, V)` under the identification of the degree `n` sections with `I(V)ⁿ`. -/
public def reesSectionAmbient (n : ℕ)
    (a : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n) : Γ(X, V.1) :=
  (((AlgebraicGeometry.reesAlgebraData I).pieceEquiv (n : ℤ) (Int.natCast_nonneg n) V a :
    ↥(I.ideal V ^ ((n : ℤ)).toNat)) : Γ(X, V.1))

/-- The ambient function of the zero section is zero. -/
@[simp]
public theorem reesSectionAmbient_zero (n : ℕ) : reesSectionAmbient I V n 0 = 0 := by
  simp [reesSectionAmbient]

/-- The ambient function is additive. -/
public theorem reesSectionAmbient_add (n : ℕ)
    (a b : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n) :
    reesSectionAmbient I V n (a + b) =
      reesSectionAmbient I V n a + reesSectionAmbient I V n b := by
  simp [reesSectionAmbient]

/-- The ambient function of a degree `n` section lies in the `n`-th power of the ideal. -/
public theorem reesSectionAmbient_mem (n : ℕ)
    (a : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n) :
    reesSectionAmbient I V n a ∈ I.ideal V ^ n :=
  (show I.ideal V ^ ((n : ℤ)).toNat = I.ideal V ^ n by rw [Int.toNat_natCast]).le
    ((AlgebraicGeometry.reesAlgebraData I).pieceEquiv (n : ℤ) (Int.natCast_nonneg n) V a).2

/-- A section of the Rees algebra over an affine open is determined by its ambient function. -/
public theorem reesSectionAmbient_injective (n : ℕ) :
    Function.Injective (reesSectionAmbient I V n) := fun _ _ hab =>
  ((AlgebraicGeometry.reesAlgebraData I).pieceEquiv (n : ℤ) (Int.natCast_nonneg n) V).injective
    (Subtype.ext hab)

/-- Every element of the `n`-th power of the ideal is the ambient function of a degree `n`
section. -/
public theorem exists_reesSectionAmbient_eq (n : ℕ) (x : Γ(X, V.1)) (hx : x ∈ I.ideal V ^ n) :
    ∃ a : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n,
      reesSectionAmbient I V n a = x := by
  refine ⟨((AlgebraicGeometry.reesAlgebraData I).pieceEquiv (n : ℤ) (Int.natCast_nonneg n) V).symm
    ⟨x, by rwa [Int.toNat_natCast]⟩, ?_⟩
  simp [reesSectionAmbient]

/-- The ambient function is multiplicative for the graded multiplication of the section ring. -/
public theorem reesSectionAmbient_mul (n m : ℕ)
    (a : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n)
    (b : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 m) :
    reesSectionAmbient I V (n + m) (GradedMonoid.GMul.mul a b) =
      reesSectionAmbient I V n a * reesSectionAmbient I V m b := by
  have key : ∀ (k : ℤ) (hk : 0 ≤ k), k = (n : ℤ) + (m : ℤ) →
      ∀ (c : ((AlgebraicGeometry.reesAlgebraData I).algebra.piece k).val.obj (op V.1)),
      HEq c (((AlgebraicGeometry.reesAlgebraData I).algebra.mul (n : ℤ) (m : ℤ)).app (op V.1) a b) →
      (((AlgebraicGeometry.reesAlgebraData I).pieceEquiv k hk V c :
          ↥(I.ideal V ^ k.toNat)) : Γ(X, V.1)) =
        reesSectionAmbient I V n a * reesSectionAmbient I V m b := by
    intro k hk hk2 c hc
    subst hk2
    rw [eq_of_heq hc]
    exact (AlgebraicGeometry.reesAlgebraData I).pieceEquiv_mul (n : ℤ) (m : ℤ)
      (Int.natCast_nonneg n) (Int.natCast_nonneg m) V a b
  exact key ((n + m : ℕ) : ℤ) (Int.natCast_nonneg _) (by push_cast; ring) _
    ((Situation.sectionRingStructure (AlgebraicGeometry.reesSituation I)).mul_homogeneous
      V.1 n m a b)

/-! ### The chosen lift of an ambient function -/

/-- A degree `n` section of the Rees algebra of `I` over `V` whose ambient function is the given
element of `I(V)ⁿ`. -/
public def reesSectionLift (n : ℕ) (y : ↥(I.ideal V ^ n)) :
    (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n :=
  (exists_reesSectionAmbient_eq I V n y.1 y.2).choose

/-- The ambient function of the lift of `y` is `y`. -/
@[simp]
public theorem reesSectionAmbient_reesSectionLift (n : ℕ) (y : ↥(I.ideal V ^ n)) :
    reesSectionAmbient I V n (reesSectionLift I V n y) = y.1 :=
  (exists_reesSectionAmbient_eq I V n y.1 y.2).choose_spec

/-- A section is the lift of its ambient function. -/
public theorem reesSectionLift_reesSectionAmbient (n : ℕ)
    (a : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n)
    (h : reesSectionAmbient I V n a ∈ I.ideal V ^ n) :
    reesSectionLift I V n ⟨reesSectionAmbient I V n a, h⟩ = a :=
  reesSectionAmbient_injective I V n (reesSectionAmbient_reesSectionLift I V n _)

/-- The lift of zero is zero. -/
public theorem reesSectionLift_zero (n : ℕ) (h : (0 : Γ(X, V.1)) ∈ I.ideal V ^ n) :
    reesSectionLift I V n ⟨0, h⟩ = 0 :=
  reesSectionAmbient_injective I V n (by
    rw [reesSectionAmbient_reesSectionLift, reesSectionAmbient_zero])

/-- The lift is additive. -/
public theorem reesSectionLift_add (n : ℕ) (x y : Γ(X, V.1)) (hx : x ∈ I.ideal V ^ n)
    (hy : y ∈ I.ideal V ^ n) (hxy : x + y ∈ I.ideal V ^ n) :
    reesSectionLift I V n ⟨x + y, hxy⟩ =
      reesSectionLift I V n ⟨x, hx⟩ + reesSectionLift I V n ⟨y, hy⟩ :=
  reesSectionAmbient_injective I V n (by
    rw [reesSectionAmbient_reesSectionLift, reesSectionAmbient_add,
      reesSectionAmbient_reesSectionLift, reesSectionAmbient_reesSectionLift])

/-- The lift is multiplicative. -/
public theorem reesSectionLift_mul (n m : ℕ) (x y : Γ(X, V.1)) (hx : x ∈ I.ideal V ^ n)
    (hy : y ∈ I.ideal V ^ m) (hxy : x * y ∈ I.ideal V ^ (n + m)) :
    reesSectionLift I V (n + m) ⟨x * y, hxy⟩ =
      GradedMonoid.GMul.mul (reesSectionLift I V n ⟨x, hx⟩) (reesSectionLift I V m ⟨y, hy⟩) :=
  reesSectionAmbient_injective I V (n + m) (by
    rw [reesSectionAmbient_reesSectionLift, reesSectionAmbient_mul,
      reesSectionAmbient_reesSectionLift, reesSectionAmbient_reesSectionLift])

/-! ### The span argument -/

variable (T : Ideal ((AlgebraicGeometry.reesSituation I).sectionRing V.1))

/-- Every function lies in the zeroth power of the ideal. -/
public theorem mem_ideal_pow_zero (r : Γ(X, V.1)) : r ∈ I.ideal V ^ 0 := by simp

/-- The inclusion of a graded piece into the section ring turns the graded product into the ring
product. -/
private theorem of_gmul_eq_mul (n m : ℕ)
    (a : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 n)
    (b : (AlgebraicGeometry.reesSituation I).sectionPieces V.1 m) :
    DirectSum.of ((AlgebraicGeometry.reesSituation I).sectionPieces V.1) (n + m)
        (GradedMonoid.GMul.mul a b) =
      DirectSum.of ((AlgebraicGeometry.reesSituation I).sectionPieces V.1) n a *
        DirectSum.of ((AlgebraicGeometry.reesSituation I).sectionPieces V.1) m b :=
  (DirectSum.of_mul_of (A := (AlgebraicGeometry.reesSituation I).sectionPieces V.1) a b).symm

/-- The ideal of `Γ(X, V)` of the functions whose chosen lift to degree `n` of the Rees algebra lies
in the ideal `T`. -/
public def reesLiftIdeal (n : ℕ) : Ideal Γ(X, V.1) where
  carrier := {x | ∃ h : x ∈ I.ideal V ^ n,
    DirectSum.of ((AlgebraicGeometry.reesSituation I).sectionPieces V.1) n
      (reesSectionLift I V n ⟨x, h⟩) ∈ T}
  zero_mem' := ⟨zero_mem _, by rw [reesSectionLift_zero, map_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro x y ⟨hx, hxT⟩ ⟨hy, hyT⟩
    refine ⟨add_mem hx hy, ?_⟩
    rw [reesSectionLift_add I V n x y hx hy, map_add]
    exact add_mem hxT hyT
  smul_mem' := by
    rintro c x ⟨hx, hxT⟩
    refine ⟨Submodule.smul_mem _ c hx, ?_⟩
    have hc := mem_ideal_pow_zero I V c
    have h : x * c ∈ I.ideal V ^ (n + 0) := Ideal.mul_mem_right c _ hx
    have heq : reesSectionLift I V n ⟨c • x, Submodule.smul_mem _ c hx⟩ =
        reesSectionLift I V (n + 0) ⟨x * c, h⟩ :=
      congrArg (reesSectionLift I V n) (Subtype.ext (mul_comm c x))
    rw [heq, reesSectionLift_mul I V n 0 x c hx hc h]
    exact (of_gmul_eq_mul I V n 0 _ _).symm ▸ Ideal.mul_mem_right _ _ hxT

/-- Once every element of the ideal has its degree-one lift in `T`, every element of every
positive power has its lift in `T`: a product of an element of `I(V)ⁿ` and an element of `I(V)`
lifts to the product of their lifts. -/
public theorem pow_succ_le_reesLiftIdeal (h1 : I.ideal V ≤ reesLiftIdeal I V T 1) (n : ℕ) :
    I.ideal V ^ (n + 1) ≤ reesLiftIdeal I V T (n + 1) := by
  rw [pow_succ]
  refine Submodule.mul_le.mpr ?_
  intro e he c hc
  obtain ⟨hc', hcT⟩ := h1 hc
  have hec : e * c ∈ I.ideal V ^ (n + 1) := by
    rw [pow_succ]; exact Submodule.mul_mem_mul he hc
  refine ⟨hec, ?_⟩
  rw [reesSectionLift_mul I V n 1 e c he hc' hec]
  rw [of_gmul_eq_mul I V n 1]
  exact Ideal.mul_mem_left _ _ hcT

/-- Once every element of the ideal has its degree-one lift in `T`, the ideal `T` contains every
homogeneous element of positive degree. -/
private theorem mem_of_mem_sectionRingGrading (h1 : I.ideal V ≤ reesLiftIdeal I V T 1) {n : ℕ}
    (hn : 0 < n) {z : (AlgebraicGeometry.reesSituation I).sectionRing V.1}
    (hz : z ∈ (AlgebraicGeometry.reesSituation I).sectionRingGrading V.1 n) : z ∈ T := by
  rw [Situation.sectionRingGrading, AddMonoidHom.mem_range] at hz
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨_, hT⟩ := pow_succ_le_reesLiftIdeal I V T h1 m (reesSectionAmbient_mem I V (m + 1) a)
  rwa [reesSectionLift_reesSectionAmbient] at hT

variable {I V} in
/-- The `Proj` of the Rees algebra over an affine open on which the ideal is finitely generated is
quasi-compact. -/
public theorem compactSpace_proj_reesSectionRingGrading (hI : (I.ideal V).FG) :
    CompactSpace
      (AlgebraicGeometry.Proj ((AlgebraicGeometry.reesSituation I).sectionRingGrading V.1)) := by
  classical
  obtain ⟨G, hG⟩ := hI
  have hG1 : ∀ x ∈ G, x ∈ I.ideal V ^ 1 := by
    intro x hx; rw [pow_one, ← hG]; exact Ideal.subset_span hx
  set F : Finset ((AlgebraicGeometry.reesSituation I).sectionRing V.1) :=
    G.attach.image (fun x => DirectSum.of ((AlgebraicGeometry.reesSituation I).sectionPieces V.1) 1
      (reesSectionLift I V 1 ⟨x.1, hG1 x.1 x.2⟩)) with hF
  set T : Ideal ((AlgebraicGeometry.reesSituation I).sectionRing V.1) :=
    Ideal.span (F : Set _) with hT
  have h1 : I.ideal V ≤ reesLiftIdeal I V T 1 := by
    rw [← hG]
    refine Ideal.span_le.mpr ?_
    intro x hx
    exact ⟨hG1 x hx, Ideal.subset_span (by
      rw [hF]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))⟩
  rw [AlgebraicGeometry.Proj.compactSpace_iff]
  refine ⟨F, ?_, ?_⟩
  · intro f hf
    rw [hF] at hf
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨1, one_pos, AddMonoidHom.mem_range.mpr ⟨_, rfl⟩⟩
  · rw [HomogeneousIdeal.irrelevant_eq_span]
    refine Ideal.span_le.mpr ?_
    intro z hz
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hz
    obtain ⟨i, hi, hz⟩ := hz
    exact Ideal.le_radical (mem_of_mem_sectionRingGrading I V T h1 hi hz)

variable {I} in
/-- The blowup of a scheme in a finite-type quasi-coherent ideal sheaf is quasi-compact over the
scheme. -/
public theorem quasiCompact_blowUpToBase (hI : I.IsFiniteType) :
    QuasiCompact (blowUpToBase I) :=
  Situation.quasiCompact_relativeProjToBase (AlgebraicGeometry.reesSituation I) fun W =>
    compactSpace_proj_reesSectionRingGrading (hI W)

end DCAG.Blowup

end
