/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/KTheory/Grothendieck/PerfectComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CommutativeAlgebra.Grothendieck.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
import Preliminaries.MoreOnAlgebra.CyclesShortComplex
import Preliminaries.MoreOnAlgebra.Perfect.Basic
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# The Euler characteristic of a perfect complex in `K₀(R)`

A perfect complex over a commutative ring `R` is represented by a bounded complex of finite
projective modules.  The alternating sum of the classes of its terms in `K₀(R)` is the Euler
characteristic; it depends only on the object of the derived category.

## Main results

* `K0.exists_eulerChar_perfect`: the Euler characteristic, a map from the perfect objects of `D(R)`
  to `K₀(R)`.  It is additive on distinguished triangles and changes by `(-1)ⁿ` under the shift by
  `n`.

## References

* [Stacks Project, Tag 0AFY](https://stacks.math.columbia.edu/tag/0AFY)
-/

universe u w

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits DCAG.Perfect

/-! ### Alternating sums over the integers -/

section AlternatingSum

variable {M : Type*} [AddCommGroup M]

/-- The alternating sum of `t`, if `t i = v (i + 1) + w i` for all `i`. -/
private lemma finsum_negOnePow_smul_of_succ_add {t v w : ℤ → M} (ht : ∀ i, t i = v (i + 1) + w i)
    (hv : Function.HasFiniteSupport fun i : ℤ ↦ (i.negOnePow : ℤ) • v i)
    (hw : Function.HasFiniteSupport fun i : ℤ ↦ (i.negOnePow : ℤ) • w i) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • t i =
      -(∑ᶠ i : ℤ, (i.negOnePow : ℤ) • v i) + ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • w i := by
  set x : ℤ → M := fun i ↦ (i.negOnePow : ℤ) • v i
  have hx : Function.HasFiniteSupport fun i : ℤ ↦ -x (i + 1) := by
    have : Function.HasFiniteSupport fun i : ℤ ↦ x (i + 1) :=
      Set.Finite.preimage (fun _ _ _ _ hij ↦ by lia) hv
    simpa only [Function.HasFiniteSupport, Function.support, neg_ne_zero] using this
  have hshift : ∑ᶠ i, x (i + 1) = ∑ᶠ i, x i := finsum_comp_equiv (Equiv.addRight 1)
  rw [← hshift, ← finsum_neg_distrib, ← finsum_add_distrib hx hw]
  refine finsum_congr fun i ↦ ?_
  simp [ht i, x, smul_add, Int.negOnePow_succ]

/-- The alternating sum of a shifted family. -/
private lemma finsum_negOnePow_smul_add (v : ℤ → M) (n : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • v (i + n) =
      (n.negOnePow : ℤ) • ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • v i := by
  rw [← finsum_comp_equiv (Equiv.addRight n) (f := fun i : ℤ ↦ (i.negOnePow : ℤ) • v i)]
  refine .trans (finsum_congr fun i ↦ ?_)
    ((DistribMulAction.toAddEquiv M n.negOnePow).map_finsum _).symm
  simp only [DistribMulAction.toAddEquiv_apply, Equiv.coe_addRight, Units.smul_def, smul_smul,
    ← Units.val_mul, Int.negOnePow_add, mul_left_comm n.negOnePow, Int.units_mul_self, mul_one]

end AlternatingSum

namespace K0

variable {R : Type u} [CommRing R]

/-! ### The class of a module -/

open Classical in
/-- The class in `K₀(R)` of a finite projective module, and `0` for every other module. -/
private noncomputable def cls (M : ModuleCat.{u} R) : K0 R :=
  if h : finiteProjective R M then
    K0.mk { carrier := M, finite := h.1, projective := h.2 } else 0

private lemma cls_eq_mk (M : ModuleCat.{u} R) (hf : Module.Finite R M)
    (hp : Module.Projective R M) :
    cls M = K0.mk { carrier := M, finite := hf, projective := hp } :=
  dite_eq_left ⟨hf, hp⟩

private lemma cls_congr {M N : ModuleCat.{u} R} (e : M ≅ N) : cls M = cls N := by
  by_cases h : finiteProjective R M
  · have h' := (finiteProjective R).prop_of_iso e h
    rw [cls_eq_mk M h.1 h.2, cls_eq_mk N h'.1 h'.2]
    exact K0.mk_eq_of_iso _ _ e.toLinearEquiv
  · have h' : ¬finiteProjective R N := fun h' ↦ h ((finiteProjective R).prop_of_iso e.symm h')
    rw [cls, cls, dite_eq_right h, dite_eq_right h']

private lemma cls_of_isZero {M : ModuleCat.{u} R} (hM : IsZero M) : cls M = 0 := by
  have := ModuleCat.subsingleton_of_isZero hM
  rw [cls_eq_mk M inferInstance inferInstance]
  exact K0.mk_eq_zero_of_subsingleton _

private lemma cls_biprod {M N : ModuleCat.{u} R} (hM : finiteProjective R M)
    (hN : finiteProjective R N) : cls (M ⊞ N) = cls M + cls N := by
  have h := finiteProjective_biprod hM hN
  rw [cls_eq_mk _ h.1 h.2, cls_eq_mk M hM.1 hM.2, cls_eq_mk N hN.1 hN.2, ← K0.mk_directSum_eq]
  exact K0.mk_eq_of_iso _ _ (ModuleCat.biprodIsoProd M N).toLinearEquiv

/-! ### The Euler characteristic of a bounded complex -/

/-- A bounded complex of finite projective modules. -/
private structure IsBoundedProjective (P : CochainComplex (ModuleCat.{u} R) ℤ) : Prop where
  /-- The complex is bounded below. -/
  isGE : ∃ a, P.IsStrictlyGE a
  /-- The complex is bounded above. -/
  isLE : ∃ b, P.IsStrictlyLE b
  /-- The terms are finite projective. -/
  term (i : ℤ) : finiteProjective R (P.X i)

/-- The alternating sum of the classes of the terms of a complex. -/
private noncomputable def eulerChar (P : CochainComplex (ModuleCat.{u} R) ℤ) : K0 R :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • cls (P.X i)

private lemma support_subset (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    (Function.support fun i : ℤ ↦ (i.negOnePow : ℤ) • cls (P.X i)) ⊆ Finset.Icc a b := by
  intro i hi
  rw [Finset.coe_Icc]
  refine ⟨not_lt.mp fun h ↦ hi ?_, not_lt.mp fun h ↦ hi ?_⟩
  · simp [cls_of_isZero (P.isZero_of_isStrictlyGE a i h)]
  · simp [cls_of_isZero (P.isZero_of_isStrictlyLE b i h)]

private lemma eulerChar_eq_sum (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    eulerChar P = ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • cls (P.X i) :=
  finsum_eq_sum_of_support_subset _ (support_subset P a b)

private lemma eulerChar_shift (P : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    eulerChar (P⟦n⟧) = (n.negOnePow : ℤ) • eulerChar P :=
  finsum_negOnePow_smul_add (fun i ↦ cls (P.X i)) n

namespace IsBoundedProjective

variable {P Q : CochainComplex (ModuleCat.{u} R) ℤ}

private lemma hasFiniteSupport (hP : IsBoundedProjective P) :
    Function.HasFiniteSupport fun i : ℤ ↦ (i.negOnePow : ℤ) • cls (P.X i) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩, -⟩ := hP
  exact (Finset.finite_toSet _).subset (support_subset P a b)

private lemma isKProjective (hP : IsBoundedProjective P) : P.IsKProjective := by
  obtain ⟨-, ⟨b, _⟩, h⟩ := hP
  have (i : ℤ) : Projective (P.X i) :=
    have := (h i).2
    inferInstance
  exact CochainComplex.isKProjective_of_projective P b

private lemma shift (hP : IsBoundedProjective P) (n : ℤ) : IsBoundedProjective (P⟦n⟧) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩, h⟩ := hP
  exact ⟨⟨a - n, P.isStrictlyGE_shift a n (a - n) (by lia)⟩,
    ⟨b - n, P.isStrictlyLE_shift b n (b - n) (by lia)⟩, fun i ↦ h (i + n)⟩

private lemma mappingCone (hP : IsBoundedProjective P) (hQ : IsBoundedProjective Q) (f : P ⟶ Q) :
    IsBoundedProjective (CochainComplex.mappingCone f) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩, h⟩ := hP
  obtain ⟨⟨a', _⟩, ⟨b', _⟩, h'⟩ := hQ
  exact ⟨⟨min (a - 1) a', CochainComplex.isStrictlyGE_mappingCone f a a' _⟩,
    ⟨max (b - 1) b', CochainComplex.isStrictlyLE_mappingCone f b b' _⟩, fun i ↦
      (finiteProjective R).prop_of_iso
        (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp)).symm
        (finiteProjective_biprod (h _) (h' _))⟩

private lemma eulerChar_mappingCone (hP : IsBoundedProjective P) (hQ : IsBoundedProjective Q)
    (f : P ⟶ Q) : eulerChar (CochainComplex.mappingCone f) = -eulerChar P + eulerChar Q :=
  finsum_negOnePow_smul_of_succ_add (fun i ↦
    (cls_congr (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp))).trans
      (cls_biprod (hP.term _) (hQ.term _))) hP.hasFiniteSupport hQ.hasFiniteSupport

/-- In a bounded acyclic complex of finite projective modules, a term is the direct sum of its
cycles and the next cycles, if the latter are projective. -/
private lemma exists_iso_biprod_cycles (hac : P.Acyclic) (i : ℤ)
    (h : finiteProjective R (P.cycles (i + 1))) :
    Nonempty (P.X i ≅ P.cycles i ⊞ P.cycles (i + 1)) :=
  have := h.2
  have hS := P.cyclesShortComplex_shortExact (show (ComplexShape.up ℤ).Rel i (i + 1) by simp)
    (hac (i + 1))
  have : Projective (P.cyclesShortComplex i (i + 1)).X₃ :=
    inferInstanceAs (Projective (P.cycles (i + 1)))
  ⟨hS.splittingOfProjective.isoBinaryBiproduct⟩

private lemma finiteProjective_cycles (hP : IsBoundedProjective P) (hac : P.Acyclic) (i : ℤ) :
    finiteProjective R (P.cycles i) := by
  obtain ⟨-, ⟨b, _⟩, h⟩ := hP
  obtain hi | hi := le_total (b + 1) i
  · exact finiteProjective_of_isZero (.of_mono (P.iCycles i) (P.isZero_of_isStrictlyLE b i hi))
  · induction i, hi using Int.leInductionDown with
    | base =>
      exact finiteProjective_of_isZero (.of_mono (P.iCycles _)
        (P.isZero_of_isStrictlyLE b _ (by lia)))
    | pred i _ hi =>
      rw [show i = i - 1 + 1 by lia] at hi
      obtain ⟨e⟩ := exists_iso_biprod_cycles hac (i - 1) hi
      have := (h (i - 1)).1
      have := (h (i - 1)).2
      let r := biprod.inl ≫ e.inv
      let s := e.hom ≫ biprod.fst
      have hr : r ≫ s = 𝟙 (P.cycles (i - 1)) := by simp [r, s]
      have hrs : s.hom ∘ₗ r.hom = LinearMap.id := congrArg ModuleCat.Hom.hom hr
      exact ⟨.of_surjective s.hom fun x ↦ ⟨r.hom x, DFunLike.congr_fun hrs x⟩,
        .of_split r.hom s.hom hrs⟩

/-- The Euler characteristic of a bounded acyclic complex of finite projective modules is zero. -/
private lemma eulerChar_eq_zero (hP : IsBoundedProjective P) (hac : P.Acyclic) :
    eulerChar P = 0 := by
  have hZ := hP.finiteProjective_cycles hac
  have hfin : Function.HasFiniteSupport fun i : ℤ ↦ (i.negOnePow : ℤ) • cls (P.cycles i) := by
    obtain ⟨⟨a, _⟩, ⟨b, _⟩, -⟩ := hP
    refine (Finset.finite_toSet (Finset.Icc a b)).subset fun i hi ↦ ?_
    rw [Finset.coe_Icc]
    refine ⟨not_lt.mp fun h ↦ hi ?_, not_lt.mp fun h ↦ hi ?_⟩
    · simp [cls_of_isZero (.of_mono (P.iCycles i) (P.isZero_of_isStrictlyGE a i h))]
    · simp [cls_of_isZero (.of_mono (P.iCycles i) (P.isZero_of_isStrictlyLE b i h))]
  refine (finsum_negOnePow_smul_of_succ_add (fun i ↦ ?_) hfin hfin).trans (neg_add_cancel _)
  obtain ⟨e⟩ := exists_iso_biprod_cycles hac i (hZ (i + 1))
  rw [cls_congr e, cls_biprod (hZ i) (hZ (i + 1)), add_comm]

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The Euler characteristic depends only on the object of the derived category. -/
private lemma eulerChar_eq_of_iso (hP : IsBoundedProjective P) (hQ : IsBoundedProjective Q)
    (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj Q) : eulerChar P = eulerChar Q := by
  have := hP.isKProjective
  obtain ⟨f, hf⟩ := CochainComplex.IsKProjective.Q_map_surjective P Q e.hom
  have : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mp (hf ▸ inferInstance)
  have h := (hP.mappingCone hQ f).eulerChar_eq_zero
    ((CochainComplex.quasiIso_iff_acyclic_mappingCone f).mp this)
  rw [hP.eulerChar_mappingCone hQ f] at h
  exact neg_add_eq_zero.mp h

end IsBoundedProjective

/-! ### The Euler characteristic of a perfect object -/

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

private lemma exists_isBoundedProjective {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : IsPerfect K) : ∃ P, IsBoundedProjective P ∧ Nonempty (K ≅ DerivedCategory.Q.obj P) := by
  obtain ⟨P, a, b, ha, hb, hf, hp, e⟩ := hK
  exact ⟨P, ⟨⟨a, ha⟩, ⟨b, hb⟩, fun i ↦ ⟨hf i, hp i⟩⟩, e⟩

/-- The Euler characteristic of a perfect object. -/
private noncomputable def eulerCharPerfect
    (K : {K : DerivedCategory (ModuleCat.{u} R) // IsPerfect K}) : K0 R :=
  eulerChar (exists_isBoundedProjective K.2).choose

private lemma eulerCharPerfect_eq {K : DerivedCategory (ModuleCat.{u} R)} (hK : IsPerfect K)
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : IsBoundedProjective P)
    (e : K ≅ DerivedCategory.Q.obj P) : eulerCharPerfect ⟨K, hK⟩ = eulerChar P :=
  have h := (exists_isBoundedProjective hK).choose_spec
  h.1.eulerChar_eq_of_iso hP (h.2.some.symm ≪≫ e)

private lemma eulerCharPerfect_shift {K : DerivedCategory (ModuleCat.{u} R)} (hK : IsPerfect K)
    (n : ℤ) (hKn : IsPerfect (K⟦n⟧)) :
    eulerCharPerfect ⟨K⟦n⟧, hKn⟩ = (n.negOnePow : ℤ) • eulerCharPerfect ⟨K, hK⟩ := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_isBoundedProjective hK
  rw [eulerCharPerfect_eq hK hP e, ← eulerChar_shift]
  exact eulerCharPerfect_eq hKn (hP.shift n)
    ((shiftFunctor _ n).mapIso e ≪≫ (DerivedCategory.Q.commShiftIso n).symm.app P)

private lemma eulerCharPerfect_triangle (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (hT : T ∈ distTriang _) (h₁ : IsPerfect T.obj₁) (h₂ : IsPerfect T.obj₂)
    (h₃ : IsPerfect T.obj₃) :
    eulerCharPerfect ⟨T.obj₂, h₂⟩ =
      eulerCharPerfect ⟨T.obj₁, h₁⟩ + eulerCharPerfect ⟨T.obj₃, h₃⟩ := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_isBoundedProjective h₁
  obtain ⟨Q, hQ, ⟨e'⟩⟩ := exists_isBoundedProjective h₂
  have := hP.isKProjective
  obtain ⟨f, hf⟩ := CochainComplex.IsKProjective.Q_map_surjective P Q (e.inv ≫ T.mor₁ ≫ e'.hom)
  have hcomm : T.mor₁ ≫ e'.hom = e.hom ≫ DerivedCategory.Q.map f := by simp [hf]
  let e₃ : T.obj₃ ≅ DerivedCategory.Q.obj (CochainComplex.mappingCone f) :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)) hT
      (DerivedCategory.mappingCone_triangle_distinguished f) e e' hcomm)
  rw [eulerCharPerfect_eq h₁ hP e, eulerCharPerfect_eq h₂ hQ e',
    eulerCharPerfect_eq h₃ (hP.mappingCone hQ f) e₃, hP.eulerChar_mappingCone hQ f,
    add_neg_cancel_left]

/-- Perfect complexes over `R` have an Euler characteristic in `K₀(R)`.  It changes by `(-1)ⁿ` under
the shift by `n`, is additive in distinguished triangles, and is the alternating sum of the classes
of the terms of every bounded complex of finite projective modules that represents the object. -/
@[stacks 0AFY, sga "6 0 3.1" "special case"]
public theorem exists_eulerChar_perfect (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    ∃ c : {K : DerivedCategory (ModuleCat.{u} R) // DCAG.Perfect.IsPerfect K} → K0 R,
      (∀ (K : DerivedCategory (ModuleCat.{u} R)) (hK : DCAG.Perfect.IsPerfect K) (n : ℤ),
        ∃ hKn : DCAG.Perfect.IsPerfect (K⟦n⟧),
          c ⟨K⟦n⟧, hKn⟩ = (n.negOnePow : ℤ) • c ⟨K, hK⟩) ∧
      (∀ (T : Triangle (DerivedCategory (ModuleCat.{u} R))),
        T ∈ distTriang (DerivedCategory (ModuleCat.{u} R)) →
        ∀ (h₁ : DCAG.Perfect.IsPerfect T.obj₁) (h₂ : DCAG.Perfect.IsPerfect T.obj₂)
          (h₃ : DCAG.Perfect.IsPerfect T.obj₃),
          c ⟨T.obj₂, h₂⟩ = c ⟨T.obj₁, h₁⟩ + c ⟨T.obj₃, h₃⟩) ∧
      (∀ (K : DerivedCategory (ModuleCat.{u} R)) (hK : DCAG.Perfect.IsPerfect K)
        (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ),
        P.IsStrictlyGE a → P.IsStrictlyLE b →
        (hfinite : ∀ i : ℤ, Module.Finite R (P.X i)) →
        (hprojective : ∀ i : ℤ, Module.Projective R (P.X i)) →
        Nonempty (K ≅ DerivedCategory.Q.obj P) →
        c ⟨K, hK⟩ = ∑ i ∈ Finset.Icc a b,
          (i.negOnePow : ℤ) • K0.mk
            ({ carrier := P.X i, finite := hfinite i, projective := hprojective i } :
              FGProj R)) := by
  refine ⟨eulerCharPerfect, fun K hK n ↦ ?_, eulerCharPerfect_triangle,
    fun K hK P a b hGE hLE hf hp ⟨e⟩ ↦ ?_⟩
  · have hKn : IsPerfect (K⟦n⟧) := ObjectProperty.le_shift IsPerfect n K hK
    exact ⟨hKn, eulerCharPerfect_shift hK n hKn⟩
  · rw [eulerCharPerfect_eq hK ⟨⟨a, hGE⟩, ⟨b, hLE⟩, fun i ↦ ⟨hf i, hp i⟩⟩ e, eulerChar_eq_sum P a b]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [cls_eq_mk _ (hf i) (hp i)]

end K0
