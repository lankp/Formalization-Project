/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycles

/-!
# Adjoining variables which kill an infinite sequence of cycles

Let $A$ be a strictly graded-commutative differential graded algebra and $z = z_0, z_1, \dots$ a
sequence of homogeneous cycles.  The algebra $A\langle X \mid \partial(X) = z\rangle$ is the colimit
of its stages $A\langle x_0, \dots, x_{k-1}\rangle$, and its homology is the colimit of theirs.  If
$H(A) \to H(A\langle X\rangle)$ is surjective, so are the maps from $H(A)$ to the homology of the
stages, provided Nakayama's lemma applies to the classes of degree zero and these vanish in the
stages of large index.

## Main definitions

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `adjoinStage`: the stages.
* `adjoinSequence`: the algebra $A\langle X \mid \partial(X) = z\rangle$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `homologyMap_adjoinSequence_surjective`, `homologyMap_adjoinSequence_eq_zero_iff`,
  `exists_stageHomologyMap_mem_range`: the homology of the colimit and of the stages.
* `homologyMap_adjoinStage_surjective`: the surjectivity for the stages.
* `exists_forall_hom_mem_range`: if $H_0(A)$ is Noetherian, the classes of degree zero of large
  index vanish in the stages.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1 and Proposition 6.1.7.

## Tags

Tate resolution, divided power variable, exterior variable, direct limit
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R] {A : StrictCommDGAlgebra.{u, v} R} (z : ℕ → A.HomogeneousCycle)

/-! ### The stages -/

/-- The algebra $A\langle x_0, \dots, x_{k-1} \mid \partial x_j = z_j\rangle$, for a sequence of
cycles $z_0, z_1, \dots$ -/
noncomputable def adjoinStage : ℕ → A.Under
  | 0 => Under.refl A
  | k + 1 => (adjoinStage k).adjoin (z k)

/-- The stage $A\langle x_0,\dots,x_{k-1}\rangle$ is the algebra obtained by adjoining the variables
for the finite sequence $z_0,\dots,z_{k-1}$. -/
theorem adjoinStage_eq (k : ℕ) : adjoinStage z k = A.adjoinCycles ((List.range k).map z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, adjoinCycles_concat,
      adjoinStage, ih]

/-- The inclusion of a stage in the next one, as an algebra over the stage. -/
noncomputable def adjoinStageStep (k : ℕ) : (adjoinStage z k).algebra.Under :=
  (adjoinStage z k).algebra.adjoinCycle ((adjoinStage z k).mapCycle (z k))

/-- The stage $k+1$ is the algebra obtained from the stage `k` by adjoining the variable killing the
image of $z_k$, regarded as an algebra over `A`. -/
theorem adjoinStage_succ (k : ℕ) :
    adjoinStage z (k + 1) = (adjoinStage z k).comp (adjoinStageStep z k) :=
  rfl

/-- The inclusion of a stage in the next one. -/
noncomputable def adjoinStageMap (k : ℕ) :
    (adjoinStage z k).algebra.carrier →ₐ[R] (adjoinStage z (k + 1)).algebra.carrier :=
  (adjoinStageStep z k).hom

/-- The inclusion of a stage in the next one preserves the degree. -/
theorem adjoinStageMap_mem_grade (k m : ℕ) (x : (adjoinStage z k).algebra.carrier)
    (hx : x ∈ (adjoinStage z k).algebra.grade m) :
    adjoinStageMap z k x ∈ (adjoinStage z (k + 1)).algebra.grade m :=
  (adjoinStageStep z k).map_grade hx

/-- The inclusion of a stage in the next one commutes with the differentials. -/
theorem differential_adjoinStageMap (k : ℕ) (x : (adjoinStage z k).algebra.carrier) :
    (adjoinStage z (k + 1)).algebra.differential (adjoinStageMap z k x) =
      adjoinStageMap z k ((adjoinStage z k).algebra.differential x) :=
  (adjoinStageStep z k).comm x

/-- The inclusion of the stage `k` in the stage $k+1$ is compatible with the maps from `A` to the
two stages. -/
theorem adjoinStageMap_hom (k : ℕ) (a : A.carrier) :
    adjoinStageMap z k ((adjoinStage z k).hom a) = (adjoinStage z (k + 1)).hom a :=
  rfl

/-! ### The colimit -/

/-- The map from a stage to the colimit. -/
noncomputable def adjoinStageInclusion (k : ℕ) :
    (adjoinStage z k).algebra.carrier →ₐ[R]
      (colimit (adjoinStageMap_mem_grade z) (differential_adjoinStageMap z)).carrier :=
  colimitInclusion (fun k ↦ (adjoinStage z k).algebra) (adjoinStageMap z) k

/-- The maps from the stages to the colimit are compatible with the inclusion of a stage in the next
one. -/
theorem adjoinStageInclusion_adjoinStageMap (k : ℕ) (x : (adjoinStage z k).algebra.carrier) :
    adjoinStageInclusion z (k + 1) (adjoinStageMap z k x) = adjoinStageInclusion z k x :=
  colimitInclusion_step _ (adjoinStageMap z) k x

/-- The algebra $A\langle X \mid \partial(X) = z\rangle$ over `A`, for a sequence of cycles
$z = z_0, z_1, \dots$: the colimit of the algebras $A\langle x_0, \dots, x_{k-1}\rangle$
([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinSequence : A.Under where
  algebra := colimit (adjoinStageMap_mem_grade z) (differential_adjoinStageMap z)
  hom := adjoinStageInclusion z 0
  map_grade ha := colimitInclusion_mem_grade (adjoinStageMap_mem_grade z) ha
  comm a := colimitDifferential_inclusion (differential_adjoinStageMap z) 0 a

/-- The map from `A` to a stage followed by the map to the colimit is the map from `A` to
$A\langle X\mid\partial(X)=z\rangle$. -/
theorem adjoinStageInclusion_hom (k : ℕ) (a : A.carrier) :
    adjoinStageInclusion z k ((adjoinStage z k).hom a) = (adjoinSequence z).hom a := by
  induction k with
  | zero => rfl
  | succ k ih => exact (adjoinStageInclusion_adjoinStageMap z k _).trans ih

/-- The map on homology from a stage to a later one. -/
noncomputable def stageHomologyMap {k m : ℕ} (h : k ≤ m) (n : ℕ) :
    (adjoinStage z k).algebra.homology n →ₗ[R] (adjoinStage z m).algebra.homology n :=
  gradeHomologyMap _ _ _ _
    (chainMap (fun k ↦ (adjoinStage z k).algebra) (adjoinStageMap z) k m h).toLinearMap n n
    (fun _ hx _ ↦ chainMap_mem_grade (adjoinStageMap_mem_grade z) h hx)
    (fun x _ hdx ↦ (differential_chainMap (differential_adjoinStageMap z) h x).trans
      ((congrArg _ hdx).trans (map_zero _)))
    fun y hy ↦ ⟨_, chainMap_mem_grade (adjoinStageMap_mem_grade z) h hy,
      differential_chainMap (differential_adjoinStageMap z) h y⟩

/-- The map on homology from a stage to itself is the identity. -/
theorem stageHomologyMap_self (k n : ℕ) (y : (adjoinStage z k).algebra.homology n) :
    stageHomologyMap z le_rfl n y = y := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine congrArg Submodule.Quotient.mk (gradeCycles.ext ?_)
  exact DFunLike.congr_fun (chainMap_self _ (adjoinStageMap z) k) _

/-- For $k\le m$, the map on homology from the stage `k` to the stage $m+1$ is the map to the stage
`m` followed by the map from the stage `m` to the next one. -/
theorem stageHomologyMap_succ {k m : ℕ} (h : k ≤ m) (n : ℕ)
    (y : (adjoinStage z k).algebra.homology n) :
    stageHomologyMap z (h.trans m.le_succ) n y =
      (adjoinStageStep z m).homologyMap n (stageHomologyMap z h n y) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine congrArg Submodule.Quotient.mk (gradeCycles.ext ?_)
  exact DFunLike.congr_fun (chainMap_succ _ (adjoinStageMap z) h) _

/-- For $k\le m$, the inclusion of the stage `k` in the stage `m` is compatible with the maps from
`A` to the two stages. -/
theorem chainMap_adjoinStage_hom {k m : ℕ} (h : k ≤ m) (a : A.carrier) :
    chainMap (fun k ↦ (adjoinStage z k).algebra) (adjoinStageMap z) k m h
      ((adjoinStage z k).hom a) = (adjoinStage z m).hom a := by
  induction h with
  | refl => rw [chainMap_self, AlgHom.id_apply]
  | step h ih =>
    rw [chainMap_succ _ _ h, AlgHom.comp_apply, ih, adjoinStageMap_hom]

/-- If the class of a cycle `y` of a stage comes from $H(A)$ in the colimit, it comes from $H(A)$
in a later stage. -/
theorem exists_stageHomologyMap_mem_range {n k : ℕ}
    (h : Function.Surjective ((adjoinSequence z).homologyMap n))
    (y : (adjoinStage z k).algebra.homology n) :
    ∃ m, ∃ hm : k ≤ m, stageHomologyMap z hm n y ∈
      LinearMap.range ((adjoinStage z m).homologyMap n) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let Y : gradeCycles (adjoinSequence z).algebra.grade (adjoinSequence z).algebra.differential n :=
    gradeCycles.ofMem _ _ (adjoinStageInclusion z k ((y : _) : (adjoinStage z k).algebra.carrier))
      (colimitInclusion_mem_grade (adjoinStageMap_mem_grade z) (gradeCycles.coe_mem y))
      ((colimitDifferential_inclusion (differential_adjoinStageMap z) k _).trans
        ((congrArg _ (gradeCycles.differential_coe y)).trans (map_zero _)))
  obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk Y)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨e, ⟨k', e, he, rfl⟩, hde⟩ := (gradeHomology_mk_eq_mk_iff _ _ _ _).1 hx
  have key : adjoinStageInclusion z k' ((adjoinStage z k').algebra.differential e) =
      adjoinStageInclusion z k ((adjoinStage z k).hom ((a : A.grade n) : A.carrier) -
        ((y : (adjoinStage z k).algebra.grade n) : (adjoinStage z k).algebra.carrier)) :=
    hde.trans (Eq.trans (congrArg₂ (· - ·) (adjoinStageInclusion_hom z k _).symm rfl)
      (map_sub (adjoinStageInclusion z k) _ _).symm)
  obtain ⟨m, hk', hk, h0⟩ := exists_chainMap_eq _ _ key
  refine ⟨m, hk, Submodule.Quotient.mk a, (gradeHomology_mk_eq_mk_iff _ _ _ _).2 ⟨_,
    chainMap_mem_grade (adjoinStageMap_mem_grade z) hk' he, ?_⟩⟩
  refine (differential_chainMap (differential_adjoinStageMap z) hk' _).trans (h0.trans ?_)
  exact (map_sub _ _ _).trans (congrArg (· - _) (chainMap_adjoinStage_hom z hk _))

/-- If the maps from $H(A)$ to the homology of the stages are surjective, so is the map to the
homology of the colimit. -/
theorem homologyMap_adjoinSequence_surjective {n : ℕ}
    (h : ∀ k, Function.Surjective ((adjoinStage z k).homologyMap n)) :
    Function.Surjective ((adjoinSequence z).homologyMap n) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨k, x, hx, hxy⟩ := gradeCycles.coe_mem y
  have hdx : adjoinStageInclusion z k ((adjoinStage z k).algebra.differential x) =
      adjoinStageInclusion z k 0 :=
    ((congrArg (adjoinSequence z).algebra.differential hxy).trans
      (gradeCycles.differential_coe y)).trans (map_zero _).symm
  obtain ⟨m, hm, hm', h0⟩ := exists_chainMap_eq _ _ hdx
  have hxm := chainMap_mem_grade (adjoinStageMap_mem_grade z) hm hx
  have hdxm := (differential_chainMap (differential_adjoinStageMap z) hm x).trans
    (h0.trans (map_zero _))
  obtain ⟨a, ha⟩ := h m (Submodule.Quotient.mk (gradeCycles.ofMem _ _ _ hxm hdxm))
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨e, he, hde⟩ := (gradeHomology_mk_eq_mk_iff _ _ _ _).1 ha
  refine ⟨Submodule.Quotient.mk a, (gradeHomology_mk_eq_mk_iff _ _ _ _).2
    ⟨adjoinStageInclusion z m e, colimitInclusion_mem_grade (adjoinStageMap_mem_grade z) he, ?_⟩⟩
  refine (congrArg (adjoinStageInclusion z m) hde).trans ((map_sub _ _ _).trans ?_)
  exact congrArg₂ (· - ·) (adjoinStageInclusion_hom z m _)
    ((colimitInclusion_chainMap _ (adjoinStageMap z) hm x).trans hxy)

/-- A class of $H(A)$ is zero in the homology of the colimit if and only if it is zero in the
homology of a stage. -/
theorem homologyMap_adjoinSequence_eq_zero_iff {n : ℕ} (x : A.homology n) :
    (adjoinSequence z).homologyMap n x = 0 ↔ ∃ k, (adjoinStage z k).homologyMap n x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  constructor
  · intro h
    obtain ⟨e, ⟨k, e, he, rfl⟩, hde⟩ := (gradeHomology_mk_eq_zero_iff _ _ _).1 h
    obtain ⟨m, hm, h0m, h0⟩ := exists_chainMap_eq (n' := 0)
      (x := (adjoinStage z k).algebra.differential e) (x' := ((x : A.grade n) : A.carrier)) _
      (adjoinStageMap z) hde
    exact ⟨m, (gradeHomology_mk_eq_zero_iff _ _ _).2 ⟨_,
      chainMap_mem_grade (adjoinStageMap_mem_grade z) hm he,
      (differential_chainMap (differential_adjoinStageMap z) hm _).trans
        (h0.trans (chainMap_adjoinStage_hom z h0m _))⟩⟩
  · rintro ⟨k, h⟩
    obtain ⟨e, he, hde⟩ := (gradeHomology_mk_eq_zero_iff _ _ _).1 h
    exact (gradeHomology_mk_eq_zero_iff _ _ _).2 ⟨adjoinStageInclusion z k e,
      colimitInclusion_mem_grade (adjoinStageMap_mem_grade z) he,
      (congrArg (adjoinStageInclusion z k) hde).trans (adjoinStageInclusion_hom z k _)⟩

/-! ### Surjectivity for the stages -/

namespace Under

variable {C : A.Under} {y : A.HomogeneousCycle}

/-- Let `y` be a cycle of positive degree and suppose that the classes of degree less than `n` of
`C` and of $C\langle x\rangle$ come from $H(A)$. A class of $H_n(C)$ comes from $H(A)$ if its image
in $H_n(C\langle x\rangle)$ does. -/
theorem mem_range_homologyMap_of_adjoinCycle (hy : 0 < y.degree) {n : ℕ}
    (hC : ∀ m < n, Function.Surjective (C.homologyMap m))
    (hCy : ∀ m < n, Function.Surjective ((C.adjoin y).homologyMap m))
    {c : C.algebra.homology n} (hc : (C.algebra.adjoinCycle (C.mapCycle y)).homologyMap n c ∈
      LinearMap.range ((C.adjoin y).homologyMap n)) :
    c ∈ LinearMap.range (C.homologyMap n) := by
  obtain ⟨x, hx⟩ := hc
  rw [homologyMap_adjoin_apply] at hx
  have := ker_homologyMap_adjoinCycle_le C y hy hC hCy (x := c - C.homologyMap n x)
    (by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hx.symm)
  simpa using add_mem this (LinearMap.mem_range_self (C.homologyMap n) x)

/-- Let `y` be a cycle of even degree. If the image in $H_n(C\langle x\rangle)$ of a class `c` of
$H_n(C)$ comes from $H(A)$, then `c` is the sum of a class which comes from $H(A)$ and of a multiple
of the class of `y`. -/
theorem mem_range_homologyMap_sup_of_adjoinCycle (hy : Even y.degree) {n : ℕ}
    {c : C.algebra.homology n} (hc : (C.algebra.adjoinCycle (C.mapCycle y)).homologyMap n c ∈
      LinearMap.range ((C.adjoin y).homologyMap n)) :
    c ∈ LinearMap.range (C.homologyMap n) ⊔ C.algebra.classRange (C.mapCycle y) n := by
  obtain ⟨x, hx⟩ := hc
  rw [homologyMap_adjoin_apply] at hx
  refine Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, c - C.homologyMap n x, ?_, add_sub_cancel _ _⟩
  rw [← ker_homologyMap_adjoinCycle_of_even (z := C.mapCycle y) hy, LinearMap.mem_ker, map_sub,
    sub_eq_zero]
  exact hx.symm

end Under

variable {z}

/-- Suppose that the map from $H(A)$ to the homology of $A\langle x_0, x_1, \dots\rangle$ is
surjective, that Nakayama's lemma holds for the classes of degree zero, and that those of large
index vanish in the stages. Then the maps from $H(A)$ to the homology of the stages are
surjective. -/
theorem homologyMap_adjoinStage_surjective
    (hN : ∀ k, (z k).degree = 0 → ∀ n, LinearMap.range ((adjoinStage z k).homologyMap n) ⊔
      (adjoinStage z k).algebra.classRange ((adjoinStage z k).mapCycle (z k)) n = ⊤ →
      LinearMap.range ((adjoinStage z k).homologyMap n) = ⊤)
    {K : ℕ} (hK : ∀ k ≥ K, (z k).degree = 0 → (adjoinStage z k).hom (z k).val ∈
      LinearMap.range (adjoinStage z k).algebra.differential)
    (h : ∀ n, Function.Surjective ((adjoinSequence z).homologyMap n)) (k n : ℕ) :
    Function.Surjective ((adjoinStage z k).homologyMap n) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    have hlarge (k : ℕ) (hk : K ≤ k) : Function.Surjective ((adjoinStage z k).homologyMap n) := by
      intro y
      obtain ⟨m, hm, hy⟩ := exists_stageHomologyMap_mem_range z (h n) y
      suffices hdown : ∀ j, ∀ hj : k ≤ j, j ≤ m → stageHomologyMap z hj n y ∈
          LinearMap.range ((adjoinStage z j).homologyMap n) by
        exact LinearMap.mem_range.1 (stageHomologyMap_self z k n y ▸ hdown k le_rfl hm)
      intro j hj hjm
      induction hjm using Nat.decreasingInduction with
      | self => exact hy
      | of_succ j hjm ihj =>
        have hj' := ihj (hj.trans j.le_succ)
        rw [stageHomologyMap_succ z hj] at hj'
        rcases Nat.eq_zero_or_pos (z j).degree with h0 | h0
        · have := Under.mem_range_homologyMap_sup_of_adjoinCycle (h0 ▸ Even.zero) hj'
          rwa [classRange_eq_bot_of_mem_range (hK j (hk.trans hj) h0), sup_bot_eq] at this
        · exact Under.mem_range_homologyMap_of_adjoinCycle h0 (fun m hm ↦ ih m hm j)
            (fun m hm ↦ ih m hm (j + 1)) hj'
    rcases le_total K k with hk | hk
    · exact hlarge k hk
    · induction hk using Nat.decreasingInduction with
      | self => exact hlarge K le_rfl
      | of_succ k hk ihk =>
        rcases Nat.eq_zero_or_pos (z k).degree with h0 | h0
        · refine LinearMap.range_eq_top.1 (hN k h0 n (eq_top_iff.2 fun y _ ↦ ?_))
          exact Under.mem_range_homologyMap_sup_of_adjoinCycle (h0 ▸ Even.zero) (ihk _)
        · exact fun y ↦ Under.mem_range_homologyMap_of_adjoinCycle h0 (fun m hm ↦ ih m hm k)
            (fun m hm ↦ ih m hm (k + 1)) (ihk _)

variable (z) in
/-- If $H_0(A)$ is Noetherian, the classes of degree zero of large index vanish in the stages: the
ideals of $H_0(A)$ generated by the classes of degree zero of $z_0, \dots, z_{k-1}$ become
stationary. -/
theorem exists_forall_hom_mem_range [IsNoetherian R (A.homology 0)] :
    ∃ K, ∀ k ≥ K, (z k).degree = 0 → (adjoinStage z k).hom (z k).val ∈
      LinearMap.range (adjoinStage z k).algebra.differential := by
  have hmono : Monotone fun k ↦ LinearMap.ker ((adjoinStage z k).homologyMap 0) :=
    monotone_nat_of_le_succ fun k x hx ↦
      ((adjoinStage z k).homologyMap_adjoin_apply (z k) x).trans
        ((congrArg ((adjoinStageStep z k).homologyMap 0) (LinearMap.mem_ker.1 hx)).trans
          (map_zero ((adjoinStageStep z k).homologyMap 0)))
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨_, hmono⟩
  refine ⟨K, fun k hk h0 ↦ ?_⟩
  let x : A.homology 0 := Submodule.Quotient.mk
    (gradeCycles.ofMem A.grade A.differential (z k).val (h0 ▸ (z k).mem_grade)
      (z k).differential_eq_zero)
  have hx : x ∈ LinearMap.ker ((adjoinStage z (k + 1)).homologyMap 0) := by
    refine ((adjoinStage z k).homologyMap_adjoin_apply (z k) x).trans
      ((LinearMap.mem_ker (f := (adjoinStageStep z k).homologyMap 0)).1
        (classRange_le_ker_homologyMap_adjoinCycle 0
        ((mk_mem_mulClassRange_iff _).2 ⟨1, ?_, ?_, 0, zero_mem _, ?_⟩)))
    · exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := (adjoinStage z k).algebra.grade)
        SetLike.GradedOne.one_mem
    · rw [mul_one]
      exact h0 ▸ ((adjoinStage z k).mapCycle (z k)).mem_grade
    · rw [mul_one, map_zero]
      exact add_zero ((adjoinStage z k).mapCycle (z k)).val
  have hx' : x ∈ LinearMap.ker ((adjoinStage z k).homologyMap 0) :=
    ((hK (k + 1) (hk.trans k.le_succ)).symm.trans (hK k hk)).le hx
  obtain ⟨e, -, he⟩ := (gradeHomology_mk_eq_zero_iff _ _ _).1 (LinearMap.mem_ker.1 hx')
  exact ⟨e, he⟩

end StrictCommDGAlgebra

end DividedPowers.TateResolution
