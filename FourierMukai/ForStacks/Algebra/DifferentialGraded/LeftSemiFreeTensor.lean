/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.SubmoduleComplex
public import FourierMukai.ForStacks.Algebra.DifferentialGraded.LeftSemiFree
public import FourierMukai.Tags.Attribute
public import StacksFrontier.Algebra.DifferentialGraded.Module.AdmissibleQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyP

/-!
# Tensor products with a semi-free module preserve quasi-isomorphisms

Let `A` be a differential graded algebra which vanishes in positive (cohomological) degrees, `F` a
semi-free left differential graded `A`-module and $\beta\colon V\to V'$ a quasi-isomorphism of right
differential graded `A`-modules.  Then $\beta\otimes_AF$ is a quasi-isomorphism
([Avr98, Proposition 1.3.2]).

## Main definitions

* `DifferentialGraded.tensorMapRight`: the map $\beta\otimes_AF$.

## Main results

* `DifferentialGraded.LeftModule.IsSemiFree.quasiIso_tensorMapRight`: [Avr98, Proposition 1.3.2] for
  the tensor product.

## Implementation notes

The proof is by induction along the submodules $F^k$ spanned by the basis elements of degree at
least `k`: the five lemma for the exact sequences
$0\to V\otimes_AF^{k+1}\to V\otimes_AF^k\to V\otimes_A\overline{F^k}\to0$, and the union.

The tensor product is AxiomMath's `tensorComplex V F` (Stacks, Tag 09LL).  The complexes
$V\otimes_AF^k$ and $V\otimes_A\overline{F^k}$ are taken in the coordinates of `LeftSemiFree`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.3.2.

## Tags

differential graded module, semi-free, tensor product, quasi-isomorphism
-/

@[expose] public section

universe u

open CategoryTheory DirectSum

namespace DifferentialGraded

namespace LeftModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R} {F : LeftModule A}
  {Λ : Type u} {deg : Λ → ℤ} (b : Module.Basis Λ A.A F.M)
  (V V' : DifferentialGradedModule.{u, u, u} A)

/-- The elements of degree `n` of $V\otimes_AF^k$ in coordinates: those with coordinates zero at the
basis elements of degree less than `k`. -/
def coordsFiltration (deg : Λ → ℤ) (k n : ℤ) : Submodule R (Λ →₀ V.M) where
  carrier := {c | c ∈ coordsGrading V deg n ∧ ∀ l, deg l < k → c l = 0}
  add_mem' hc hc' := ⟨add_mem hc.1 hc'.1, fun l hl ↦ by
    rw [Finsupp.add_apply, hc.2 l hl, hc'.2 l hl, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ rfl⟩
  smul_mem' r _ hc := ⟨Submodule.smul_mem _ r hc.1, fun l hl ↦ by
    rw [Finsupp.smul_apply, hc.2 l hl, smul_zero]⟩

/-- The elements of degree `n` of $V\otimes_A\overline{F^k}$ in coordinates: those with coordinates
zero at the basis elements of degree different from `k`. -/
def coordsLayer (deg : Λ → ℤ) (k n : ℤ) : Submodule R (Λ →₀ V.M) where
  carrier := {c | c ∈ coordsGrading V deg n ∧ ∀ l, deg l ≠ k → c l = 0}
  add_mem' hc hc' := ⟨add_mem hc.1 hc'.1, fun l hl ↦ by
    rw [Finsupp.add_apply, hc.2 l hl, hc'.2 l hl, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ rfl⟩
  smul_mem' r _ hc := ⟨Submodule.smul_mem _ r hc.1, fun l hl ↦ by
    rw [Finsupp.smul_apply, hc.2 l hl, smul_zero]⟩

variable {V}

/-- Let `A` vanish in positive degrees.  The differential of $v\otimes e_\lambda$, at the
coordinates of degree at most $|e_\lambda|$, is $dv\otimes e_\lambda$. -/
theorem coordsD_single_apply (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) {l m : Λ} (hlm : deg m ≤ deg l) (v : V.M) :
    coordsD b V (Finsupp.single l v) m = Finsupp.single l (V.d v) m := by
  induction v using DirectSum.Decomposition.inductionOn V.grading with
  | zero => simp
  | add v v' hv hv' =>
    rw [Finsupp.single_add, map_add, Finsupp.add_apply, hv, hv', map_add, Finsupp.single_add,
      Finsupp.add_apply]
  | @homogeneous p v =>
    have h : b.repr (F.d (b l)) m = 0 := by
      by_contra h
      exact hlm.not_gt (lt_of_repr_d_ne_zero b hA hb h)
    rw [coordsD_single b V l v.2, Finsupp.add_apply, Finsupp.smul_apply, tensorCoords_apply, h,
      MulOpposite.op_zero, zero_smul, smul_zero, add_zero]

/-- Let `A` vanish in positive degrees, and let `c` have coordinates zero at the basis elements of
degree less than `k`.  At a basis element $e_m$ of degree at most `k` the coordinate of the
differential of `c` is $\partial(c_m)$. -/
theorem coordsD_apply_of_forall_lt (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) {k : ℤ} {c : Λ →₀ V.M} (hc : ∀ l, deg l < k → c l = 0)
    {m : Λ} (hm : deg m ≤ k) : coordsD b V c m = V.d (c m) := by
  classical
  conv_lhs => rw [← c.sum_single]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  have key (l : Λ) (hl : l ∈ c.support) :
      coordsD b V (Finsupp.single l (c l)) m = Finsupp.single l (V.d (c l)) m :=
    coordsD_single_apply b hA hb (hm.trans (not_lt.1 fun h ↦
      Finsupp.mem_support_iff.1 hl (hc l h))) _
  rw [Finset.sum_congr rfl key]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]

/-- If `A` vanishes in positive degrees and each $e_\lambda$ is homogeneous of degree `deg λ`, the
differential of $V\otimes_AF$ in coordinates maps the elements of degree `n` of $V\otimes_AF^k$ to
elements of degree `n + 1` of $V\otimes_AF^k$. -/
theorem coordsD_mem_filtration (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) (k n : ℤ) (c : Λ →₀ V.M)
    (hc : c ∈ coordsFiltration V deg k n) :
    coordsD b V c ∈ coordsFiltration V deg k (n + 1) :=
  ⟨coordsD_mem b hb hc.1, fun m hm ↦ by
    rw [coordsD_apply_of_forall_lt b hA hb hc.2 hm.le, hc.2 m hm, map_zero]⟩

variable (V)

/-- The complex $V\otimes_AF^k$ in coordinates. -/
noncomputable def filtrationComplex (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) (k : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.ofEndomorphism (coordsD b V) (coordsFiltration V deg k)
    (coordsD_mem_filtration b hA hb k) fun _ c _ ↦ coordsD_coordsD b V hb c

/-- The differential of $V\otimes_A\overline{F^k}$ in coordinates. -/
noncomputable def layerD : (Λ →₀ V.M) →ₗ[R] (Λ →₀ V.M) :=
  Finsupp.mapRange.linearMap V.d

/-- The differential of $V\otimes_A\overline{F^k}$ is the differential of `V` in each coordinate. -/
@[simp]
theorem layerD_apply (c : Λ →₀ V.M) (l : Λ) : layerD V c l = V.d (c l) :=
  rfl

/-- The complex $V\otimes_A\overline{F^k}$ in coordinates. -/
noncomputable def layerComplex (deg : Λ → ℤ) (k : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.ofEndomorphism (layerD V) (coordsLayer V deg k)
    (fun n c hc ↦ ⟨mem_coordsGrading_iff.2 fun l ↦ by
      have := V.d_mem _ _ (mem_coordsGrading_iff.1 hc.1 l)
      rwa [show n - deg l + 1 = n + 1 - deg l by ring] at this,
      fun l hl ↦ by rw [layerD_apply, hc.2 l hl, map_zero]⟩)
    fun _ c _ ↦ Finsupp.ext fun l ↦ LinearMap.congr_fun V.d_comp_d (c l)

variable {V V'}

/-- The map induced on coordinates by a homomorphism $\beta\colon V\to V'$. -/
noncomputable def coordsMap (Λ : Type u) (β : V ⟶ V') : (Λ →₀ V.M) →ₗ[R] (Λ →₀ V'.M) :=
  Finsupp.mapRange.linearMap β.toFun

/-- The map induced on coordinates by $\beta\colon V\to V'$ is $\beta$ in each coordinate. -/
@[simp]
theorem coordsMap_apply (β : V ⟶ V') (c : Λ →₀ V.M) (l : Λ) :
    coordsMap Λ β c l = β.toFun (c l) :=
  rfl

/-- The map induced on coordinates by $\beta\colon V\to V'$ sends the coordinates of $v\otimes f$ to
those of $\beta(v)\otimes f$. -/
theorem coordsMap_tensorCoords (β : V ⟶ V') (v : V.M) (f : F.M) :
    coordsMap Λ β (tensorCoords b V v f) = tensorCoords b V' (β.toFun v) f :=
  Finsupp.ext fun l ↦ by
    rw [coordsMap_apply, tensorCoords_apply, tensorCoords_apply, β.map_smul]

/-- If each $e_\lambda$ is homogeneous, the map induced on coordinates by $\beta\colon V\to V'$
commutes with the differentials of $V\otimes_AF$ and $V'\otimes_AF$. -/
theorem coordsMap_coordsD (hb : ∀ l, b l ∈ F.grading (deg l)) (β : V ⟶ V') (c : Λ →₀ V.M) :
    coordsMap Λ β (coordsD b V c) = coordsD b V' (coordsMap Λ β c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single l v =>
    induction v using DirectSum.Decomposition.inductionOn V.grading with
    | zero => simp
    | add v v' hv hv' => simp only [Finsupp.single_add, map_add, hv, hv']
    | @homogeneous p v =>
      have hd : β.toFun (V.d v) = V'.d (β.toFun v) := LinearMap.congr_fun β.map_d _
      rw [← tensorCoords_basis b V, coordsD_tensorCoords b V hb v.2, map_add, map_zsmul,
        coordsMap_tensorCoords, coordsMap_tensorCoords, coordsMap_tensorCoords,
        coordsD_tensorCoords b V' hb (β.map_grading p v v.2), hd]

/-- The map induced on coordinates by $\beta\colon V\to V'$ preserves the degree. -/
theorem coordsMap_mem_grading (β : V ⟶ V') {n : ℤ} {c : Λ →₀ V.M}
    (hc : c ∈ coordsGrading V deg n) : coordsMap Λ β c ∈ coordsGrading V' deg n :=
  mem_coordsGrading_iff.2 fun l ↦ β.map_grading _ _ (mem_coordsGrading_iff.1 hc l)

/-- The map $\beta\otimes_AF^k$ in coordinates. -/
noncomputable def filtrationMap (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) (β : V ⟶ V') (k : ℤ) :
    filtrationComplex b V hA hb k ⟶ filtrationComplex b V' hA hb k :=
  CochainComplex.ofEndomorphismMap (coordsMap Λ β)
    (fun _ _ hc ↦ ⟨coordsMap_mem_grading β hc.1, fun l hl ↦ by
      rw [coordsMap_apply, hc.2 l hl, map_zero]⟩)
    fun _ c _ ↦ coordsMap_coordsD b hb β c

/-- The map $\beta\otimes_A\overline{F^k}$ in coordinates. -/
noncomputable def layerMap (deg : Λ → ℤ) (β : V ⟶ V') (k : ℤ) :
    layerComplex V deg k ⟶ layerComplex V' deg k :=
  CochainComplex.ofEndomorphismMap (coordsMap Λ β)
    (fun _ _ hc ↦ ⟨coordsMap_mem_grading β hc.1, fun l hl ↦ by
      rw [coordsMap_apply, hc.2 l hl, map_zero]⟩)
    fun _ c _ ↦ Finsupp.ext fun l ↦ LinearMap.congr_fun β.map_d (c l)

/-- The map $\beta\otimes_A\overline{F^k}$ is a quasi-isomorphism if `β` is one: the module
$\overline{F^k}$ is $\bigoplus_\lambda Ae_\lambda$ with $\partial(e_\lambda)=0$. -/
private theorem quasiIso_layerMap {β : V ⟶ V'} (hβ : DifferentialGradedModule.IsQuasiIsomorphism β)
    (k : ℤ) : QuasiIso (layerMap deg β k) := by
  have hdeg (n : ℤ) (l : Λ) : n + 1 - deg l - 1 = n - deg l := by ring
  refine CochainComplex.quasiIso_ofEndomorphismMap_iff.2 ⟨fun n c hc hc0 y hy hyc ↦ ?_,
    fun n y hy hy0 ↦ ?_⟩
  · have hcl := mem_coordsGrading_iff.1 hc.1
    have hyl := mem_coordsGrading_iff.1 hy.1
    have h (l : Λ) : ∃ z ∈ V.grading (n - deg l), V.d z = c l ∧ (c l = 0 → z = 0) := by
      by_cases hl : c l = 0
      · exact ⟨0, zero_mem _, by rw [map_zero, hl], fun _ ↦ rfl⟩
      · obtain ⟨z, hz, hzc⟩ := (hβ (n + 1 - deg l)).2 (c l) (hcl l) (DFunLike.congr_fun hc0 l)
          ⟨y l, by rw [hdeg]; exact hyl l, DFunLike.congr_fun hyc l⟩
        exact ⟨z, hdeg n l ▸ hz, hzc, fun h ↦ absurd h hl⟩
    choose z hz hzc hz0 using h
    refine ⟨Finsupp.onFinset c.support z fun l hl ↦ Finsupp.mem_support_iff.2 fun h ↦
      hl (hz0 l h), ⟨mem_coordsGrading_iff.2 hz, fun l hl ↦ hz0 l (hc.2 l hl)⟩, Finsupp.ext hzc⟩
  · have h (l : Λ) : ∃ x ∈ V.grading (n + 1 - deg l), V.d x = 0 ∧ ∃ z ∈ V'.grading (n - deg l),
        V'.d z = y l - β.toFun x ∧ (y l = 0 → x = 0 ∧ z = 0) := by
      by_cases hl : y l = 0
      · exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by simp [hl], fun _ ↦ ⟨rfl, rfl⟩⟩
      · obtain ⟨x, hx, hx0, z, hz, hzy⟩ := (hβ (n + 1 - deg l)).1 (y l)
          (mem_coordsGrading_iff.1 hy.1 l)
          (DFunLike.congr_fun hy0 l)
        exact ⟨x, hx, hx0, z, hdeg n l ▸ hz, hzy, fun h ↦ absurd h hl⟩
    choose x hx hx0 z hz hzy hxz using h
    exact ⟨Finsupp.onFinset y.support x fun l hl ↦ Finsupp.mem_support_iff.2 fun h ↦
      hl (hxz l h).1,
      ⟨mem_coordsGrading_iff.2 hx, fun l hl ↦ (hxz l (hy.2 l hl)).1⟩, Finsupp.ext hx0,
      Finsupp.onFinset y.support z fun l hl ↦ Finsupp.mem_support_iff.2 fun h ↦ hl (hxz l h).2,
      ⟨mem_coordsGrading_iff.2 hz, fun l hl ↦ (hxz l (hy.2 l hl)).2⟩, Finsupp.ext hzy⟩

/-- The projection of an element of $V\otimes_AF$ onto its coordinates at the basis elements of
degree `k`. -/
noncomputable def layerProj (R : Type u) [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    (deg : Λ → ℤ) (k : ℤ) : (Λ →₀ W) →ₗ[R] (Λ →₀ W) where
  toFun c := c.filter (deg · = k)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

/-- The projection onto the coordinates of degree `k` keeps the coordinate at $\lambda$ if
`deg λ = k`, and replaces it by zero otherwise. -/
theorem layerProj_apply {W : Type u} [AddCommGroup W] [Module R W] (k : ℤ) (c : Λ →₀ W) (l : Λ) :
    layerProj R deg k c l = if deg l = k then c l else 0 :=
  Finsupp.filter_apply _ _ _

variable (V) in
/-- The inclusion $V\otimes_AF^{k+1}\to V\otimes_AF^k$. -/
noncomputable def filtrationInclusion (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) (k : ℤ) :
    filtrationComplex b V hA hb (k + 1) ⟶ filtrationComplex b V hA hb k :=
  CochainComplex.ofEndomorphismMap LinearMap.id
    (fun _ _ hc ↦ ⟨hc.1, fun l hl ↦ hc.2 l (by lia)⟩) fun _ _ _ ↦ rfl

variable (V) in
/-- The projection $V\otimes_AF^k\to V\otimes_A\overline{F^k}$. -/
noncomputable def filtrationProjection (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) (k : ℤ) :
    filtrationComplex b V hA hb k ⟶ layerComplex V deg k :=
  CochainComplex.ofEndomorphismMap (layerProj R deg k)
    (fun n c hc ↦ ⟨mem_coordsGrading_iff.2 fun l ↦ by
      rw [layerProj_apply]; split_ifs; exacts [mem_coordsGrading_iff.1 hc.1 l, zero_mem _],
      fun l hl ↦ by rw [layerProj_apply, ite_eq_right hl]⟩)
    fun n c hc ↦ Finsupp.ext fun l ↦ by
      rw [layerProj_apply, layerD_apply, layerProj_apply]
      split_ifs with h
      · exact coordsD_apply_of_forall_lt b hA hb hc.2 h.le
      · rw [map_zero]

variable (V) in
/-- The exact sequence $0\to V\otimes_AF^{k+1}\to V\otimes_AF^k\to V\otimes_A\overline{F^k}\to0$. -/
theorem exists_shortExact_filtration (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) (k : ℤ) :
    ∃ h : filtrationInclusion b V hA hb k ≫ filtrationProjection b V hA hb k = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  refine ⟨?_, CochainComplex.shortExact_ofEndomorphism _ (fun _ _ _ h ↦ h) (fun n c hc hc0 ↦
    ⟨c, ⟨hc.1, fun l hl ↦ ?_⟩, rfl⟩) fun n c hc ↦ ⟨c, ⟨hc.1, fun l hl ↦ hc.2 l hl.ne⟩, ?_⟩⟩
  · refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    let c : coordsFiltration V deg (k + 1) n := c
    exact Subtype.ext (Finsupp.ext fun l ↦ (layerProj_apply (R := R) k c.1 l).trans (by
      split_ifs with h
      · exact c.2.2 l (by lia)
      · rfl))
  · rcases (Int.lt_add_one_iff.1 hl).eq_or_lt with h | h
    · exact ((layerProj_apply (R := R) k c l).trans (ite_eq_left h)).symm.trans
        (DFunLike.congr_fun hc0 l)
    · exact hc.2 l h
  · refine Finsupp.ext fun l ↦ (layerProj_apply (R := R) k c l).trans ?_
    split_ifs with h
    · rfl
    · exact (hc.2 l h).symm

/-- If `F` vanishes in degrees `> N`, then so do the coordinates on the basis elements of degree
`≥ k`, for `k > N`. -/
private theorem eq_zero_of_mem_coordsFiltration (hb : ∀ l, b l ∈ F.grading (deg l)) {N : ℤ}
    (hN : ∀ k : ℤ, N < k → F.grading k = ⊥) {W : DifferentialGradedModule.{u, u, u} A}
    {k n : ℤ} (hk : N < k) {c : Λ →₀ W.M} (hc : c ∈ coordsFiltration W deg k n) : c = 0 := by
  refine Finsupp.ext fun l ↦ ?_
  rcases lt_or_ge (deg l) k with hl | hl
  · exact hc.2 l hl
  · have h0 : b l = 0 := by
      have := hb l
      rwa [hN _ (hk.trans_le hl), Submodule.mem_bot] at this
    have h1 : (1 : A.A) = 0 := by simpa [h0] using (DFunLike.congr_fun (b.repr_self l) l).symm
    rw [← one_smul (MulOpposite A.A) (c l), ← MulOpposite.op_one, h1, MulOpposite.op_zero,
      zero_smul]
    rfl

/-- If `β` is a quasi-isomorphism, so is $\beta\otimes_AF^k$, for the submodule $F^k$ spanned by the
basis elements of degree at least `k`. -/
private theorem quasiIso_filtrationMap (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) {N : ℤ} (hN : ∀ k : ℤ, N < k → F.grading k = ⊥)
    {β : V ⟶ V'} (hβ : DifferentialGradedModule.IsQuasiIsomorphism β) (k : ℤ) :
    QuasiIso (filtrationMap b hA hb β k) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, N + 1 - j ≤ k := ⟨(N + 1 - k).toNat, by lia⟩
  induction j generalizing k with
  | zero =>
    have hk : N < k := by simpa using hj
    exact CochainComplex.quasiIso_ofEndomorphismMap_iff.2 ⟨fun n c hc _ _ _ _ ↦
      ⟨0, zero_mem _, by rw [map_zero, eq_zero_of_mem_coordsFiltration b hb hN hk hc]⟩,
      fun n y hy _ ↦ ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by
        rw [map_zero, map_zero, eq_zero_of_mem_coordsFiltration b hb hN hk hy, sub_zero]⟩⟩
  | succ j ih =>
    obtain ⟨h, hS⟩ := exists_shortExact_filtration b V hA hb k
    obtain ⟨h', hT⟩ := exists_shortExact_filtration b V' hA hb k
    refine DifferentialGradedModule.quasiIso_τ₂_of_shortExact
      (S := ShortComplex.mk _ _ h) (T := ShortComplex.mk _ _ h')
      { τ₁ := filtrationMap b hA hb β (k + 1)
        τ₂ := filtrationMap b hA hb β k
        τ₃ := layerMap deg β k
        comm₁₂ := rfl
        comm₂₃ := ?_ } hS hT (ih (k + 1) (by push_cast at hj; lia)) (quasiIso_layerMap hβ k)
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    let c : coordsFiltration V deg k n := c
    refine Subtype.ext (Finsupp.ext fun l ↦ (layerProj_apply (R := R) k _ l).trans ?_)
    refine Eq.trans ?_ (congrArg β.toFun (layerProj_apply (R := R) k c.1 l)).symm
    split_ifs
    · rfl
    · exact (map_zero β.toFun).symm

variable (V) in
/-- The complex $V\otimes_AF$ in coordinates. -/
noncomputable def coordsComplex (hb : ∀ l, b l ∈ F.grading (deg l)) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.ofEndomorphism (coordsD b V) (coordsGrading V deg)
    (fun _ _ hc ↦ coordsD_mem b hb hc) fun _ c _ ↦ coordsD_coordsD b V hb c

/-- The map $\beta\otimes_AF$ in coordinates. -/
noncomputable def coordsComplexMap (hb : ∀ l, b l ∈ F.grading (deg l)) (β : V ⟶ V') :
    coordsComplex b V hb ⟶ coordsComplex b V' hb :=
  CochainComplex.ofEndomorphismMap (coordsMap Λ β) (fun _ _ hc ↦ coordsMap_mem_grading β hc)
    fun _ c _ ↦ coordsMap_coordsD b hb β c

/-- The map $\beta\otimes_AF$ is a quasi-isomorphism in coordinates: `F` is the union of the $F^k$,
and an element of $V\otimes_AF$ has finitely many nonzero coordinates. -/
theorem quasiIso_coordsComplexMap (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) {N : ℤ} (hN : ∀ k : ℤ, N < k → F.grading k = ⊥)
    {β : V ⟶ V'} (hβ : DifferentialGradedModule.IsQuasiIsomorphism β) :
    QuasiIso (coordsComplexMap b hb β) := by
  have hex {W : DifferentialGradedModule.{u, u, u} A} (c c' : Λ →₀ W.M) :
      ∃ k, ∀ l, deg l < k → c l = 0 ∧ c' l = 0 := by
    classical
    obtain ⟨k, hk⟩ := ((c.support ∪ c'.support).image deg).finite_toSet.bddBelow
    refine ⟨k, fun l hl ↦ ?_⟩
    by_contra h
    refine hl.not_ge (hk (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ?_)))
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    tauto
  have key (k : ℤ) := CochainComplex.quasiIso_ofEndomorphismMap_iff.1
    (quasiIso_filtrationMap b hA hb hN hβ k)
  refine CochainComplex.quasiIso_ofEndomorphismMap_iff.2 ⟨fun n c hc hc0 y hy hyc ↦ ?_,
    fun n y hy hy0 ↦ ?_⟩
  · obtain ⟨k₁, hk₁⟩ := hex c 0
    obtain ⟨k₂, hk₂⟩ := hex y 0
    obtain ⟨z, hz, hzc⟩ := (key (min k₁ k₂)).1 n c
      ⟨hc, fun l hl ↦ (hk₁ l (hl.trans_le (min_le_left _ _))).1⟩ hc0 y
      ⟨hy, fun l hl ↦ (hk₂ l (hl.trans_le (min_le_right _ _))).1⟩ hyc
    exact ⟨z, hz.1, hzc⟩
  · obtain ⟨k, hk⟩ := hex y 0
    obtain ⟨x, hx, hx0, z, hz, hzy⟩ := (key k).2 n y ⟨hy, fun l hl ↦ (hk l hl).1⟩ hy0
    exact ⟨x, hx.1, hx0, z, hz.1, hzy⟩

/-! ### The coordinates as an isomorphism -/

variable (V) in
/-- The balanced bilinear map $(v,f)\mapsto$ the coordinates of $v\otimes f$. -/
noncomputable def coordsBilinear (hb : ∀ l, b l ∈ F.grading (deg l)) :
    BalancedBilinear V F (coordsComplex b V hb) where
  map _ _ n h := LinearMap.mk₂ R
    (fun v f ↦ (⟨tensorCoords b V v.1 f.1, h ▸ tensorCoords_mem b hb v.2 f.2⟩ :
      coordsGrading V deg n))
    (fun v v' f ↦ Subtype.ext (LinearMap.congr_fun ((tensorCoords b V).map_add v.1 v'.1) f.1))
    (fun r v f ↦ Subtype.ext (LinearMap.congr_fun ((tensorCoords b V).map_smul r v.1) f.1))
    (fun v f f' ↦ Subtype.ext ((tensorCoords b V v.1).map_add f.1 f'.1))
    fun r v f ↦ Subtype.ext ((tensorCoords b V v.1).map_smul r f.1)
  balance _ _ _ _ _ _ v a f := Subtype.ext (tensorCoords_smul b V v.1 a.1 f.1).symm
  map_d _ _ n h v f := Subtype.ext ((CochainComplex.coe_ofEndomorphism_d _ _ rfl
    (⟨tensorCoords b V v.1 f.1, h ▸ tensorCoords_mem b hb v.2 f.2⟩ :
      coordsGrading V deg n)).trans (coordsD_tensorCoords b V hb v.2 f.1))

variable (V) in
/-- The homomorphism of complexes $V\otimes_AF\to$ coordinates. -/
noncomputable def toCoords (hb : ∀ l, b l ∈ F.grading (deg l)) :
    tensorComplex V F ⟶ coordsComplex b V hb :=
  tensorDesc V F _ (coordsBilinear b V hb)

/-- The homomorphism from $V\otimes_AF$ to coordinates sends $v\otimes f$, for `v` of degree `p` and
`f` of degree `q`, to the coordinates `tensorCoords b V v f`. -/
theorem toCoords_tmul (hb : ∀ l, b l ∈ F.grading (deg l)) {p q n : ℤ} (h : p + q = n)
    (v : V.grading p) (f : F.grading q) :
    (show coordsGrading V deg n from ((toCoords b V hb).f n).hom
      ((tensorTmul V F).map p q n h v f)).1 = tensorCoords b V v.1 f.1 :=
  congrArg Subtype.val (tensorDesc_apply V F _ (coordsBilinear b V hb) p q n h v f)

variable (V) in
/-- The projection of a differential graded module onto a component of its grading. -/
noncomputable def gradingProj (p : ℤ) : V.M →ₗ[R] V.grading p :=
  DirectSum.component R ℤ (fun p ↦ V.grading p) p ∘ₗ
    (DirectSum.decomposeLinearEquiv V.grading).toLinearMap

/-- The projection of `V` onto its component of degree `p` is the identity on the elements of degree
`p`. -/
theorem gradingProj_of_mem {p : ℤ} {v : V.M} (hv : v ∈ V.grading p) :
    gradingProj V p v = ⟨v, hv⟩ :=
  Subtype.ext (DirectSum.decompose_of_mem_same V.grading hv)

variable (V) in
/-- The map $(v_\lambda)_\lambda\mapsto\sum_\lambda v_\lambda\otimes e_\lambda$ in degree `n`. -/
noncomputable def ofCoords (hb : ∀ l, b l ∈ F.grading (deg l)) (n : ℤ) :
    (Λ →₀ V.M) →ₗ[R] (tensorComplex V F).X n :=
  Finsupp.lsum R fun l ↦
    ((tensorTmul V F).map (n - deg l) (deg l) n (by ring)).flip ⟨b l, hb l⟩ ∘ₗ
      gradingProj V (n - deg l)

/-- If `v` is homogeneous of degree `p` and $p+\deg\lambda=n$, the map from coordinates to
$V\otimes_AF$ in degree `n` sends the family with the only entry `v`, at $\lambda$, to
$v\otimes e_\lambda$. -/
theorem ofCoords_single (hb : ∀ l, b l ∈ F.grading (deg l)) {n p : ℤ} (l : Λ)
    (h : p + deg l = n) {v : V.M} (hv : v ∈ V.grading p) :
    ofCoords b V hb n (Finsupp.single l v) =
      (tensorTmul V F).map p (deg l) n h ⟨v, hv⟩ ⟨b l, hb l⟩ := by
  obtain rfl : p = n - deg l := by lia
  rw [ofCoords, Finsupp.lsum_single, LinearMap.comp_apply, gradingProj_of_mem hv,
    LinearMap.flip_apply]

/-- The class of $v\otimes f$ is $\sum_\lambda va_\lambda\otimes e_\lambda$ for
$f=\sum_\lambda a_\lambda e_\lambda$. -/
theorem ofCoords_tensorCoords (hb : ∀ l, b l ∈ F.grading (deg l)) {p q n : ℤ} (h : p + q = n)
    (v : V.grading p) (f : F.grading q) :
    ofCoords b V hb n (tensorCoords b V v.1 f.1) =
      (tensorTmul V F).map p q n h v f := by
  have hr (l : Λ) := repr_mem_grading b hb f.2 l
  have hterm (l : Λ) : b.repr f.1 l • b l ∈ F.grading q := by
    have := F.smul_mem _ _ _ _ (hr l) (hb l)
    rwa [sub_add_cancel] at this
  have hf : f = ∑ l ∈ (b.repr f.1).support, (⟨b.repr f.1 l • b l, hterm l⟩ : F.grading q) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (b.linearCombination_repr f.1).symm
  have hc : tensorCoords b V v.1 f.1 = ∑ l ∈ (b.repr f.1).support,
      Finsupp.single l (MulOpposite.op (b.repr f.1 l) • v.1) := by
    conv_lhs => rw [← b.linearCombination_repr f.1, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    simp only [tensorCoords_smul, tensorCoords_basis]
  rw [hc, map_sum]
  conv_rhs => rw [hf, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hv := V.smul_mem _ _ _ _ v.2 (hr l)
  rw [ofCoords_single b hb l (by lia) hv]
  have hbal := (tensorTmul V F).balance p (q - deg l) (deg l) n (by lia) (by lia) v ⟨_, hr l⟩
    ⟨b l, hb l⟩
  exact hbal.trans (BalancedBilinear.map_congr V F _ p _ q n (by lia) h v _ _ rfl)

/-- The coordinates are an isomorphism of complexes. -/
theorem isIso_toCoords (hb : ∀ l, b l ∈ F.grading (deg l)) : IsIso (toCoords b V hb) := by
  have hleft (n : ℤ) (z : (tensorComplex V F).X n) : ofCoords b V hb n
      (show coordsGrading V deg n from ((toCoords b V hb).f n).hom z).1 = z := by
    let Ψ : (tensorComplex V F).X n →ₗ[R] coordsGrading V deg n := ((toCoords b V hb).f n).hom
    refine LinearMap.congr_fun (f := ofCoords b V hb n ∘ₗ (coordsGrading V deg n).subtype ∘ₗ Ψ)
      (g := LinearMap.id) (tensorDeg_linearMap_ext V F fun p q h v f ↦ ?_) z
    exact (congrArg (ofCoords b V hb n) (toCoords_tmul b hb h v f)).trans
      (ofCoords_tensorCoords b hb h v f)
  have hright (n : ℤ) (c : Λ →₀ V.M) (hc : c ∈ coordsGrading V deg n) :
      (show coordsGrading V deg n from ((toCoords b V hb).f n).hom (ofCoords b V hb n c)).1 =
        c := by
    let Ψ : (tensorComplex V F).X n →ₗ[R] coordsGrading V deg n := ((toCoords b V hb).f n).hom
    refine coords_induction (p := fun c ↦ (Ψ (ofCoords b V hb n c)).1 = c) hc (by simp)
      (fun c c' h h' ↦ by
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) h h') fun l _ v hv ↦ ?_
    rw [ofCoords_single b hb l (by ring) hv]
    exact (toCoords_tmul b hb (by ring) ⟨v, hv⟩ ⟨b l, hb l⟩).trans (tensorCoords_basis b V v l)
  have (n : ℤ) : IsIso ((toCoords b V hb).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun z z' h ↦ by
      rw [← hleft n z, ← hleft n z']
      exact congrArg (fun c : coordsGrading V deg n ↦ ofCoords b V hb n c.1) h,
      fun c ↦ ⟨ofCoords b V hb n (show coordsGrading V deg n from c).1,
        Subtype.ext (hright n _ (show coordsGrading V deg n from c).2)⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end LeftModule

section Functoriality

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R} (F : LeftModule A)
  {V V' : DifferentialGradedModule.{u, u, u} A}

/-- The homomorphism of complexes $\beta\otimes_AF\colon V\otimes_AF\to V'\otimes_AF$ induced by a
homomorphism $\beta\colon V\to V'$ of right differential graded modules. -/
noncomputable def tensorMapRight (β : V ⟶ V') : tensorComplex V F ⟶ tensorComplex V' F :=
  tensorDesc V F _
    { map := fun p q n h ↦ (tensorTmul V' F).map p q n h ∘ₗ β.gradedMap p
      balance := fun p i q n h₁ h₂ x a y ↦ by
        refine Eq.trans ?_ ((tensorTmul V' F).balance p i q n h₁ h₂ (β.gradedMap p x) a y)
        exact congrArg (fun z ↦ (tensorTmul V' F).map (p + i) q n h₁ z y)
          (Subtype.ext (β.map_smul x.1 a.1))
      map_d := fun p q n h x y ↦ by
        refine ((tensorTmul V' F).map_d p q n h (β.gradedMap p x) y).trans ?_
        congr 1
        exact congrArg (fun z ↦ (tensorTmul V' F).map (p + 1) q (n + 1) (by lia) z y)
          (Subtype.ext (LinearMap.congr_fun β.map_d x.1).symm) }

/-- The map $\beta\otimes_AF$ sends $x\otimes y$ to $\beta(x)\otimes y$, for homogeneous `x` and
`y`. -/
theorem tensorMapRight_tmul (β : V ⟶ V') {p q n : ℤ} (h : p + q = n) (x : V.grading p)
    (y : F.grading q) :
    ((tensorMapRight F β).f n).hom ((tensorTmul V F).map p q n h x y) =
      (tensorTmul V' F).map p q n h (β.gradedMap p x) y :=
  tensorDesc_apply V F _ _ p q n h x y

variable {F}

/-- **Proposition 1.3.2** [Avr98], for the tensor product. Let `A` be a differential graded algebra
which vanishes in positive cohomological (negative homological) degrees and `F` a semi-free left
differential graded `A`-module. If $\beta\colon V\to V'$ is a quasi-isomorphism of right
differential graded `A`-modules, so is $\beta\otimes_AF$.

Source statement: "If $F$ is a semi-free DG module, then each quasi-isomorphism $\beta\colon U\to V$
of DG modules over $A$ induces quasi-isomorphisms $\operatorname{Hom}_A(F,\beta)\colon
\operatorname{Hom}_A(F,U)\to\operatorname{Hom}_A(F,V)$; $F\otimes_A\beta\colon F\otimes_AU\to
F\otimes_AV$."

This is the second statement. The product is $V\otimes_AF$, with `V` a right and `F` a left module,
as in the proof of the source. -/
@[paper Avr98 "1.3.2" "(the statement on the tensor product)"]
theorem LeftModule.IsSemiFree.quasiIso_tensorMapRight [F.IsSemiFree]
    (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥) {β : V ⟶ V'}
    (hβ : DifferentialGradedModule.IsQuasiIsomorphism β) :
    QuasiIso (tensorMapRight F β) := by
  obtain ⟨⟨N, hN⟩, Λ, deg, b, hb⟩ := ‹F.IsSemiFree›
  have := LeftModule.isIso_toCoords (V := V) b hb
  have := LeftModule.isIso_toCoords (V := V') b hb
  have := LeftModule.quasiIso_coordsComplexMap b hA hb hN hβ
  have hcomm : tensorMapRight F β ≫ LeftModule.toCoords b V' hb =
      LeftModule.toCoords b V hb ≫ LeftModule.coordsComplexMap b hb β := by
    refine tensorComplex_hom_ext V F fun p q n h x y ↦ Subtype.ext ?_
    refine (congrArg (fun z ↦ (show LeftModule.coordsGrading V' deg n from
      ((LeftModule.toCoords b V' hb).f n).hom z).1) (tensorMapRight_tmul F β h x y)).trans ?_
    refine (LeftModule.toCoords_tmul b hb h (β.gradedMap p x) y).trans ?_
    refine Eq.trans ?_ (congrArg (LeftModule.coordsMap Λ β)
      (LeftModule.toCoords_tmul b hb h x y)).symm
    exact (LeftModule.coordsMap_tensorCoords b β x.1 y.1).symm
  have h : QuasiIso (tensorMapRight F β ≫ LeftModule.toCoords b V' hb) := by
    rw [hcomm]
    infer_instance
  exact (quasiIso_iff_comp_right _ (LeftModule.toCoords b V' hb)).1 h

end Functoriality

end DifferentialGraded
