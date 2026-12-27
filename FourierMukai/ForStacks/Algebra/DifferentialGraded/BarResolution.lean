/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.DifferentialGraded.BarSemiFree
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The resolution given by the bar construction

Let `Q` be a commutative ring, `R` a commutative `Q`-algebra, $\epsilon\colon A\to R$ a
quasi-isomorphism of differential graded `Q`-algebras with `A` zero in negative homological degrees,
`M` an `R`-module and $\eta\colon U\to M$ a quasi-isomorphism of differential graded `A`-modules
with `U` zero in negative homological degrees.  If the `Q`-modules $\widetilde A_i$, for
$\widetilde A=\operatorname{Coker}(Q\to A)$, and $U_i$ are free, the complex
$$F_n(A,U)=\Bigl(\bigoplus_{p\ge0}R\otimes_Q
  (\Sigma\widetilde A)^{\otimes p}\otimes_QU\Bigr)_n$$
with the differential of the bar construction is a free resolution of `M` over `R`.

## Main definitions

* `DifferentialGraded.LeftModule.ofAugmentation`: an `R`-module as a differential graded `A`-module.
* `DifferentialGraded.LeftModule.augmentationHom`: the homomorphism $A\to R$ of right modules.
* `DifferentialGraded.LeftModule.resolutionTerm`, `DifferentialGraded.LeftModule.resolutionD`: the
  terms and the differential of $F(A,U)$.
* `DifferentialGraded.LeftModule.resolutionAugmentation`: the augmentation $F_0(A,U)\to M$.

## Main results

* `DifferentialGraded.LeftModule.resolution_exact`: $F(A,U)$ is a free resolution of `M` over `R`.

## Implementation notes

The degree `n` of [Avr98] is the degree `-n` of AxiomMath's differential graded modules.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 3.1.1.

## Tags

bar construction, change of rings, free resolution
-/

@[expose] public section

universe u

open CategoryTheory DirectSum DifferentialGradedAlgebra DifferentialGradedModule
open scoped TensorProduct

namespace DifferentialGraded.LeftModule

/-! ### Modules in degree zero -/

section DegreeZero

variable (Q : Type u) [CommRing Q] (M : Type u) [AddCommGroup M] [Module Q M]

/-- The grading of a module which puts the whole of it in degree zero. -/
def zeroGrading (n : ℤ) : Submodule Q M := if n = 0 then ⊤ else ⊥

/-- For a module `M` placed in degree zero, every element has degree zero. -/
theorem zeroGrading_zero : zeroGrading Q M 0 = ⊤ := ite_eq_left rfl

/-- For a module `M` placed in degree zero, only zero has degree $n≠0$. -/
theorem zeroGrading_eq_bot {n : ℤ} (hn : n ≠ 0) : zeroGrading Q M n = ⊥ := ite_eq_right hn

/-- The decomposition of a module in degree zero. -/
noncomputable instance : Decomposition (zeroGrading Q M) :=
  Decomposition.ofLinearMap _
    (DirectSum.lof Q ℤ (fun n ↦ zeroGrading Q M n) 0 ∘ₗ
      LinearMap.codRestrict _ LinearMap.id fun x ↦ by rw [zeroGrading_zero]; trivial)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
      rfl)
    (DirectSum.linearMap_ext Q fun n ↦ LinearMap.ext fun x ↦ by
      by_cases hn : n = 0
      · subst hn
        rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
        rfl
      · obtain rfl : x = 0 := Subtype.ext
          ((Submodule.mem_bot Q).1 (zeroGrading_eq_bot Q M hn ▸ x.2))
        rw [map_zero, map_zero])

end DegreeZero

variable {Q R : Type u} [CommRing Q] [CommRing R] [Algebra Q R]
  {A : DifferentialGradedAlgebra.{u, u} Q} (ε : A.Hom (degreeZero Q R)) (U : LeftModule A)
  (M : Type u) [AddCommGroup M] [Module Q M] [Module R M] [IsScalarTower Q R M]

/-- An augmentation $\epsilon\colon A\to R$ of a differential graded algebra, with `R` in degree
zero, vanishes on the elements of degree $n≠0$. -/
theorem augmentation_eq_zero {n : ℤ} (hn : n ≠ 0) {a : A.A} (ha : a ∈ A.grading n) :
    ε.toAlgebraHom a = 0 := by
  have h : ε.toAlgebraHom a ∈ degreeZeroGrading Q R n := ε.map_grading n a ha
  rwa [degreeZeroGrading_eq_bot Q R hn, Submodule.mem_bot] at h

/-- An `R`-module as a left differential graded module in degree zero over a differential graded
algebra `A` with an augmentation $A\to R$. -/
noncomputable def ofAugmentation : LeftModule A :=
  letI : Module A.A M := Module.compHom M ε.toAlgebraHom.toRingHom
  { M := M
    isScalarTower := ⟨fun r a x ↦ by
      change (ε.toAlgebraHom (r • a) : R) • x = r • (ε.toAlgebraHom a : R) • x
      rw [map_smul]
      exact smul_assoc r _ x⟩
    grading := zeroGrading Q M
    smul_mem := fun m n a x ha hx ↦ by
      by_cases hn : n = 0
      · by_cases hm : m = 0
        · rw [hm, hn, add_zero, zeroGrading_zero]
          trivial
        · change (ε.toAlgebraHom a : R) • x ∈ _
          rw [augmentation_eq_zero ε hm ha]
          exact (zero_smul R x).symm ▸ zero_mem _
      · rw [zeroGrading_eq_bot Q M hn, Submodule.mem_bot] at hx
        rw [hx, smul_zero]
        exact zero_mem _
    d := 0
    d_comp_d := rfl
    d_mem := fun _ _ _ ↦ zero_mem _
    leibniz := fun m n a x _ _ ↦ by
      change (0 : M) = (ε.toAlgebraHom (A.d a) : R) • x + (m.negOnePow : ℤ) • (_ • (0 : M))
      have h : (ε.toAlgebraHom (A.d a) : R) = 0 := ε.map_d a
      rw [h, smul_zero, smul_zero, add_zero]
      exact (zero_smul R x).symm }

/-- The ring `R` as a right differential graded module over `A` by an augmentation $A\to R$. -/
noncomputable abbrev augmentationModule : DifferentialGradedModule.{u, u, u} A :=
  restrictScalars ε (regularModule (degreeZero Q R))

/-- An augmentation $A\to R$ as a homomorphism of right differential graded modules. -/
noncomputable def augmentationHom : regularModule A ⟶ augmentationModule ε where
  toFun := ε.toAlgebraHom.toLinearMap
  map_smul x a := by
    change ε.toAlgebraHom (x * a) = ε.toAlgebraHom x * ε.toAlgebraHom a
    exact map_mul _ _ _
  map_grading := ε.map_grading
  map_d := LinearMap.ext ε.map_d

/-- The homomorphism of complexes underlying a homomorphism of left differential graded modules. -/
noncomputable def toBaseHom {Y Y' : LeftModule A} (f : Y ⟶ Y') : Y.toBase ⟶ Y'.toBase where
  toFun := f.toFun
  map_smul x r := f.toFun.map_smul r x
  map_grading := f.map_grading
  map_d := f.map_d

/-! ### The bar construction is quasi-isomorphic to the module -/

/-- The homotopy $\sigma$ of the bar construction $B(A,U)$ lowers the degree by one. -/
theorem barContraction_mem {n : ℤ} {x : BarCarrier (regularModule A) U}
    (hx : x ∈ barGrading (regularModule A) U (n + 1)) :
    barContraction U x ∈ barGrading (regularModule A) U n := by
  refine barGrading_le_comap (f := barContraction U) (S := barGrading (regularModule A) U n)
    (fun p i j a y ha hy hij ↦ ?_) hx
  replace ha : a ∈ A.grading i := ha
  refine (barContraction_barMk U p a y).symm ▸ barMk_mem _ U ?_
  have hs : stagesMk U p a y ∈ (barStages U (p + 1)).grading (i - 1 + j) :=
    absModTmul_mem ((unitCokernel A).shift 1) (barStages U p).toBase (i - 1) j
      (toUnitCokernel A a) y (by rw [shift_grading, sub_add_cancel]; exact ⟨a, ha, rfl⟩) hy
  have h := absModTmul_mem (regularModule A) (barStages U (p + 1)).toBase 0 _ (1 : A.A) _
    SetLike.GradedOne.one_mem hs
  rwa [show 0 + (i - 1 + j) = n by lia] at h

/-- The map $\iota\colon U\to B(A,U)$, $u\mapsto1\otimes u$, preserves degrees. -/
theorem barUnit_mem {n : ℤ} {u : (barStages U 0).M} (hu : u ∈ (barStages U 0).grading n) :
    barUnit U u ∈ barGrading (regularModule A) U n := by
  refine barUnit_apply U u ▸ barMk_mem _ U ?_
  have h := absModTmul_mem (regularModule A) (barStages U 0).toBase 0 _ (1 : A.A) _
    SetLike.GradedOne.one_mem hu
  rwa [zero_add] at h

/-- The unit `ι` commutes with the differentials. -/
theorem barD_barUnit (u : (barStages U 0).M) :
    barD (regularModule A) U (barUnit U u) = barUnit U ((barStages U 0).d u) := by
  rw [barUnit_apply, barUnit_apply, barD_barMk, barD''_barMk_zero, add_zero]
  refine congrArg (barMk (regularModule A) U 0)
    ((tensorD_regular_tmul (barStages U 0) 1 u).trans ?_)
  rw [d_one, TensorProduct.zero_tmul, zero_add, signMap_one]

/-- The augmentation $\pi\colon B(A,U)\to U$ preserves degrees. -/
theorem barAugmentation_mem {n : ℤ} {x : BarCarrier (regularModule A) U}
    (hx : x ∈ barGrading (regularModule A) U n) :
    barAugmentation U x ∈ (barStages U 0).grading n := by
  refine barGrading_le_comap (f := barAugmentation U) (S := (barStages U 0).grading n)
    (fun p i j a y ha hy hij ↦ ?_) hx
  rcases p with _ | p
  · rw [barAugmentation_barMk_zero]
    exact hij ▸ (barStages U 0).smul_mem i j a y ha hy
  · rw [barAugmentation_barMk_succ]
    exact zero_mem _

/-- "$\pi$ is a quasi-isomorphism" ([Avr98, Construction 3.1.4]), for cycles: a cycle of $B(A,U)$
which `π` maps to a boundary is a boundary. -/
theorem exists_barD_eq_of_barAugmentation_eq {n : ℤ} {x : BarCarrier (regularModule A) U}
    (hx : x ∈ barGrading (regularModule A) U (n + 1)) (hx0 : barD (regularModule A) U x = 0)
    {u : U.M} (hu : u ∈ U.grading n) (hxu : U.d u = barAugmentation U x) :
    ∃ y ∈ barGrading (regularModule A) U n, barD (regularModule A) U y = x := by
  let u' : (barStages U 0).M := u
  have hu' : (barStages U 0).d u' = barAugmentation U x := hxu
  refine ⟨barContraction U x + barUnit U u',
    add_mem (barContraction_mem U hx) (barUnit_mem U hu), ?_⟩
  have h := barD_barContraction U x
  rw [hx0, map_zero, add_zero] at h
  rw [map_add, h, barD_barUnit, hu', sub_add_cancel]

/-! ### The complex $F(A,U)$ -/

/-- The action of `R` on the module `R` in degree zero. -/
noncomputable instance : Module R (augmentationModule ε).M :=
  inferInstanceAs (Module R R)

instance : SMulCommClass Q R (augmentationModule ε).M :=
  inferInstanceAs (SMulCommClass Q R R)

instance : SMulCommClass R Q (augmentationModule ε).M :=
  inferInstanceAs (SMulCommClass R Q R)

instance : IsScalarTower Q R (augmentationModule ε).M :=
  inferInstanceAs (IsScalarTower Q R R)

/-- The unit of `R`, as an element of the module `R` in degree zero. -/
def augmentationOne : (augmentationModule ε).M := (1 : R)

/-- The multiplication by an element of `R` preserves the degrees of the right differential graded
`A`-module `R`. -/
theorem augmentationModule_smul_mem (r : R) {n : ℤ} {v : (augmentationModule ε).M}
    (hv : v ∈ (augmentationModule ε).grading n) : r • v ∈ (augmentationModule ε).grading n := by
  by_cases hn : n = 0
  · subst hn
    exact (degreeZeroGrading_zero Q R).ge trivial
  · have h : v = 0 := (Submodule.mem_bot Q).1 ((degreeZeroGrading_eq_bot Q R hn).le hv)
    rw [h, smul_zero]
    exact zero_mem _

/-- The term $F_n(A,U)$ of the resolution: the elements of degree `n` of
$\bigoplus_pR\otimes_Q(\Sigma\widetilde A)^{\otimes p}\otimes_QU$. -/
noncomputable def resolutionTerm (n : ℕ) :
    Submodule R (BarCarrier (augmentationModule ε) U) where
  carrier := barGrading (augmentationModule ε) U (-n)
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r x hx := mem_barGrading_iff.2 fun p ↦ by
    have hxp := mem_barGrading_iff.1 hx p
    change r • x p ∈ absModGrading (augmentationModule ε) (barStages U p.down).toBase (-n)
    generalize x p = z at hxp
    induction hxp using Submodule.span_induction with
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul q x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ q hx
    | mem x hx =>
      obtain ⟨i, j, b, y, hb, hy, hij, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, j, r • b, y, augmentationModule_smul_mem ε r hb, hy, hij,
        TensorProduct.smul_tmul' r b y⟩

/-- An element belongs to the term $F_n(A,U)$ if and only if it has degree $-n$ in
$\bigoplus_pR\otimes_Q(\Sigma\widetilde A)^{\otimes p}\otimes_QU$. -/
theorem mem_resolutionTerm {n : ℕ} {x : BarCarrier (augmentationModule ε) U} :
    x ∈ resolutionTerm ε U n ↔ x ∈ barGrading (augmentationModule ε) U (-n) :=
  Iff.rfl

/-- The inclusion of the `p`-th summand in $\bigoplus_pR\otimes_Q(\Sigma\widetilde A)^{\otimes
p}\otimes_QU$ is `R`-linear, for the action of `R` on the first factor. -/
theorem smul_barMk_augmentationModule (p : ℕ) (r : R)
    (x : (augmentationModule ε).M ⊗[Q] (barStages U p).M) :
    r • barMk (augmentationModule ε) U p x = barMk (augmentationModule ε) U p (r • x) :=
  ((DirectSum.lof R (ULift.{u} ℕ) (fun p ↦ (augmentationModule ε).M ⊗[Q] (barStages U p.down).M)
    ⟨p⟩).map_smul r x).symm

/-- The differential of the right differential graded `A`-module `R`, concentrated in degree zero,
is zero. -/
theorem augmentationModule_d : (augmentationModule ε).d = 0 := rfl

/-- The sign map $v\mapsto(-1)^{|v|}v$ of the right differential graded `A`-module `R`, concentrated
in degree zero, is the identity. -/
theorem absKoszulSign_augmentationModule (v : (augmentationModule ε).M) :
    absKoszulSign (augmentationModule ε) v = v := by
  have h : v ∈ (augmentationModule ε).grading 0 := (degreeZeroGrading_zero Q R).ge trivial
  rw [absKoszulSign_of_mem h, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The differential of $\bigoplus_pR\otimes_Q(\Sigma\widetilde A)^{\otimes p}\otimes_QU$ is
`R`-linear. -/
theorem barD_augmentationModule_smul (r : R) (x : BarCarrier (augmentationModule ε) U) :
    barD (augmentationModule ε) U (r • x) = r • barD (augmentationModule ε) U x := by
  refine LinearMap.congr_fun
    (f := barD (augmentationModule ε) U ∘ₗ Algebra.lsmul Q Q _ r)
    (g := Algebra.lsmul Q Q _ r ∘ₗ barD (augmentationModule ε) U)
    (barCarrier_ext fun p y ↦ ?_) x
  refine LinearMap.congr_fun
    (f := barD (augmentationModule ε) U ∘ₗ Algebra.lsmul Q Q _ r ∘ₗ barMk _ U p)
    (g := Algebra.lsmul Q Q _ r ∘ₗ barD (augmentationModule ε) U ∘ₗ barMk _ U p)
    (TensorProduct.ext' fun v w ↦ ?_) y
  change barD (augmentationModule ε) U (r • barMk _ U p (v ⊗ₜ w)) =
    r • barD (augmentationModule ε) U (barMk _ U p (v ⊗ₜ w))
  rw [smul_barMk_augmentationModule, TensorProduct.smul_tmul', barD_barMk, barD_barMk, tensorD_tmul,
    tensorD_tmul, absKoszulSign_augmentationModule, absKoszulSign_augmentationModule,
    augmentationModule_d, LinearMap.zero_apply, LinearMap.zero_apply, TensorProduct.zero_tmul,
    zero_add, zero_add, smul_add, smul_barMk_augmentationModule, TensorProduct.smul_tmul']
  congr 1
  rcases p with _ | p
  · rw [barD''_barMk_zero, barD''_barMk_zero, smul_zero]
  · rw [barD''_barMk_succ, barD''_barMk_succ, smul_barMk_augmentationModule]
    refine LinearMap.congr_fun
      (f := barMk _ U p ∘ₗ stagesBoundary (augmentationModule ε) U p ∘ₗ
        TensorProduct.mk Q _ _ (r • v))
      (g := barMk _ U p ∘ₗ Algebra.lsmul Q Q _ r ∘ₗ stagesBoundary (augmentationModule ε) U p ∘ₗ
        TensorProduct.mk Q _ _ v) (stages_ext fun a z ↦ ?_) w
    refine congrArg (barMk _ U p) ((stagesBoundary_tmul _ U p (r • v) a z).trans ?_)
    refine Eq.trans ?_ (congrArg (r • ·) (stagesBoundary_tmul _ U p v a z)).symm
    rw [absKoszulSign_augmentationModule, absKoszulSign_augmentationModule, smul_sub,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 2
    exact mul_assoc r (show R from v) (ε.toAlgebraHom a)

/-- The differential $F_{n+1}(A,U)\to F_n(A,U)$, $\partial=\partial'+\partial''$. -/
noncomputable def resolutionD (n : ℕ) : resolutionTerm ε U (n + 1) →ₗ[R] resolutionTerm ε U n where
  toFun x := ⟨barD (augmentationModule ε) U x.1, by
    have h := barD_mem (augmentationModule ε) U x.2
    rwa [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at h⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (barD_augmentationModule_smul ε U r x.1)

variable {M}

/-- The `Q`-linear map underlying a homomorphism $U\to M$. -/
noncomputable def augmentedMap (η : U ⟶ ofAugmentation ε M) : (barStages U 0).M →ₗ[Q] M :=
  η.toFun

variable {ε U}

/-- For a homomorphism $\eta\colon U\to M$ of differential graded `A`-modules, where `A` acts on `M`
through $\epsilon\colon A\to R$, one has $\eta(au)=\epsilon(a)\eta(u)$. -/
theorem augmentedMap_smul (η : U ⟶ ofAugmentation ε M) (a : A.A) (u : (barStages U 0).M) :
    augmentedMap ε U η (a • u) = (show R from ε.toAlgebraHom a) • augmentedMap ε U η u :=
  η.map_smul a u

/-- A homomorphism $\eta$ from a differential graded `A`-module `U` to an `R`-module `M` in degree
zero vanishes on the boundaries of `U`. -/
theorem augmentedMap_d (η : U ⟶ ofAugmentation ε M) (u : (barStages U 0).M) :
    augmentedMap ε U η ((barStages U 0).d u) = 0 :=
  LinearMap.congr_fun η.map_d u

/-- The map $R\otimes_QU\to M$, $r\otimes u\mapsto r\eta(u)$, extended by zero to the summands
with $p>0$. -/
noncomputable def resolutionAugmentation (η : U ⟶ ofAugmentation ε M) :
    BarCarrier (augmentationModule ε) U →ₗ[R] M :=
  DirectSum.toModule R (ULift.{u} ℕ) _ fun
    | ⟨0⟩ => TensorProduct.AlgebraTensorModule.lift
        (LinearMap.mk₂' R Q (fun (r : (augmentationModule ε).M) u ↦
            (show R from r) • augmentedMap ε U η u)
          (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ mul_smul _ _ _)
          (fun _ _ _ ↦ by rw [map_add, smul_add]) fun _ _ _ ↦ by rw [map_smul, smul_comm])
    | ⟨_ + 1⟩ => 0

/-- The augmentation of $F(A,U)$ given by $\eta\colon U\to M$ sends $r\otimes u$ in the summand
$R\otimes_QU$ to $r\eta(u)$. -/
theorem resolutionAugmentation_barMk_zero (η : U ⟶ ofAugmentation ε M)
    (r : (augmentationModule ε).M) (u : (barStages U 0).M) :
    resolutionAugmentation η (barMk (augmentationModule ε) U 0 (r ⊗ₜ u)) =
      (show R from r) • augmentedMap ε U η u :=
  DirectSum.toModule_lof R (⟨0⟩ : ULift.{u} ℕ) _

/-- The augmentation of $F(A,U)$ given by $\eta\colon U\to M$ is zero on the summands
$R\otimes_Q(\Sigma\widetilde A)^{\otimes(p+1)}\otimes_QU$. -/
theorem resolutionAugmentation_barMk_succ (η : U ⟶ ofAugmentation ε M) (p : ℕ)
    (x : (augmentationModule ε).M ⊗[Q] (barStages U (p + 1)).M) :
    resolutionAugmentation η (barMk (augmentationModule ε) U (p + 1) x) = 0 :=
  DirectSum.toModule_lof R (⟨p + 1⟩ : ULift.{u} ℕ) _

/-- The augmentation of $F(A,U)$ vanishes on the elements of nonzero degree. -/
theorem resolutionAugmentation_eq_zero (η : U ⟶ ofAugmentation ε M) {n : ℤ} (hn : n ≠ 0)
    {x : BarCarrier (augmentationModule ε) U} (hx : x ∈ barGrading (augmentationModule ε) U n) :
    resolutionAugmentation η x = 0 := by
  refine (Submodule.mem_bot Q).1 (barGrading_le_comap
    (f := (resolutionAugmentation η).restrictScalars Q) (S := ⊥) (fun p i j r u hr hu hij ↦ ?_) hx)
  refine (Submodule.mem_bot Q).2 ?_
  change resolutionAugmentation η (barMk (augmentationModule ε) U p (r ⊗ₜ u)) = 0
  rcases p with _ | p
  · rw [resolutionAugmentation_barMk_zero]
    by_cases hi : i = 0
    · have h : augmentedMap ε U η u ∈ zeroGrading Q M j := η.map_grading j u hu
      rw [zeroGrading_eq_bot Q M (by lia), Submodule.mem_bot] at h
      rw [h, smul_zero]
    · have h : (show R from r) = 0 :=
        (Submodule.mem_bot Q).1 ((degreeZeroGrading_eq_bot Q R hi).le hr)
      rw [h, zero_smul]
  · exact resolutionAugmentation_barMk_succ η p _

/-- The augmentation of $F(A,U)$ vanishes on boundaries. -/
theorem resolutionAugmentation_barD (η : U ⟶ ofAugmentation ε M)
    (x : BarCarrier (augmentationModule ε) U) :
    resolutionAugmentation η (barD (augmentationModule ε) U x) = 0 := by
  refine LinearMap.congr_fun
    (f := (resolutionAugmentation η).restrictScalars Q ∘ₗ barD (augmentationModule ε) U) (g := 0)
    (barCarrier_ext fun p y ↦ ?_) x
  refine LinearMap.congr_fun (f := (resolutionAugmentation η).restrictScalars Q ∘ₗ
    barD (augmentationModule ε) U ∘ₗ barMk _ U p) (g := 0) (TensorProduct.ext' fun v w ↦ ?_) y
  change resolutionAugmentation η (barD (augmentationModule ε) U (barMk _ U p (v ⊗ₜ w))) = 0
  rw [barD_barMk, tensorD_tmul, augmentationModule_d, LinearMap.zero_apply, TensorProduct.zero_tmul,
    zero_add, absKoszulSign_augmentationModule, map_add]
  rcases p with _ | _ | p
  · rw [barD''_barMk_zero, map_zero, add_zero, resolutionAugmentation_barMk_zero, augmentedMap_d,
      smul_zero]
  · rw [resolutionAugmentation_barMk_succ, zero_add, barD''_barMk_succ]
    refine LinearMap.congr_fun (f := (resolutionAugmentation η).restrictScalars Q ∘ₗ barMk _ U 0 ∘ₗ
      stagesBoundary (augmentationModule ε) U 0 ∘ₗ TensorProduct.mk Q _ _ v) (g := 0)
      (stages_ext fun a u ↦ ?_) w
    refine (congrArg (fun z ↦ resolutionAugmentation η (barMk _ U 0 z))
      (stagesBoundary_tmul _ U 0 v a u)).trans ?_
    rw [map_sub, map_sub, resolutionAugmentation_barMk_zero, resolutionAugmentation_barMk_zero,
      augmentedMap_smul, absKoszulSign_augmentationModule, smul_smul]
    exact sub_self _
  · rw [resolutionAugmentation_barMk_succ, barD''_barMk_succ, resolutionAugmentation_barMk_succ,
      zero_add]

/-- The augmentations of $B(A,U)$ and $F(A,U)$ are compatible. -/
theorem resolutionAugmentation_barMap (η : U ⟶ ofAugmentation ε M)
    (x : BarCarrier (regularModule A) U) :
    resolutionAugmentation η (barMap U (augmentationHom ε) x) =
      augmentedMap ε U η (barAugmentation U x) := by
  refine LinearMap.congr_fun
    (f := (resolutionAugmentation η).restrictScalars Q ∘ₗ barMap U (augmentationHom ε))
    (g := augmentedMap ε U η ∘ₗ barAugmentation U) (barCarrier_regular_ext fun p a y ↦ ?_) x
  change resolutionAugmentation η (barMap U (augmentationHom ε) (barMk _ U p (a ⊗ₜ y))) = _
  rw [barMap_barMk, LinearMap.rTensor_tmul, LinearMap.comp_apply]
  rcases p with _ | p
  · rw [resolutionAugmentation_barMk_zero, barAugmentation_barMk_zero, augmentedMap_smul]
    rfl
  · rw [resolutionAugmentation_barMk_succ, barAugmentation_barMk_succ, map_zero]

/-! ### Exactness and freeness -/

section Resolution

/-- The coordinates over `R` of $\bigoplus_pR\otimes_Q(\Sigma\widetilde A)^{\otimes p}\otimes_QU$.
-/
theorem coordsEquivBar_augmentationModule_smul {Λ : ℕ → Type u}
    (c : ∀ p, Module.Basis (Λ p) Q (barStages U p).M) (r : R)
    (z : (Σ p : ULift.{u} ℕ, Λ p.down) →₀ (augmentationModule ε).M) :
    coordsEquivBar (augmentationModule ε) c (r • z) =
      r • coordsEquivBar (augmentationModule ε) c z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
  | single l v =>
    rw [Finsupp.smul_single, coordsEquivBar_single, coordsEquivBar_single,
      smul_barMk_augmentationModule, TensorProduct.smul_tmul']

/-- An element lies in $F_n(A,U)$ if and only if its coordinates are supported on the basis elements
of degree `-n`. -/
private theorem coordsEquivBar_mem_resolutionTerm_iff {Λ : ℕ → Type u} {deg : ∀ p, Λ p → ℤ}
    (c : ∀ p, Module.Basis (Λ p) Q (barStages U p).M)
    (hc : ∀ p l, c p l ∈ (barStages U p).grading (deg p l)) (n : ℕ)
    (z : (Σ p : ULift.{u} ℕ, Λ p.down) →₀ (augmentationModule ε).M) :
    coordsEquivBar (augmentationModule ε) c z ∈ resolutionTerm ε U n ↔
      (z.support : Set (Σ p : ULift.{u} ℕ, Λ p.down)) ⊆ {l | deg l.1.down l.2 = -(n : ℤ)} := by
  refine ⟨fun hz l hl ↦ ?_, fun hz ↦ coordsEquivBar_mem c hc (mem_coordsGrading_iff.2 fun l ↦ ?_)⟩
  · by_contra h
    have hmem := mem_coordsGrading_iff.1 (coordsEquivBar_symm_mem c hc hz) l
    rw [LinearEquiv.symm_apply_apply] at hmem
    have hbot := (degreeZeroGrading_eq_bot Q R (fun h0 ↦ h (by
      change deg l.1.down l.2 = -(n : ℤ)
      lia) : (-(n : ℤ) - deg l.1.down l.2) ≠ 0)).le hmem
    exact Finsupp.mem_support_iff.1 hl hbot
  · by_cases hl : deg l.1.down l.2 = -(n : ℤ)
    · have h0 : -(n : ℤ) - deg l.1.down l.2 = 0 := by lia
      change z l ∈ (augmentationModule ε).grading (-(n : ℤ) - deg l.1.down l.2)
      rw [h0]
      exact (degreeZeroGrading_zero Q R).ge trivial
    · have h0 : z l = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hl (hz h)
      rw [h0]
      exact zero_mem _

variable (ε) in
/-- The terms $F_n(A,U)$ are free over `R` if the modules $\widetilde A_i$ and $U_i$ are free over
`Q`. -/
theorem free_resolutionTerm [∀ n, Module.Free Q ((unitCokernel A).grading n)]
    [∀ n, Module.Free Q (U.grading n)] (n : ℕ) : Module.Free R (resolutionTerm ε U n) := by
  choose Λ deg c hc using hasHomogeneousBasis_barStages (U := U)
    hasHomogeneousBasis_unitCokernel (hasHomogeneousBasis_of_free U.grading)
  let L : Type u := Σ p : ULift.{u} ℕ, Λ p.down
  let e : (L →₀ (augmentationModule ε).M) ≃ₗ[R] BarCarrier (augmentationModule ε) U :=
    { coordsEquivBar (augmentationModule ε) c with
      map_smul' := coordsEquivBar_augmentationModule_smul c }
  let S : Set L := {l | deg l.1.down l.2 = -(n : ℤ)}
  have hS : (Finsupp.supported (augmentationModule ε).M R S).map e.toLinearMap =
      resolutionTerm ε U n := by
    refine Submodule.ext fun x ↦ ⟨?_, fun hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact (coordsEquivBar_mem_resolutionTerm_iff c hc n z).2 hz
    · refine (coordsEquivBar_mem_resolutionTerm_iff c hc n (e.symm x)).1 ?_
      rwa [show coordsEquivBar (augmentationModule ε) c (e.symm x) = x from e.apply_symm_apply x]
  have hfree : Module.Free R (S →₀ (augmentationModule ε).M) :=
    inferInstanceAs (Module.Free R (S →₀ R))
  exact Module.Free.of_equiv ((Finsupp.supportedEquivFinsupp S).symm ≪≫ₗ
    e.submoduleMap (Finsupp.supported (augmentationModule ε).M R S) ≪≫ₗ
      LinearEquiv.ofEq _ _ hS)

variable [∀ n, Module.Free Q ((unitCokernel A).grading n)] [∀ n, Module.Free Q (U.grading n)]
  (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥) (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥)
  (hε : DifferentialGradedModule.IsQuasiIsomorphism (augmentationHom ε))
  (η : U ⟶ ofAugmentation ε M)
  (hη : DifferentialGradedModule.IsQuasiIsomorphism (toBaseHom η))

include hA hU hε hη in
/-- A cycle of $F(A,U)$ of degree `n + 1` on which the augmentation vanishes is the differential of
an element of degree `n`. -/
theorem exists_barD_eq_of_resolutionAugmentation_eq_zero {n : ℤ}
    {x : BarCarrier (augmentationModule ε) U}
    (hx : x ∈ barGrading (augmentationModule ε) U (n + 1))
    (hx0 : barD (augmentationModule ε) U x = 0) (hxη : resolutionAugmentation η x = 0) :
    ∃ y ∈ barGrading (augmentationModule ε) U n, barD (augmentationModule ε) U y = x := by
  obtain ⟨y, hy, hy0, z, hz, hzx⟩ := (CochainComplex.quasiIso_ofEndomorphismMap_iff.1
    (quasiIso_barComplexMap hA hU hε)).2 n x hx hx0
  have hηy : augmentedMap ε U η (barAugmentation U y) = 0 := by
    have h : barMap U (augmentationHom ε) y = x - barD (augmentationModule ε) U z := by
      rw [hzx, sub_sub_cancel]
    rw [← resolutionAugmentation_barMap, h, map_sub, hxη, resolutionAugmentation_barD, sub_zero]
  obtain ⟨u, hu, huy⟩ := (hη (n + 1)).2 (barAugmentation U y) (barAugmentation_mem U hy)
    ((barAugmentation_barD U y).symm.trans ((congrArg _ hy0).trans (map_zero _)))
    ⟨(0 : M), zero_mem _, (map_zero _).trans hηy.symm⟩
  rw [add_sub_cancel_right] at hu
  obtain ⟨w, hw, hwy⟩ := exists_barD_eq_of_barAugmentation_eq U hy hy0 hu huy
  refine ⟨barMap U (augmentationHom ε) w + z, add_mem (barMap_mem U _ hw) hz, ?_⟩
  rw [map_add, ← barMap_barD, hwy, hzx]
  abel

include hA hU hε in
/-- **Theorem 3.1.1** [Avr98]. Let $\epsilon\colon A\to R$ be a quasi-isomorphism of differential
graded `Q`-algebras and $\eta\colon U\to M$ a quasi-isomorphism of differential graded `A`-modules
from `U` to the `R`-module `M`, with `A` and `U` zero in negative homological degrees. If the
`Q`-modules $\operatorname{Coker}(Q\to A)_i$ and $U_i$ are free, then $F(A,U)$ is a free resolution
of `M` over `R`: the modules $F_n(A,U)$ are free and the sequence
$\dots\to F_1(A,U)\to F_0(A,U)\to M\to0$ is exact.

Source statement: "Let $\epsilon^A\colon A\to R$ be a DG algebra resolution over $Q$ with structure
map $\eta^A\colon Q\to A$, and let $\epsilon^U\colon U\to M$ be a DG module resolution of $M$ over
$A$. With $\overline A=(R\otimes_Q\operatorname{Coker}\eta^A)$ and $\overline U=(R\otimes_QU)$, set
$F_n(A,U)=\bigoplus_{p+i_1+\dots+i_p+j=n}\overline A_{i_1}\otimes_R\dots\otimes_R\overline A_{i_p}
\otimes_R\overline U_j$ [...]. The homomorphisms
$\partial=\partial'+\partial''\colon F_n(A,U)\to F_{n-1}(A,U)$ make $F(A,U)$ into a complex of
$R$-modules. If the $Q$-modules $\operatorname{Coker}\eta^A_i$ and $U_i$ are free for all $i$, then
it is a free resolution of $M$ over $R$."

The term of $F_n(A,U)$ with index `p` is a part of
$R\otimes_Q(\Sigma\widetilde A)^{\otimes p}\otimes_QU$; the differentials $\partial'$ and
$\partial''$ on its elements are `DifferentialGraded.LeftModule.barD'_resolutionWord` and
`DifferentialGraded.LeftModule.barD''_resolutionWord`. The algebra `A` need not be graded
commutative. -/
@[paper Avr98 "3.1.1"]
theorem resolution_exact (η : U ⟶ ofAugmentation ε M)
    (hη : DifferentialGradedModule.IsQuasiIsomorphism (toBaseHom η)) :
    (∀ n, Module.Free R (resolutionTerm ε U n)) ∧
      (∀ n, LinearMap.range (resolutionD ε U (n + 1)) = LinearMap.ker (resolutionD ε U n)) ∧
      LinearMap.range (resolutionD ε U 0) =
        LinearMap.ker (resolutionAugmentation η ∘ₗ (resolutionTerm ε U 0).subtype) ∧
      Function.Surjective (resolutionAugmentation η ∘ₗ (resolutionTerm ε U 0).subtype) := by
  have hdeg (n : ℕ) : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
  refine ⟨free_resolutionTerm ε, fun n ↦ le_antisymm ?_ fun x hx ↦ ?_,
    le_antisymm ?_ fun x hx ↦ ?_, fun m ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact Subtype.ext (barD_barD (augmentationModule ε) U x.1)
  · obtain ⟨y, hy, hyx⟩ := exists_barD_eq_of_resolutionAugmentation_eq_zero hA hU hε η hη
      (n := -((n + 1 + 1 : ℕ) : ℤ)) (x := x.1) (hdeg (n + 1) ▸ x.2) (congrArg Subtype.val hx)
      (resolutionAugmentation_eq_zero η (by lia) x.2)
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  · rintro _ ⟨x, rfl⟩
    exact resolutionAugmentation_barD η x.1
  · have h := barD_mem (augmentationModule ε) U x.2
    rw [barGrading_eq_bot (V := augmentationModule ε) hA hU
      (fun k hk ↦ degreeZeroGrading_eq_bot Q R hk.ne') _ (by simp), Submodule.mem_bot] at h
    obtain ⟨y, hy, hyx⟩ := exists_barD_eq_of_resolutionAugmentation_eq_zero hA hU hε η hη
      (n := -((0 + 1 : ℕ) : ℤ)) (x := x.1) (hdeg 0 ▸ x.2) h hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  · obtain ⟨u, hu, _, z, hz, hzu⟩ := (hη 0).1 m ((zeroGrading_zero Q M).ge trivial) rfl
    have hum : augmentedMap ε U η u = m := (sub_eq_zero.1 hzu.symm).symm
    have hmem : barMk (augmentationModule ε) U 0 (augmentationOne ε ⊗ₜ u) ∈
        resolutionTerm ε U 0 := by
      refine barMk_mem _ U ?_
      exact absModTmul_mem (augmentationModule ε) (barStages U 0).toBase 0 0 _ _
        ((degreeZeroGrading_zero Q R).ge trivial) hu
    refine ⟨⟨_, hmem⟩, (resolutionAugmentation_barMk_zero η _ u).trans ?_⟩
    exact (one_smul R _).trans hum

end Resolution

end DifferentialGraded.LeftModule
