/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.LinearAlgebra.Pi
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.ExteriorHomology
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StrictCommDGAlgebra
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.DegreeZeroCore
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.ExteriorFreeDividedPowers
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.SquareZeroLiftStage
public import StacksFrontier.RingTheory.Koszul.DualExactness
public import StacksFrontier.RingTheory.Koszul.Relations

/-!
# The Koszul algebra as a differential graded algebra

For elements $c_1, \dots, c_e$ of a ring $Q$, the Koszul algebra
$Q\langle x_1, \dots, x_e \mid \partial x_i = c_i\rangle$ is the exterior algebra $\bigwedge Q^e$
with the Koszul differential.  If $c$ is a regular sequence, it resolves $Q/(c)$.  Its base change
along $Q \to R$ is the Koszul algebra of the images of the $c_i$.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.koszulAlgebra`: the Koszul algebra.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.koszulAugmentation`: the map from the Koszul
  algebra to a `Q`-algebra, zero on the variables.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.koszulBaseChange`: the map
  $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `isQuasiIso_koszulAugmentation`: the Koszul algebra of a Koszul-regular sequence is a resolution.
* `koszulBaseChange_bijective`, `koszulBaseChange_mem_grade_iff`, `koszulBaseChange_differential`:
  the base change of a Koszul algebra is a Koszul algebra.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 6.1.8 and Corollary 6.1.9.
* [Stacks] The Stacks Project, Tags 062F and 0623.

## Tags

Koszul complex, differential graded algebra, regular sequence, base change
-/

@[expose] public section

namespace DividedPowers.TateResolution

open scoped ExteriorAlgebra TensorProduct

universe u w

namespace StrictCommDGAlgebra

attribute [local instance] isDifferentialGradedAlgebra_contraction

variable {Q : Type u} [CommRing Q] {e : ℕ} (c : Fin e → Q)

/-- The Koszul algebra $Q\langle x_1, \dots, x_e \mid \partial x_i = c_i\rangle$: the exterior
algebra $\bigwedge Q^e$ with the Koszul differential of $c$. -/
noncomputable def koszulAlgebra : StrictCommDGAlgebra.{u, u} Q where
  carrier := ExteriorAlgebra Q (Fin e → Q)
  grade := exteriorGrade Q (Fin e → Q)
  differential := Koszul.contraction (Koszul.seqDual c)

/-- In the Koszul algebra of $c$, the differential of $x_i$ is $c_i$. -/
theorem differential_koszulAlgebra_exteriorGen (i : Fin e) :
    (koszulAlgebra c).differential (exteriorGen Q e i) =
      algebraMap Q (koszulAlgebra c).carrier (c i) :=
  (Koszul.contraction_ι _ _).trans (congrArg _ (by simp [Koszul.seqDual_apply, Pi.single_apply]))

/-- The Koszul algebra is a projective module, being free. -/
theorem projective_koszulAlgebra : Module.Projective Q (koszulAlgebra c).carrier :=
  (projective_carrier_iff _).2 fun n ↦
    inferInstanceAs (Module.Projective Q (⋀[Q]^n (Fin e → Q)))

/-! ### The augmentation -/

section Augmentation

variable (S : Type w) [CommRing S] [Algebra Q S]

/-- The map from the Koszul algebra of $c$ to a `Q`-algebra $S$ that is zero on the variables. -/
noncomputable def koszulAugmentation : (koszulAlgebra c).carrier →ₐ[Q] S :=
  ExteriorAlgebra.lift Q ⟨0, fun _ ↦ zero_mul _⟩

/-- The augmentation is zero on the variables. -/
theorem koszulAugmentation_ι (m : Fin e → Q) :
    koszulAugmentation c S (ExteriorAlgebra.ι Q m) = 0 :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

/-- The augmentation is the map $\bigwedge Q^e \to \bigwedge 0 = S$ induced by $Q^e \to 0$. -/
theorem mapₛₗ_zero_eq_algebraMap_koszulAugmentation (a : ExteriorAlgebra Q (Fin e → Q)) :
    ExteriorAlgebra.mapₛₗ (algebraMap Q S)
      (0 : (Fin e → Q) →ₛₗ[algebraMap Q S] (Fin 0 → S)) a =
      algebraMap S _ (koszulAugmentation c S a) := by
  refine RingHom.congr_fun (ExteriorAlgebra.ringHom_ext (g := (algebraMap S _).comp
    (koszulAugmentation c S).toRingHom) (fun q ↦ ?_) fun m ↦ ?_) a
  · rw [ExteriorAlgebra.mapₛₗ_algebraMap]
    exact congrArg _ ((koszulAugmentation c S).commutes q).symm
  · rw [ExteriorAlgebra.mapₛₗ_ι, LinearMap.zero_apply, map_zero]
    exact ((congrArg (algebraMap S (ExteriorAlgebra S (Fin 0 → S)))
      (koszulAugmentation_ι c S m)).trans (map_zero _)).symm

/-- The augmentation is zero in positive degrees. -/
theorem koszulAugmentation_eq_zero {n : ℕ} {a : ExteriorAlgebra Q (Fin e → Q)}
    (ha : a ∈ ⋀[Q]^(n + 1) (Fin e → Q)) : koszulAugmentation c S a = 0 := by
  have h := ExteriorAlgebra.mapₛₗ_mem_exteriorPower (algebraMap Q S)
    (0 : (Fin e → Q) →ₛₗ[algebraMap Q S] (Fin 0 → S)) (n + 1) ha
  rw [ExteriorAlgebra.exteriorPower_eq_bot, Submodule.mem_bot,
    mapₛₗ_zero_eq_algebraMap_koszulAugmentation c S] at h
  exact (ExteriorAlgebra.algebraMap_leftInverse (R := S) (Fin 0 → S)).injective
    (h.trans (map_zero _).symm)

variable {S c}

/-- If the $c_i$ are zero in $S$, then the augmentation is zero on the boundaries. -/
theorem koszulAugmentation_contraction (hc : ∀ i, algebraMap Q S (c i) = 0)
    (a : ExteriorAlgebra Q (Fin e → Q)) :
    koszulAugmentation c S (Koszul.contraction (Koszul.seqDual c) a) = 0 := by
  refine (ExteriorAlgebra.algebraMap_leftInverse (R := S) (Fin 0 → S)).injective ?_
  rw [← mapₛₗ_zero_eq_algebraMap_koszulAugmentation c S, map_zero,
    Koszul.mapₛₗ_contraction _ _ _ 0 (fun m ↦ ?_), Koszul.contraction_zero, LinearMap.zero_apply]
  rw [Koszul.seqDual_apply, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, hc, mul_zero]

/-- The boundaries of degree $0$ of the Koszul algebra are the ideal $(c)$ (AxiomMath's
`Koszul.range_d_zero`): an element of degree $0$ that maps to $0$ in $S = Q/(c)$ is a boundary. -/
theorem exists_contraction_seqDual_eq_of_mem_zero
    (hker : RingHom.ker (algebraMap Q S) = Ideal.span (Set.range c))
    {a : ExteriorAlgebra Q (Fin e → Q)} (ha : a ∈ ⋀[Q]^0 (Fin e → Q))
    (h : koszulAugmentation c S a = 0) :
    ∃ a' ∈ ⋀[Q]^1 (Fin e → Q), Koszul.contraction (Koszul.seqDual c) a' = a := by
  obtain ⟨q, rfl⟩ := ExteriorAlgebra.mem_exteriorPower_zero_iff.1 ha
  replace h := ((koszulAugmentation c S).commutes q).symm.trans h
  rw [← RingHom.mem_ker, hker, ← Koszul.range_d_zero] at h
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h
  refine ⟨x, x.2, ?_⟩
  rw [← Koszul.d_apply_coe, ← hx, ← Koszul.coe_zeroEquiv_symm]
  simp

variable (S c)

/-- **The Koszul algebra of a Koszul-regular sequence resolves the quotient.**  If $c$ is
Koszul-regular and $S = Q/(c)$, then the augmentation from the Koszul algebra of $c$ to $S$ is a
quasi-isomorphism (AxiomMath's `Koszul.exists_d_eq_of_isKoszulRegular`; Stacks, Tag 0623).  A
regular sequence is Koszul-regular by AxiomMath's
`Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular` (Stacks, Tag 062F). -/
theorem isQuasiIso_koszulAugmentation (hc : Koszul.IsKoszulRegular c)
    (hS : Function.Surjective (algebraMap Q S))
    (hker : RingHom.ker (algebraMap Q S) = Ideal.span (Set.range c)) :
    IsQuasiIso (koszulAlgebra c).grade (koszulAlgebra c).differential (degreeZeroGrade S S) 0
      (koszulAugmentation c S).toRingHom where
  map_mem_grade
    | 0, _, _ => mem_degreeZeroGrade_zero S S _
    | _ + 1, _, ha => (koszulAugmentation_eq_zero c S ha).symm ▸ zero_mem _
  map_differential := koszulAugmentation_contraction fun i ↦
    RingHom.mem_ker.1 (hker ▸ Ideal.subset_span ⟨i, rfl⟩)
  exists_differential_eq
    | 0, a, ha, _, _, _, hab => exists_contraction_seqDual_eq_of_mem_zero hker ha hab.symm
    | n + 1, a, ha, hda, _, _, _ => by
      obtain ⟨w, hw⟩ := Koszul.exists_d_eq_of_isKoszulRegular hc n ⟨a, ha⟩ (Subtype.ext hda)
      exact ⟨(w : ExteriorAlgebra Q (Fin e → Q)), w.2, congrArg Subtype.val hw⟩
  exists_map_add_differential
    | 0, b, _, _ => by
      obtain ⟨q, rfl⟩ := hS b
      exact ⟨algebraMap Q _ q, SetLike.algebraMap_mem_graded (exteriorGrade Q _) q,
        CliffordAlgebra.contractLeft_algebraMap _ _ q, 0, zero_mem _,
        (sub_eq_zero.2 ((koszulAugmentation c S).commutes q).symm).symm⟩
    | n + 1, b, hb, _ => ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by
      rw [eq_zero_of_mem_degreeZeroGrade S S n.succ_ne_zero hb, map_zero, map_zero, sub_zero]⟩

end Augmentation

/-! ### Base change -/

section BaseChange

variable (Q e) in
/-- The map $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$. -/
noncomputable def koszulBaseChange (R : Type w) [CommRing R] [Algebra Q R] :
    R ⊗[Q] ExteriorAlgebra Q (Fin e → Q) →ₐ[R] ExteriorAlgebra R (Fin e → R) :=
  (ExteriorAlgebra.map (TensorProduct.piScalarRight Q R R (Fin e)).toLinearMap).comp
    (ExteriorAlgebra.baseChangeEquiv Q (Fin e → Q) R).toAlgHom

variable (R : Type w) [CommRing R] [Algebra Q R]

/-- The map $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$ sends $1 \otimes m$, for $m$ in $Q^e$, to
the image of $m$ in $R^e$. -/
theorem koszulBaseChange_one_tmul_ι (m : Fin e → Q) :
    koszulBaseChange Q e R (1 ⊗ₜ ExteriorAlgebra.ι Q m) =
      ExteriorAlgebra.ι R fun i ↦ algebraMap Q R (m i) := by
  refine (congrArg (ExteriorAlgebra.map _)
    (ExteriorAlgebra.baseChangeEquiv_apply Q (Fin e → Q) R 1 m)).trans
      ((ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (funext fun i ↦ ?_)))
  exact (congrFun (TensorProduct.piScalarRightHom_tmul Q R R (Fin e) 1 m) i).trans
    (Algebra.algebraMap_eq_smul_one _).symm

/-- The map $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$ sends $1 \otimes x_i$ to $x_i$. -/
theorem koszulBaseChange_one_tmul_exteriorGen (i : Fin e) :
    koszulBaseChange Q e R (1 ⊗ₜ exteriorGen Q e i) = exteriorGen R e i := by
  rw [exteriorGen_eq, koszulBaseChange_one_tmul_ι, exteriorGen_eq]
  refine congrArg _ (funext fun j ↦ ?_)
  obtain rfl | h := eq_or_ne j i <;> simp [*]

/-- The map $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$ is an isomorphism. -/
theorem koszulBaseChange_bijective : Function.Bijective (koszulBaseChange Q e R) :=
  (ExteriorAlgebra.mapAlgEquiv (TensorProduct.piScalarRight Q R R (Fin e))).bijective.comp
    (ExteriorAlgebra.baseChangeEquiv Q (Fin e → Q) R).bijective

/-- The map $\bigwedge Q^e \to R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$ is the one induced by
$Q^e \to R^e$. -/
theorem koszulBaseChange_one_tmul (b : ExteriorAlgebra Q (Fin e → Q)) :
    koszulBaseChange Q e R (1 ⊗ₜ b) =
      ExteriorAlgebra.mapₛₗ (algebraMap Q R) ((algebraMap Q R).compLeftₛₗ (Fin e)) b := by
  refine RingHom.congr_fun (f := (koszulBaseChange Q e R).toRingHom.comp
    (Algebra.TensorProduct.includeRight : _ →ₐ[Q] R ⊗[Q] _).toRingHom)
    (ExteriorAlgebra.ringHom_ext (fun q ↦ ?_) fun m ↦ ?_) b
  · rw [ExteriorAlgebra.mapₛₗ_algebraMap]
    refine (congrArg (koszulBaseChange Q e R) ?_).trans ((koszulBaseChange Q e R).commutes _)
    exact (Algebra.TensorProduct.includeRight.commutes q).trans
      (IsScalarTower.algebraMap_apply Q R _ q)
  · rw [ExteriorAlgebra.mapₛₗ_ι]
    exact koszulBaseChange_one_tmul_ι R m

/-- The map $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$ preserves and reflects the degrees. -/
theorem koszulBaseChange_mem_grade_iff (n : ℕ) (y : ((koszulAlgebra c).baseChange R).carrier) :
    koszulBaseChange Q e R y ∈ exteriorGrade R (Fin e → R) n ↔
      y ∈ ((koszulAlgebra c).baseChange R).grade n := by
  refine mem_grade_iff_of_injective ((koszulAlgebra c).baseChange R).grade
    (exteriorGrade R (Fin e → R)) (θ := (koszulBaseChange Q e R).toRingHom)
    (koszulBaseChange_bijective R).1 (fun n y hy ↦ ?_) n y
  refine Submodule.baseChange_induction _ R
    (p := fun y ↦ koszulBaseChange Q e R y ∈ exteriorGrade R (Fin e → R) n)
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun t b hb ↦ ?_) hy
  rw [← mul_one t, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, koszulBaseChange_one_tmul]
  exact Submodule.smul_mem _ _ (ExteriorAlgebra.mapₛₗ_mem_exteriorPower _ _ n hb)

/-- The map $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$ carries the base change of the Koszul
differential of $c$ to the Koszul differential of the image of $c$ in $R$. -/
theorem koszulBaseChange_contraction (y : R ⊗[Q] ExteriorAlgebra Q (Fin e → Q)) :
    koszulBaseChange Q e R ((Koszul.contraction (Koszul.seqDual c)).baseChange R y) =
      Koszul.contraction (Koszul.seqDual fun i ↦ algebraMap Q R (c i))
        (koszulBaseChange Q e R y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t b =>
    rw [LinearMap.baseChange_tmul, ← mul_one t, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, koszulBaseChange_one_tmul,
      koszulBaseChange_one_tmul]
    refine congrArg _ (Koszul.mapₛₗ_contraction _ _ _ _ (fun m ↦ ?_) b)
    rw [Koszul.seqDual_apply, Koszul.seqDual_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _

/-- The map $R \otimes_Q \bigwedge Q^e \to \bigwedge R^e$ commutes with the differentials of the
base change of the Koszul algebra of $c$ and of the Koszul algebra of the image of $c$ in $R$. -/
theorem koszulBaseChange_differential (y : ((koszulAlgebra c).baseChange R).carrier) :
    koszulBaseChange Q e R (((koszulAlgebra c).baseChange R).differential y) =
      (koszulAlgebra fun i ↦ algebraMap Q R (c i)).differential (koszulBaseChange Q e R y) :=
  koszulBaseChange_contraction c R y

end BaseChange

end StrictCommDGAlgebra

end DividedPowers.TateResolution
