/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleComposition
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryProducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorLeftPropertyP
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.Pi
public import Preliminaries.DifferentialGradedAlgebra.GradedComplexTensor
public import Preliminaries.DividedPowerAlgebra.TateResolution.KoszulAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.KoszulExtension
public import Preliminaries.DividedPowerAlgebra.TateResolution.PolynomialDifferential
public import Preliminaries.MoreOnAlgebra.Regular

/-!
# The Koszul extension as a tensor product

Let $B$ be a strictly graded-commutative differential graded algebra over a ring $Q$, let
$f_1, \dots, f_r$ be elements of $Q$ and let
$A = Q\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$ be the Koszul algebra.  Then
$B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$ is $B \otimes_Q A$.  Hence, by
[Avr98, Proposition 1.3.2] over $Q$, the resolutions $\alpha : A \to R = Q/(f)$ and
$\beta : B \to S$ induce quasi-isomorphisms
$R \otimes_Q B \leftarrow B\langle y_1, \dots, y_r\rangle \to \bigwedge S^r$.  For
$B \otimes_Q \alpha$ the complex $B$ consists of projective modules and is a direct summand of a
complex of free ones.

## Main definitions

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `koszulAlgebraHom`: the map $A \to B\langle y_1, \dots, y_r\rangle$.
* `koszulExtensionOfTensor`, `koszulExtensionOfExteriorTensor`: the isomorphisms $b \otimes a
  \mapsto b a$ and $a \otimes b \mapsto a b$ from $B \otimes_Q A$ and $A \otimes_Q B$ to
  $B\langle y_1, \dots, y_r\rangle$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `koszulExtensionOfTensor_bijective`, `koszulExtensionOfExteriorTensor_bijective`: they are
  bijective.
* `exists_isQuasiIso_koszulExtension_baseChange`: the quasi-isomorphism $B \otimes_Q \alpha$.
* `exists_isQuasiIso_koszulExtension_exteriorAlgebra`: the quasi-isomorphism $\beta \otimes_Q A$.

## Implementation notes

The two orders of the factors avoid signs: a quasi-isomorphism is tensored on the right with a
complex of projective modules, which is $B$ for $\alpha$ and $A$ for $\beta$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.3.2 and Theorem 6.1.8.

## Tags

Koszul complex, differential graded algebra, tensor product, quasi-isomorphism, exterior algebra
-/

@[expose] public section

namespace DividedPowers.TateResolution

open OddVariableExtension DifferentialGraded
open scoped ExteriorAlgebra TensorProduct

universe u v w

namespace StrictCommDGAlgebra

variable {Q : Type u} [CommRing Q]

/-- The Leibniz rule with a homogeneous left factor and an arbitrary right factor. -/
theorem differential_mul_of_mem_grade (B : StrictCommDGAlgebra.{u, v} Q) {i : ℕ} {x : B.carrier}
    (hx : x ∈ B.grade i) (y : B.carrier) :
    B.differential (x * y) = B.differential x * y + (-1 : Q) ^ i • (x * B.differential y) :=
  leibniz_of_mem_grade_left B.grade B.differential.toAddMonoidHom
    (fun _ _ _ _ ↦ IsDifferentialGradedAlgebra.leibniz) hx y

/-- The underlying complex of a differential graded algebra. -/
theorem isGradedComplex (B : StrictCommDGAlgebra.{u, v} Q) :
    IsGradedComplex B.grade B.differential where
  map_mem _ _ := IsDifferentialGradedAlgebra.d_mem
  map_grade_zero _ := IsDifferentialGradedAlgebra.d_grade_zero
  map_map := IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := B.grade)

section KoszulAlgebraHom

variable (B : StrictCommDGAlgebra.{u, v} Q) (r : ℕ) (f : Fin r → Q)

/-- The homomorphism $Q\langle y_1, \dots, y_r\rangle \to B\langle y_1, \dots, y_r\rangle$. -/
noncomputable def koszulAlgebraHom :
    ExteriorAlgebra Q (Fin r → Q) →ₐ[Q] (B.koszulExtension r f).carrier :=
  ExteriorAlgebra.lift Q ⟨Fintype.linearCombination Q (B.koszulExtensionGenerator r f), fun m ↦
    mul_self_eq_zero_of_mem_odd (B.koszulExtension r f).grade 1 odd_one (by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (B.koszulExtensionGenerator_mem_grade f i))⟩

variable {r}

/-- Let $y_1, \dots, y_r$ be the variables of degree one adjoined to `B` with $\partial y_j = f_j$.
The homomorphism from the exterior algebra of $Q^r$ to $B\langle y_1, \dots, y_r\rangle$ sends a
vector `m` to $\sum_i m_i y_i$. -/
theorem koszulAlgebraHom_ι (m : Fin r → Q) : B.koszulAlgebraHom r f (ExteriorAlgebra.ι Q m) =
    ∑ i, m i • B.koszulExtensionGenerator r f i :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

/-- Let $y_1, \dots, y_r$ be the variables of degree one adjoined to `B` with $\partial y_j = f_j$.
The image of a vector of $Q^r$ in $B\langle y_1, \dots, y_r\rangle$ has degree one. -/
theorem koszulAlgebraHom_ι_mem_grade (m : Fin r → Q) :
    B.koszulAlgebraHom r f (ExteriorAlgebra.ι Q m) ∈ (B.koszulExtension r f).grade 1 := by
  rw [koszulAlgebraHom_ι]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (B.koszulExtensionGenerator_mem_grade f i)

/-- The homomorphism from the exterior algebra of $Q^r$ to $B\langle y_1, \dots, y_r\rangle$ sends
$\bigwedge^n Q^r$ into degree `n`. -/
theorem koszulAlgebraHom_mem_grade {n : ℕ} {a : ExteriorAlgebra Q (Fin r → Q)}
    (ha : a ∈ ⋀[Q]^n (Fin r → Q)) :
    B.koszulAlgebraHom r f a ∈ (B.koszulExtension r f).grade n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨q, rfl⟩ := ExteriorAlgebra.mem_exteriorPower_zero_iff.1 ha
    rw [AlgHom.commutes]
    exact SetLike.algebraMap_mem_graded _ q
  | succ n ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun a ha b hb ↦ ?_) fun a b ha hb ↦ ?_
    · obtain ⟨m, rfl⟩ := hb
      rw [map_mul]
      exact SetLike.mul_mem_graded (ih ha) (B.koszulAlgebraHom_ι_mem_grade f m)
    · rw [map_add]
      exact add_mem ha hb

/-- The homomorphism from the exterior algebra of $Q^r$ to
$B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$ commutes with the differentials, where the
differential of the exterior algebra is the contraction by $f_1, \dots, f_r$. -/
theorem differential_koszulAlgebraHom (a : ExteriorAlgebra Q (Fin r → Q)) :
    (B.koszulExtension r f).differential (B.koszulAlgebraHom r f a) =
      B.koszulAlgebraHom r f (Koszul.contraction (Koszul.seqDual f) a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap q =>
    refine ((congrArg _ (AlgHom.commutes _ q)).trans
      (IsDifferentialGradedAlgebra.d_grade_zero (SetLike.algebraMap_mem_graded
        (B.koszulExtension r f).grade q))).trans ?_
    exact (congrArg _ (CliffordAlgebra.contractLeft_algebraMap _ _ q)).trans (map_zero _) |>.symm
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    have h : Koszul.contraction (Koszul.seqDual f) (ExteriorAlgebra.ι Q m * x) =
      Koszul.seqDual f m • x - ExteriorAlgebra.ι Q m * Koszul.contraction (Koszul.seqDual f) x :=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    have h' : (B.koszulExtension r f).differential (B.koszulAlgebraHom r f (ExteriorAlgebra.ι Q m))
        = algebraMap Q _ (Koszul.seqDual f m) := by
      rw [koszulAlgebraHom_ι, map_sum, Koszul.seqDual_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, differential_koszulExtensionGenerator, map_mul, Algebra.smul_def]
    change (B.koszulExtension r f).differential (B.koszulAlgebraHom r f (ExteriorAlgebra.ι Q m * x))
      = B.koszulAlgebraHom r f (Koszul.contraction (Koszul.seqDual f) (ExteriorAlgebra.ι Q m * x))
    rw [h, map_mul, differential_mul_of_mem_grade _ (B.koszulAlgebraHom_ι_mem_grade f m), h', hx,
      map_sub, map_mul, map_smul, ← Algebra.smul_def, pow_one, neg_one_smul, sub_eq_add_neg]

end KoszulAlgebraHom

/-! ### The Koszul extension is a tensor product -/

section Step

variable (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ}

variable (Q r) in
/-- An element of $\bigwedge Q^{r+1}$ is uniquely $a + b y_{r+1}$ with $a, b$ in $\bigwedge Q^r$. -/
noncomputable def exteriorSnocEquiv :
    (ExteriorAlgebra Q (Fin r → Q) × ExteriorAlgebra Q (Fin r → Q)) ≃ₗ[Q]
      ExteriorAlgebra Q (Fin (r + 1) → Q) :=
  (coefficients (exteriorGrade Q (Fin r → Q)) 1).symm ≪≫ₗ
    (LinearEquiv.ofBijective (ExteriorOddVariable.hom (R := Q) (M := Fin r → Q)).toLinearMap
      ⟨ExteriorOddVariable.hom_injective, ExteriorOddVariable.hom_surjective⟩) ≪≫ₗ
    (ExteriorAlgebra.mapAlgEquiv (Fin.snocLinearEquiv Q r)).toLinearEquiv


/-- The isomorphism `exteriorSnocEquiv` sends a pair `(a, b)` of elements of $\bigwedge Q^r$ to
$a + b y_{r+1}$, where $\bigwedge Q^r$ is mapped to $\bigwedge Q^{r+1}$ by the inclusion of the
first `r` coordinates and $y_{r+1}$ is the last basis vector. -/
theorem exteriorSnocEquiv_apply (a b : ExteriorAlgebra Q (Fin r → Q)) :
    exteriorSnocEquiv Q r (a, b) =
      ExteriorAlgebra.map ((Fin.snocLinearEquiv Q r).toLinearMap ∘ₗ LinearMap.inl Q _ Q) a +
        ExteriorAlgebra.map ((Fin.snocLinearEquiv Q r).toLinearMap ∘ₗ LinearMap.inl Q _ Q) b *
          ExteriorAlgebra.ι Q (Pi.single (Fin.last r) 1) := by
  have h (a : ExteriorAlgebra Q (Fin r → Q)) : ExteriorAlgebra.map
      (Fin.snocLinearEquiv Q r).toLinearMap (ExteriorOddVariable.incl a) = ExteriorAlgebra.map
        ((Fin.snocLinearEquiv Q r).toLinearMap ∘ₗ LinearMap.inl Q _ Q) a :=
    AlgHom.congr_fun (ExteriorAlgebra.map_comp_map _ _) a
  refine (map_add (ExteriorAlgebra.map (Fin.snocLinearEquiv Q r).toLinearMap) _ _).trans ?_
  rw [map_mul]
  refine congrArg₂ _ (h a) (congrArg₂ _ (h b) ?_)
  rw [ExteriorOddVariable.gen, ExteriorAlgebra.map_apply_ι]
  exact congrArg _ (Fin.snocLinearEquiv_zero_one Q r)

/-- On the exterior algebra of the first `r` coordinates of $Q^{r+1}$, the homomorphism to
$B\langle y_1, \dots, y_{r+1}\rangle$ is the homomorphism to $B\langle y_1, \dots, y_r\rangle$
followed by the inclusion. -/
theorem koszulAlgebraHom_map_inl (f : Fin (r + 1) → Q) (a : ExteriorAlgebra Q (Fin r → Q)) :
    B.koszulAlgebraHom (r + 1) f (ExteriorAlgebra.map
      ((Fin.snocLinearEquiv Q r).toLinearMap ∘ₗ LinearMap.inl Q _ Q) a) =
      (B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r))
        (B.koszulAlgebraHom r (Fin.init f) a) := by
  refine AlgHom.congr_fun (φ₁ := (B.koszulAlgebraHom (r + 1) f).comp (ExteriorAlgebra.map
    ((Fin.snocLinearEquiv Q r).toLinearMap ∘ₗ LinearMap.inl Q _ Q)))
    (φ₂ := ((B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r))).comp
      (B.koszulAlgebraHom r (Fin.init f))) (ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)) a
  refine (congrArg (B.koszulAlgebraHom (r + 1) f) (ExteriorAlgebra.map_apply_ι _ m)).trans ?_
  refine (B.koszulAlgebraHom_ι f _).trans ?_
  refine Eq.trans ?_ (congrArg ((B.koszulExtension r (Fin.init f)).adjoinOneInclusion
    (f (Fin.last r))) (B.koszulAlgebraHom_ι (Fin.init f) m)).symm
  have h₁ (i : Fin r) : (Fin.snocLinearEquiv Q r (m, 0)) i.castSucc = m i :=
    Fin.snoc_castSucc (α := fun _ ↦ Q) 0 m i
  have h₂ : (Fin.snocLinearEquiv Q r (m, 0)) (Fin.last r) = 0 := Fin.snoc_last (α := fun _ ↦ Q) 0 m
  rw [map_sum]
  refine (Fin.sum_univ_castSucc _).trans ?_
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· • ·) (h₁ i)
    (B.koszulExtensionGenerator_castSucc f i)) ((congrArg (· • _) h₂).trans (zero_smul Q _))).trans
    ((add_zero _).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  exact (map_smul ((B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r))) _ _).symm

/-- The Koszul extension by $r + 1$ scalars in the coordinates $a + b y_{r+1}$. -/
theorem koszulAlgebraHom_exteriorSnocEquiv (f : Fin (r + 1) → Q)
    (a b : ExteriorAlgebra Q (Fin r → Q)) :
    B.koszulAlgebraHom (r + 1) f (exteriorSnocEquiv Q r (a, b)) =
      (inclusion (B.koszulExtension r (Fin.init f)).grade 1
          (B.koszulAlgebraHom r (Fin.init f) a) +
        inclusion (B.koszulExtension r (Fin.init f)).grade 1
          (B.koszulAlgebraHom r (Fin.init f) b) *
          generator (B.koszulExtension r (Fin.init f)).grade 1 :
        OddVariableExtension (B.koszulExtension r (Fin.init f)).grade 1) := by
  rw [exteriorSnocEquiv_apply, map_add, map_mul, koszulAlgebraHom_map_inl,
    koszulAlgebraHom_map_inl]
  refine congrArg (fun y : ((B.koszulExtension r (Fin.init f)).adjoinOne (f (Fin.last r))).carrier ↦
    (B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r)) _ +
      (B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r)) _ * y) ?_
  refine (B.koszulAlgebraHom_ι f _).trans ?_
  rw [Finset.sum_eq_single (Fin.last r) (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul])
    (by simp), Pi.single_eq_same, one_smul, koszulExtensionGenerator_last]
  rfl

end Step

section Bijective

variable (B : StrictCommDGAlgebra.{u, v} Q) (r : ℕ) (f : Fin r → Q)

/-- The map $B \otimes_Q Q\langle y_1, \dots, y_r\rangle \to B\langle y_1, \dots, y_r\rangle$,
$b \otimes a \mapsto b a$. -/
noncomputable def koszulExtensionOfTensor :
    B.carrier ⊗[Q] ExteriorAlgebra Q (Fin r → Q) →ₗ[Q] (B.koszulExtension r f).carrier :=
  LinearMap.mul' Q _ ∘ₗ TensorProduct.map (B.koszulExtensionInclusion r f).toLinearMap
    (B.koszulAlgebraHom r f).toLinearMap

/-- The map $Q\langle y_1, \dots, y_r\rangle \otimes_Q B \to B\langle y_1, \dots, y_r\rangle$,
$a \otimes b \mapsto a b$. -/
noncomputable def koszulExtensionOfExteriorTensor :
    ExteriorAlgebra Q (Fin r → Q) ⊗[Q] B.carrier →ₗ[Q] (B.koszulExtension r f).carrier :=
  LinearMap.mul' Q _ ∘ₗ TensorProduct.map (B.koszulAlgebraHom r f).toLinearMap
    (B.koszulExtensionInclusion r f).toLinearMap

variable {r}

/-- The map $B \otimes_Q Q\langle y_1, \dots, y_r\rangle \to B\langle y_1, \dots, y_r\rangle$ sends
$b \otimes a$ to the product $b a$. -/
theorem koszulExtensionOfTensor_tmul (b : B.carrier) (a : ExteriorAlgebra Q (Fin r → Q)) :
    B.koszulExtensionOfTensor r f (b ⊗ₜ a) =
      B.koszulExtensionInclusion r f b * B.koszulAlgebraHom r f a :=
  rfl

/-- The map $Q\langle y_1, \dots, y_r\rangle \otimes_Q B \to B\langle y_1, \dots, y_r\rangle$ sends
$a \otimes b$ to the product $a b$. -/
theorem koszulExtensionOfExteriorTensor_tmul (a : ExteriorAlgebra Q (Fin r → Q)) (b : B.carrier) :
    B.koszulExtensionOfExteriorTensor r f (a ⊗ₜ b) =
      B.koszulAlgebraHom r f a * B.koszulExtensionInclusion r f b :=
  rfl

/-- The product $b(a + a'y_{r+1})$ in coordinates. -/
theorem coefficients_koszulExtensionOfTensor (f : Fin (r + 1) → Q)
    (t : B.carrier ⊗[Q] (ExteriorAlgebra Q (Fin r → Q) × ExteriorAlgebra Q (Fin r → Q))) :
    coefficients (B.koszulExtension r (Fin.init f)).grade 1
        (B.koszulExtensionOfTensor (r + 1) f ((exteriorSnocEquiv Q r).lTensor B.carrier t)) =
      (B.koszulExtensionOfTensor r (Fin.init f)).prodMap (B.koszulExtensionOfTensor r (Fin.init f))
        (TensorProduct.prodRight Q Q B.carrier _ _ t) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    rw [map_add, map_add, map_add, map_add, ← ht, ← ht']
    exact map_add _ _ _
  | tmul b p =>
    obtain ⟨a, a'⟩ := p
    let ι := inclusion (B.koszulExtension r (Fin.init f)).grade 1
    let c := B.koszulExtensionInclusion r (Fin.init f) b
    let κ := B.koszulAlgebraHom r (Fin.init f)
    refine (congrArg (fun y ↦ coefficients (B.koszulExtension r (Fin.init f)).grade 1 (ι c * y))
      (B.koszulAlgebraHom_exteriorSnocEquiv f a a')).trans ?_
    have h : ι c * (ι (κ a) + ι (κ a') * generator _ 1) =
        ι (c * κ a) + ι (c * κ a') * generator _ 1 := by
      rw [mul_add, map_mul, map_mul, mul_assoc]
    exact (congrArg (coefficients _ 1) h).trans
      (OddVariableExtension.coefficients_inclusion_add_mul_generator _ _ _ _)

/-- The product $(a + a'y_{r+1})b$ in coordinates. -/
theorem coefficients_koszulExtensionOfExteriorTensor (f : Fin (r + 1) → Q)
    (t : (ExteriorAlgebra Q (Fin r → Q) × ExteriorAlgebra Q (Fin r → Q)) ⊗[Q] B.carrier) :
    coefficients (B.koszulExtension r (Fin.init f)).grade 1
        (B.koszulExtensionOfExteriorTensor (r + 1) f ((exteriorSnocEquiv Q r).rTensor B.carrier t))
          =
      (B.koszulExtensionOfExteriorTensor r (Fin.init f)).prodMap
        (B.koszulExtensionOfExteriorTensor r (Fin.init f) ∘ₗ (gradeSign B.grade).lTensor _)
        (TensorProduct.prodLeft Q Q _ _ B.carrier t) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    rw [map_add, map_add, map_add, map_add, ← ht, ← ht']
    exact map_add _ _ _
  | tmul p b =>
    obtain ⟨a, a'⟩ := p
    let ι := inclusion (B.koszulExtension r (Fin.init f)).grade 1
    let c := B.koszulExtensionInclusion r (Fin.init f)
    let κ := B.koszulAlgebraHom r (Fin.init f)
    have hg : generator (B.koszulExtension r (Fin.init f)).grade 1 * ι (c b) =
        ι (c (gradeSign B.grade b)) * generator _ 1 := by
      induction b using DirectSum.Decomposition.inductionOn B.grade with
      | zero => simp only [map_zero, mul_zero, zero_mul]
      | add b b' hb hb' => simp only [map_add, mul_add, add_mul, hb, hb']
      | @homogeneous i b =>
        rw [gradeSign_of_mem B.grade b.2, map_smul]
        refine (generator_mul_inclusion _ 1 i (B.koszulExtensionInclusion_mem_grade _ b.2)).trans ?_
        rw [one_mul, ← smul_mul_assoc]
        exact congrArg (· * _) (map_smul (inclusionAlgHom _ 1) _ _).symm
    refine (congrArg (fun y ↦ coefficients (B.koszulExtension r (Fin.init f)).grade 1
      (y * ι (c b))) (B.koszulAlgebraHom_exteriorSnocEquiv f a a')).trans ?_
    have h : (ι (κ a) + ι (κ a') * generator _ 1) * ι (c b) =
        ι (κ a * c b) + ι (κ a' * c (gradeSign B.grade b)) * generator _ 1 := by
      rw [add_mul, mul_assoc, hg, map_mul, map_mul, mul_assoc]
    exact (congrArg (coefficients _ 1) h).trans
      (OddVariableExtension.coefficients_inclusion_add_mul_generator _ _ _ _)

/-- The map $B \otimes_Q Q\langle y_1, \dots, y_r\rangle \to B\langle y_1, \dots, y_r\rangle$ is
bijective. -/
theorem koszulExtensionOfTensor_bijective :
    Function.Bijective (B.koszulExtensionOfTensor r f) := by
  induction r with
  | zero =>
    have h (b : B.carrier) (q : Q) :
        B.koszulExtensionOfTensor 0 f (b ⊗ₜ algebraMap Q _ q) = q • b := by
      rw [koszulExtensionOfTensor_tmul, AlgHom.commutes, ← Algebra.commutes]
      exact (Algebra.smul_def q b).symm
    refine Function.bijective_iff_has_inverse.2 ⟨fun b ↦ b ⊗ₜ 1, fun t ↦ ?_, fun b ↦ ?_⟩
    · induction t using TensorProduct.inductionOn with
      | add t t' ht ht' =>
        exact (congrArg (· ⊗ₜ[Q] _) (map_add _ t t')).trans
          ((TensorProduct.add_tmul _ _ _).trans (congrArg₂ _ ht ht'))
      | tmul b a =>
        obtain ⟨q, rfl⟩ := ExteriorAlgebra.algebraMap_surjective_of_subsingleton a
        dsimp only
        rw [h, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    · exact (congrArg (fun a ↦ B.koszulExtensionOfTensor 0 f (b ⊗ₜ a)) (map_one _).symm).trans
        ((h b 1).trans (one_smul Q (show B.carrier from b)))
  | succ r ih =>
    have h := ((ih (Fin.init f)).prodMap (ih (Fin.init f))).comp
      (TensorProduct.prodRight Q Q B.carrier _ _).bijective
    refine (Function.Bijective.of_comp_iff _
      ((exteriorSnocEquiv Q r).lTensor B.carrier).bijective).1
      ((Function.Bijective.of_comp_iff' (coefficients _ 1).bijective _).1 ?_)
    exact (congrArg Function.Bijective
      (funext fun t ↦ B.coefficients_koszulExtensionOfTensor f t)).mpr h

/-- The map $Q\langle y_1, \dots, y_r\rangle \otimes_Q B \to B\langle y_1, \dots, y_r\rangle$ is
bijective. -/
theorem koszulExtensionOfExteriorTensor_bijective :
    Function.Bijective (B.koszulExtensionOfExteriorTensor r f) := by
  induction r with
  | zero =>
    have h (b : B.carrier) (q : Q) :
        B.koszulExtensionOfExteriorTensor 0 f (algebraMap Q _ q ⊗ₜ b) = q • b := by
      rw [koszulExtensionOfExteriorTensor_tmul, AlgHom.commutes]
      exact (Algebra.smul_def q b).symm
    refine Function.bijective_iff_has_inverse.2 ⟨fun b ↦ 1 ⊗ₜ b, fun t ↦ ?_, fun b ↦ ?_⟩
    · induction t using TensorProduct.inductionOn with
      | add t t' ht ht' =>
        exact (congrArg (_ ⊗ₜ[Q] ·) (map_add _ t t')).trans
          ((TensorProduct.tmul_add _ _ _).trans (congrArg₂ _ ht ht'))
      | tmul a b =>
        obtain ⟨q, rfl⟩ := ExteriorAlgebra.algebraMap_surjective_of_subsingleton a
        dsimp only
        rw [h, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    · exact (congrArg (fun a ↦ B.koszulExtensionOfExteriorTensor 0 f (a ⊗ₜ b))
      (map_one _).symm).trans
        ((h b 1).trans (one_smul Q (show B.carrier from b)))
  | succ r ih =>
    have h := ((ih (Fin.init f)).prodMap ((ih (Fin.init f)).comp
      ((LinearEquiv.ofInvolutive _ (gradeSign_involutive B.grade)).lTensor
        (ExteriorAlgebra Q (Fin r → Q))).bijective)).comp
      (TensorProduct.prodLeft Q Q _ _ B.carrier).bijective
    refine (Function.Bijective.of_comp_iff _
      ((exteriorSnocEquiv Q r).rTensor B.carrier).bijective).1
      ((Function.Bijective.of_comp_iff' (coefficients _ 1).bijective _).1 ?_)
    exact (congrArg Function.Bijective
      (funext fun t ↦ B.coefficients_koszulExtensionOfExteriorTensor f t)).mpr h

/-- The map $B \otimes_Q Q\langle y_1, \dots, y_r\rangle \to B\langle y_1, \dots, y_r\rangle$
preserves and reflects the degrees. -/
theorem koszulExtensionOfTensor_mem_grade_iff (n : ℕ)
    (t : B.carrier ⊗[Q] ExteriorAlgebra Q (Fin r → Q)) :
    B.koszulExtensionOfTensor r f t ∈ (B.koszulExtension r f).grade n ↔
      t ∈ tensorGrade B.grade (exteriorGrade Q (Fin r → Q)) n :=
  mem_tensorGrade_iff (B.koszulExtension r f).grade
    (e := (B.koszulExtensionOfTensor r f).toAddMonoidHom) (B.koszulExtensionOfTensor_bijective f).1
    (fun _ _ hb _ _ ha ↦ SetLike.mul_mem_graded (B.koszulExtensionInclusion_mem_grade f hb)
      (B.koszulAlgebraHom_mem_grade f ha)) n t

/-- The map $Q\langle y_1, \dots, y_r\rangle \otimes_Q B \to B\langle y_1, \dots, y_r\rangle$
preserves and reflects the degrees. -/
theorem koszulExtensionOfExteriorTensor_mem_grade_iff (n : ℕ)
    (t : ExteriorAlgebra Q (Fin r → Q) ⊗[Q] B.carrier) :
    B.koszulExtensionOfExteriorTensor r f t ∈ (B.koszulExtension r f).grade n ↔
      t ∈ tensorGrade (exteriorGrade Q (Fin r → Q)) B.grade n :=
  mem_tensorGrade_iff (B.koszulExtension r f).grade
    (e := (B.koszulExtensionOfExteriorTensor r f).toAddMonoidHom)
    (B.koszulExtensionOfExteriorTensor_bijective f).1
    (fun _ _ ha _ _ hb ↦ SetLike.mul_mem_graded (B.koszulAlgebraHom_mem_grade f ha)
      (B.koszulExtensionInclusion_mem_grade f hb)) n t

/-- The map $B \otimes_Q Q\langle y_1, \dots, y_r\rangle \to B\langle y_1, \dots, y_r\rangle$
commutes with the differentials. -/
theorem koszulExtensionOfTensor_differential (t : B.carrier ⊗[Q] ExteriorAlgebra Q (Fin r → Q)) :
    B.koszulExtensionOfTensor r f (tensorDifferential B.grade B.differential
        (Koszul.contraction (Koszul.seqDual f)) t) =
      (B.koszulExtension r f).differential (B.koszulExtensionOfTensor r f t) := by
  refine tensor_induction (ℳ := B.grade) (p := fun t ↦ B.koszulExtensionOfTensor r f
    (tensorDifferential B.grade B.differential (Koszul.contraction (Koszul.seqDual f)) t) =
      (B.koszulExtension r f).differential (B.koszulExtensionOfTensor r f t))
      (fun t t' ht ht' ↦ ?_) (fun i b hb a ↦ ?_) t
  · simp only [map_add, ht, ht']
  · rw [tensorDifferential_tmul, map_add, koszulExtensionOfTensor_tmul,
      koszulExtensionOfTensor_tmul, koszulExtensionOfTensor_tmul,
      differential_mul_of_mem_grade _ (B.koszulExtensionInclusion_mem_grade f hb),
      differential_koszulExtensionInclusion, differential_koszulAlgebraHom,
      gradeSign_of_mem B.grade hb, map_smul, smul_mul_assoc]

/-- The map $Q\langle y_1, \dots, y_r\rangle \otimes_Q B \to B\langle y_1, \dots, y_r\rangle$
commutes with the differentials. -/
theorem koszulExtensionOfExteriorTensor_differential
    (t : ExteriorAlgebra Q (Fin r → Q) ⊗[Q] B.carrier) :
    B.koszulExtensionOfExteriorTensor r f (tensorDifferential (exteriorGrade Q (Fin r → Q))
        (Koszul.contraction (Koszul.seqDual f)) B.differential t) =
      (B.koszulExtension r f).differential (B.koszulExtensionOfExteriorTensor r f t) := by
  refine tensor_induction (ℳ := exteriorGrade Q (Fin r → Q))
    (p := fun t ↦ B.koszulExtensionOfExteriorTensor r f
      (tensorDifferential (exteriorGrade Q (Fin r → Q))
      (Koszul.contraction (Koszul.seqDual f)) B.differential t) =
        (B.koszulExtension r f).differential (B.koszulExtensionOfExteriorTensor r f t))
      (fun t t' ht ht' ↦ ?_) (fun i a ha b ↦ ?_) t
  · simp only [map_add, ht, ht']
  · rw [tensorDifferential_tmul, map_add, koszulExtensionOfExteriorTensor_tmul,
      koszulExtensionOfExteriorTensor_tmul, koszulExtensionOfExteriorTensor_tmul,
      differential_mul_of_mem_grade _ (B.koszulAlgebraHom_mem_grade f ha),
      differential_koszulExtensionInclusion, differential_koszulAlgebraHom,
      gradeSign_of_mem (exteriorGrade Q (Fin r → Q)) ha, map_smul, smul_mul_assoc]

end Bijective

/-! ### Homomorphisms out of the Koszul extension -/

/-- A homomorphism of graded algebras $g : B \to C$ extends to $B\langle y_1, \dots, y_r\rangle$,
with given values of degree $1$ on the variables. -/
theorem exists_ringHom_koszulExtension (B : StrictCommDGAlgebra.{u, v} Q) {R C : Type*}
    [CommRing R] [Ring C] [Algebra R C] (𝒞 : ℕ → Submodule R C) [GradedAlgebra 𝒞]
    [IsStrictlyGradedComm 𝒞] {g : B.carrier →+* C} (hg : ∀ n, ∀ b ∈ B.grade n, g b ∈ 𝒞 n) {r : ℕ}
    (f : Fin r → Q) (c : Fin r → C) (hc : ∀ j, c j ∈ 𝒞 1) :
    ∃ θ : (B.koszulExtension r f).carrier →+* C,
      (∀ n, ∀ x ∈ (B.koszulExtension r f).grade n, θ x ∈ 𝒞 n) ∧
      (∀ b, θ (B.koszulExtensionInclusion r f b) = g b) ∧
      ∀ j, θ (B.koszulExtensionGenerator r f j) = c j := by
  induction r with
  | zero => exact ⟨g, hg, fun _ ↦ rfl, fun j ↦ j.elim0⟩
  | succ r ih =>
    obtain ⟨θ, hθ, hθb, hθy⟩ := ih (Fin.init f) (Fin.init c) fun j ↦ hc j.castSucc
    let η := oddLift 𝒞 𝒞 1 odd_one (RingHom.id C) (fun _ _ h ↦ h) (c (Fin.last r)) (hc _)
    have h (x) : η (adjoinOneMap hθ (inclusion _ 1 x)) = θ x :=
      (congrArg η (adjoinOneMap_inclusion hθ x)).trans (oddLift_inclusion _ _ _ _ _ _ _ _ _)
    refine ⟨η.comp (adjoinOneMap hθ), fun n x hx ↦ ?_,
      fun b ↦ (h (B.koszulExtensionInclusion r (Fin.init f) b)).trans (hθb b),
      Fin.lastCases ?_ fun j ↦ ?_⟩
    · exact oddLift_mem_grade 𝒞 𝒞 1 odd_one (RingHom.id C) (fun _ _ h ↦ h) (c (Fin.last r)) (hc _)
        n _ (adjoinOneMap_mem_grade hθ hx)
    · refine (congrArg _ (B.koszulExtensionGenerator_last f)).trans ?_
      exact (congrArg η (adjoinOneMap_generator hθ)).trans (oddLift_generator _ _ _ _ _ _ _ _)
    · exact (congrArg _ (B.koszulExtensionGenerator_castSucc f j)).trans ((h _).trans (hθy j))

/-! ### The quasi-isomorphisms -/

section QuasiIso

/-- A quasi-isomorphism of complexes induces one of differential graded algebras isomorphic to
them. -/
theorem _root_.DifferentialGraded.IsGradeQuasiIso.isQuasiIso {R A C M N : Type*} [CommRing R]
    [Ring A] [Algebra Q A] [Ring C] [Algebra R C] [AddCommGroup M] [Module Q M] [AddCommGroup N]
    [Module Q N] {ℳ : ℕ → Submodule Q M} {dM : M →ₗ[Q] M} {𝒩 : ℕ → Submodule Q N} {dN : N →ₗ[Q] N}
    {τ : M →ₗ[Q] N} (h : IsGradeQuasiIso ℳ dM 𝒩 dN τ) {𝒜 : ℕ → Submodule Q A} {dA : A →ₗ[Q] A}
    {𝒞 : ℕ → Submodule R C} {dC : C →ₗ[R] C} {θ : A →+* C} {e : M →+ A} {e' : N →+ C}
    (he : Function.Bijective e) (he' : Function.Bijective e')
    (hℳ : ∀ n m, e m ∈ 𝒜 n ↔ m ∈ ℳ n) (h𝒩 : ∀ n m, e' m ∈ 𝒞 n ↔ m ∈ 𝒩 n)
    (hd : ∀ m, e (dM m) = dA (e m)) (hd' : ∀ m, e' (dN m) = dC (e' m))
    (hθ : ∀ m, θ (e m) = e' (τ m)) : IsQuasiIso 𝒜 dA 𝒞 dC θ where
  map_mem_grade n a ha := by
    obtain ⟨m, rfl⟩ := he.2 a
    rw [hθ, h𝒩]
    exact h.map_mem_grade n m ((hℳ n m).1 ha)
  map_differential a := by
    obtain ⟨m, rfl⟩ := he.2 a
    rw [← hd, hθ, h.map_differential, hd', hθ]
  exists_differential_eq n a ha hda c hc hdc := by
    obtain ⟨m, rfl⟩ := he.2 a
    obtain ⟨y, rfl⟩ := he'.2 c
    obtain ⟨m', hm', hdm'⟩ := h.exists_differential_eq n m ((hℳ n m).1 ha)
      (he.1 (by rw [hd, hda, map_zero])) y ((h𝒩 _ y).1 hc) (he'.1 (by rw [hd', hdc, hθ]))
    exact ⟨e m', (hℳ _ m').2 hm', by rw [← hd, hdm']⟩
  exists_map_add_differential n c hc hdc := by
    obtain ⟨y, rfl⟩ := he'.2 c
    obtain ⟨m, hm, hdm, y', hy', hdy'⟩ := h.exists_map_add_differential n y ((h𝒩 n y).1 hc)
      (he'.1 (by rw [hd', hdc, map_zero]))
    exact ⟨e m, (hℳ n m).2 hm, by rw [← hd, hdm, map_zero], e' y', (h𝒩 _ y').2 hy',
      by rw [← hd', hdy', map_sub, hθ]⟩

variable (Q) in
/-- A ring in degree $0$ is a complex with zero differential. -/
theorem isGradedComplex_degreeZeroGrade (S : Type w) [CommRing S] [Algebra Q S] :
    IsGradedComplex (degreeZeroGrade Q S) 0 :=
  ⟨fun _ _ _ ↦ zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- The grading of a `Q`-algebra `S` concentrated in degree zero has the same homogeneous elements
over `S` as over `Q`. -/
theorem mem_degreeZeroGrade_self_iff {S : Type w} [CommRing S] [Algebra Q S] {n : ℕ} {s : S} :
    s ∈ degreeZeroGrade S S n ↔ s ∈ degreeZeroGrade Q S n := by
  cases n with
  | zero => exact iff_of_true trivial trivial
  | succ n => exact Iff.rfl

/-- The sign automorphism $a \mapsto (-1)^{|a|} a$ of an algebra concentrated in degree zero is the
identity. -/
theorem gradeSign_degreeZeroGrade {S : Type w} [CommRing S] [Algebra Q S] (s : S) :
    gradeSign (degreeZeroGrade Q S) s = s := by
  rw [gradeSign_of_mem _ (mem_degreeZeroGrade_zero Q S s), pow_zero, one_smul]

/-- The elements of degree $n$ of $S \otimes_Q M$, for a ring $S$ in degree $0$. -/
theorem mem_tensorGrade_degreeZeroGrade_iff {S : Type w} [CommRing S] [Algebra Q S] {M : Type*}
    [AddCommGroup M] [Module Q M] (ℳ : ℕ → Submodule Q M) (n : ℕ) (y : S ⊗[Q] M) :
    y ∈ (ℳ n).baseChange S ↔ y ∈ tensorGrade (degreeZeroGrade Q S) ℳ n := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ tensorGrade_le (T := ((ℳ n).baseChange S).restrictScalars Q)
    (fun i j hij s hs m hm ↦ ?_) hy⟩
  · exact Submodule.baseChange_induction _ S
      (p := fun y ↦ y ∈ tensorGrade (degreeZeroGrade Q S) ℳ n) (zero_mem _)
      (fun _ _ ↦ add_mem) (fun s m hm ↦
        tmul_mem_tensorGrade (zero_add n) (mem_degreeZeroGrade_zero Q S s) hm) hy
  · cases i with
    | zero =>
      obtain rfl : j = n := (zero_add j).symm.trans hij
      exact Submodule.tmul_mem_baseChange_of_mem s hm
    | succ i =>
      obtain rfl := eq_zero_of_mem_degreeZeroGrade Q S i.succ_ne_zero hs
      rw [TensorProduct.zero_tmul]
      exact zero_mem _

/-- The differential of $S \otimes_Q M$, for a ring $S$ in degree $0$. -/
theorem tensorDifferential_degreeZeroGrade {S : Type w} [CommRing S] [Algebra Q S] {M : Type*}
    [AddCommGroup M] [Module Q M] (dM : M →ₗ[Q] M) (y : S ⊗[Q] M) :
    tensorDifferential (degreeZeroGrade Q S) 0 dM y = dM.baseChange S y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s m =>
    rw [tensorDifferential_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add,
      gradeSign_degreeZeroGrade, LinearMap.baseChange_tmul]

/-- A quasi-isomorphism to a ring in degree $0$ is a quasi-isomorphism of complexes. -/
theorem _root_.DividedPowers.TateResolution.IsQuasiIso.isGradeQuasiIso {A : Type v} {S : Type w}
    [Ring A] [Algebra Q A] [CommRing S] [Algebra Q S] {𝒜 : ℕ → Submodule Q A} {dA : A →ₗ[Q] A}
    {ε : A →ₐ[Q] S} (h : IsQuasiIso 𝒜 dA (degreeZeroGrade S S) 0 ε.toRingHom) :
    IsGradeQuasiIso 𝒜 dA (degreeZeroGrade Q S) 0 ε.toLinearMap where
  map_mem_grade n a ha := mem_degreeZeroGrade_self_iff.1 (h.map_mem_grade n a ha)
  map_differential := h.map_differential
  exists_differential_eq n a ha hda c hc :=
    h.exists_differential_eq n a ha hda c (mem_degreeZeroGrade_self_iff.2 hc)
  exists_map_add_differential n c hc hdc := by
    obtain ⟨a, ha, hda, c', hc', h'⟩ :=
      h.exists_map_add_differential n c (mem_degreeZeroGrade_self_iff.2 hc) hdc
    exact ⟨a, ha, hda, c', mem_degreeZeroGrade_self_iff.1 hc', h'⟩

variable (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ} (f : Fin r → Q)

private theorem map_koszulAlgebraHom_eq_tmul_one {R : Type w} [CommRing R] [Algebra Q R]
    {θ : (B.koszulExtension r f).carrier →+* R ⊗[Q] B.carrier}
    (hθb : ∀ b, θ (B.koszulExtensionInclusion r f b) = 1 ⊗ₜ b)
    (hθy : ∀ j, θ (B.koszulExtensionGenerator r f j) = 0) (a : ExteriorAlgebra Q (Fin r → Q)) :
    θ (B.koszulAlgebraHom r f a) = koszulAugmentation f R a ⊗ₜ 1 := by
  let g : B.carrier →ₐ[Q] R ⊗[Q] B.carrier := Algebra.TensorProduct.includeRight
  refine RingHom.congr_fun (f := θ.comp (B.koszulAlgebraHom r f).toRingHom)
    (g := (Algebra.TensorProduct.includeLeft : R →ₐ[Q] R ⊗[Q] B.carrier).toRingHom.comp
      (koszulAugmentation f R).toRingHom) (ExteriorAlgebra.ringHom_ext (fun q ↦ ?_) fun m ↦ ?_) a
  · refine (congrArg θ ((B.koszulAlgebraHom r f).commutes q)).trans ?_
    refine (congrArg θ ((B.koszulExtensionInclusion r f).commutes q).symm).trans
      ((hθb _).trans ((g.commutes q).trans ?_))
    exact ((congrArg (· ⊗ₜ[Q] (1 : B.carrier)) ((koszulAugmentation f R).commutes q)).trans
      ((Algebra.TensorProduct.includeLeft : R →ₐ[Q] R ⊗[Q] B.carrier).commutes q)).symm
  · refine (congrArg θ (B.koszulAlgebraHom_ι f m)).trans ?_
    refine Eq.trans ?_ ((congrArg (· ⊗ₜ[Q] (1 : B.carrier)) (koszulAugmentation_ι f R m)).trans
      (TensorProduct.zero_tmul _ _)).symm
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Algebra.smul_def, map_mul, hθy, mul_zero]

/-- **The quasi-isomorphism $B \otimes_Q \alpha$** ([Avr98, Theorem 6.1.8, proof]).  Let the $B_n$
be projective over $Q$, let $f_1, \dots, f_r$ be a weakly regular sequence of $Q$ with $R = Q/(f)$,
and let $\alpha$ be the resolution $Q\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle \to R$.
Then $B \otimes_Q \alpha$, which is the map $B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle
\to R \otimes_Q B$ with $b \mapsto 1 \otimes b$ and $y_j \mapsto 0$, is a quasi-isomorphism. -/
theorem exists_isQuasiIso_koszulExtension_baseChange
    (hB : ∀ n, Module.Projective Q (B.grade n))
    (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f)) {R : Type w} [CommRing R]
    [Algebra Q R] (hR : Function.Surjective (algebraMap Q R))
    (hker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f)) :
    ∃ θ : (B.koszulExtension r f).carrier →+* R ⊗[Q] B.carrier,
      IsQuasiIso (B.koszulExtension r f).grade (B.koszulExtension r f).differential
        (B.baseChange R).grade (B.baseChange R).differential θ ∧
      (∀ b, θ (B.koszulExtensionInclusion r f b) = 1 ⊗ₜ b) ∧
      ∀ j, θ (B.koszulExtensionGenerator r f j) = 0 := by
  let g : B.carrier →ₐ[Q] R ⊗[Q] B.carrier := Algebra.TensorProduct.includeRight
  obtain ⟨θ, -, hθb, hθy⟩ := B.exists_ringHom_koszulExtension (B.baseChange R).grade
    (g := g.toRingHom) (fun _ _ hb ↦ Submodule.tmul_mem_baseChange_of_mem 1 hb) f 0
    fun _ ↦ zero_mem _
  refine ⟨θ, ?_, hθb, hθy⟩
  have hreg : Koszul.IsKoszulRegular f := (Koszul.isKoszulRegularOn_self_iff f).1
    ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := Q)).1 hf)
  have hα := (isQuasiIso_koszulAugmentation f R hreg hR hker).isGradeQuasiIso
  have h := hα.rTensor (koszulAlgebra f).isGradedComplex (isGradedComplex_degreeZeroGrade Q R)
    B.isGradedComplex hB
  have hθ (t : ExteriorAlgebra Q (Fin r → Q) ⊗[Q] B.carrier) :
      θ (B.koszulExtensionOfExteriorTensor r f t) =
        (koszulAugmentation f R).toLinearMap.rTensor B.carrier t := by
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
      rw [map_add, map_add]
      exact (congrArg₂ (· + ·) ht ht').trans (map_add _ _ _).symm
    | tmul a b =>
      refine (map_mul θ _ _).trans ((congrArg₂ (fun x y : R ⊗[Q] B.carrier ↦ x * y)
        (B.map_koszulAlgebraHom_eq_tmul_one f hθb hθy a) (hθb b)).trans ?_)
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
        (congrArg₂ (· ⊗ₜ ·) (mul_one _) (one_mul _))
  exact h.isQuasiIso (e := (B.koszulExtensionOfExteriorTensor r f).toAddMonoidHom)
    (e' := AddMonoidHom.id (R ⊗[Q] B.carrier)) (B.koszulExtensionOfExteriorTensor_bijective f)
    Function.bijective_id (B.koszulExtensionOfExteriorTensor_mem_grade_iff f)
    (mem_tensorGrade_degreeZeroGrade_iff B.grade) (B.koszulExtensionOfExteriorTensor_differential f)
    (tensorDifferential_degreeZeroGrade B.differential) hθ

private theorem algebraMap_mem_exteriorGrade {S : Type w} [CommRing S] [Algebra Q S]
    {β : B.carrier →ₐ[Q] S}
    (hβ : IsQuasiIso B.grade B.differential (degreeZeroGrade S S) 0 β.toRingHom)
    (n : ℕ) (b : B.carrier) (hb : b ∈ B.grade n) :
    algebraMap S (ExteriorAlgebra S (Fin r → S)) (β b) ∈ exteriorGrade S (Fin r → S) n := by
  have h := hβ.map_mem_grade n b hb
  cases n with
  | zero => exact SetLike.algebraMap_mem_graded (exteriorGrade S (Fin r → S)) (β b)
  | succ n =>
    rw [show β b = 0 from eq_zero_of_mem_degreeZeroGrade S S n.succ_ne_zero h, map_zero]
    exact zero_mem _

private theorem map_koszulAlgebraHom_eq_koszulBaseChange {S : Type w} [CommRing S] [Algebra Q S]
    {β : B.carrier →ₐ[Q] S} {θ : (B.koszulExtension r f).carrier →+* ExteriorAlgebra S (Fin r → S)}
    (hθb : ∀ b, θ (B.koszulExtensionInclusion r f b) = algebraMap S _ (β b))
    (hθy : ∀ j, θ (B.koszulExtensionGenerator r f j) = ExteriorAlgebra.ι S (Pi.single j 1))
    (a : ExteriorAlgebra Q (Fin r → Q)) :
    θ (B.koszulAlgebraHom r f a) = koszulBaseChange Q r S (1 ⊗ₜ a) := by
  have hθq (q : Q) : θ (algebraMap Q _ q) = algebraMap S _ (algebraMap Q S q) :=
    (congrArg θ ((B.koszulExtensionInclusion r f).commutes q).symm).trans
      ((hθb _).trans (congrArg (algebraMap S (ExteriorAlgebra S (Fin r → S))) (β.commutes q)))
  refine (RingHom.congr_fun (f := θ.comp (B.koszulAlgebraHom r f).toRingHom)
    (g := ExteriorAlgebra.mapₛₗ (algebraMap Q S) ((algebraMap Q S).compLeftₛₗ (Fin r)))
    (ExteriorAlgebra.ringHom_ext (fun q ↦ ?_) fun m ↦ ?_) a).trans
    (koszulBaseChange_one_tmul S a).symm
  · rw [ExteriorAlgebra.mapₛₗ_algebraMap]
    exact (congrArg θ ((B.koszulAlgebraHom r f).commutes q)).trans (hθq q)
  · rw [ExteriorAlgebra.mapₛₗ_ι]
    refine (congrArg θ (B.koszulAlgebraHom_ι f m)).trans ?_
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (map_sum (ExteriorAlgebra.ι S)
      (fun i ↦ algebraMap Q S (m i) • Pi.single i (1 : S)) Finset.univ).symm |>.trans
      (congrArg _ ?_)
    · rw [Algebra.smul_def, map_mul, hθq, hθy, map_smul, Algebra.smul_def]
    · exact (pi_eq_sum_univ' _).symm

/-- If the $f_j$ have the image $0$ in `S`, then the differential of $S\otimes_QA$ is zero. -/
private theorem koszulBaseChange_tensorDifferential_eq_zero {S : Type w} [CommRing S] [Algebra Q S]
    (hf : ∀ j, algebraMap Q S (f j) = 0) (t : S ⊗[Q] ExteriorAlgebra Q (Fin r → Q)) :
    koszulBaseChange Q r S (tensorDifferential (degreeZeroGrade Q S) 0
      (Koszul.contraction (Koszul.seqDual f)) t) = 0 := by
  rw [tensorDifferential_degreeZeroGrade, koszulBaseChange_contraction,
    show (fun i ↦ algebraMap Q S (f i)) = 0 from funext hf]
  have : Koszul.seqDual (0 : Fin r → S) = 0 := LinearMap.ext fun m ↦ by
    simp [Koszul.seqDual_apply]
  rw [this, Koszul.contraction_zero, LinearMap.zero_apply]

/-- **The quasi-isomorphism $\beta \otimes_Q A$** ([Avr98, Theorem 6.1.8, proof]).  Let
$\beta : B \to S$ be a quasi-isomorphism, for a $Q$-algebra $S$ in degree $0$, and let
$A = Q\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$ for elements $f_j$ of $Q$ with image
$0$ in $S$.  Then $\beta \otimes_Q A$, which is the map
$B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle \to \bigwedge S^r$ to the exterior
algebra with zero differential that extends $\beta$ and sends $y_j$ to the $j$-th basis vector, is a
quasi-isomorphism. -/
theorem exists_isQuasiIso_koszulExtension_exteriorAlgebra {S : Type w} [CommRing S] [Algebra Q S]
    {β : B.carrier →ₐ[Q] S}
    (hβ : IsQuasiIso B.grade B.differential (degreeZeroGrade S S) 0 β.toRingHom)
    (hf : ∀ j, algebraMap Q S (f j) = 0) :
    ∃ θ : (B.koszulExtension r f).carrier →+* ExteriorAlgebra S (Fin r → S),
      IsQuasiIso (B.koszulExtension r f).grade (B.koszulExtension r f).differential
        (exteriorGrade S (Fin r → S)) 0 θ ∧
      (∀ b, θ (B.koszulExtensionInclusion r f b) = algebraMap S _ (β b)) ∧
      ∀ j, θ (B.koszulExtensionGenerator r f j) = ExteriorAlgebra.ι S (Pi.single j 1) := by
  let ω := koszulBaseChange Q r S
  let _ : IsStrictlyGradedComm (exteriorGrade S (Fin r → S)) :=
    (koszulAlgebra (0 : Fin r → S)).strict
  obtain ⟨θ, -, hθb, hθy⟩ := B.exists_ringHom_koszulExtension (exteriorGrade S (Fin r → S))
    (g := (algebraMap S _).comp β.toRingHom) (algebraMap_mem_exteriorGrade B hβ) f
    (fun j ↦ ExteriorAlgebra.ι S (Pi.single j 1)) fun _ ↦ ExteriorAlgebra.ι_mem_exteriorPower_one _
  refine ⟨θ, ?_, hθb, hθy⟩
  have h := hβ.isGradeQuasiIso.rTensor B.isGradedComplex (isGradedComplex_degreeZeroGrade Q S)
    (koszulAlgebra f).isGradedComplex fun n ↦
      inferInstanceAs (Module.Projective Q (⋀[Q]^n (Fin r → Q)))
  have hθ (t : B.carrier ⊗[Q] ExteriorAlgebra Q (Fin r → Q)) :
      θ (B.koszulExtensionOfTensor r f t) = ω (β.toLinearMap.rTensor _ t) := by
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']
    | tmul b a =>
      refine (map_mul θ _ _).trans ((congrArg₂ (· * ·) (hθb b)
        (B.map_koszulAlgebraHom_eq_koszulBaseChange f hθb hθy a)).trans ?_)
      refine (Algebra.smul_def _ _).symm.trans ((map_smul ω (β b) _).symm.trans (congrArg ω ?_))
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      exact congrArg (· ⊗ₜ[Q] a) (mul_one _)
  exact h.isQuasiIso (e := (B.koszulExtensionOfTensor r f).toAddMonoidHom)
    (e' := ω.toRingHom.toAddMonoidHom) (B.koszulExtensionOfTensor_bijective f)
    (koszulBaseChange_bijective S) (B.koszulExtensionOfTensor_mem_grade_iff f)
    (fun n y ↦ (koszulBaseChange_mem_grade_iff f S n y).trans
      (mem_tensorGrade_degreeZeroGrade_iff _ n y))
    (B.koszulExtensionOfTensor_differential f)
    (koszulBaseChange_tensorDifferential_eq_zero f hf) hθ

end QuasiIso

end StrictCommDGAlgebra

end DividedPowers.TateResolution
