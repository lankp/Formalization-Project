/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/ExteriorDividedPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; new proofs.
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorAlgebraGrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.TransportDividedPowers
public import Preliminaries.DividedPowerAlgebra.TateResolution.UniversalProperty

/-!
# Divided powers on the exterior algebra of a finite free module

The exterior algebra of $M \oplus R$ is the extension of the exterior algebra of $M$ by one odd
variable of degree $1$. By induction the exterior algebra of $R^r$ has divided powers.

## Main definitions

* `DividedPowers.TateResolution.ExteriorOddVariable.equiv`: the isomorphism of the extension with
  the exterior algebra of $M \oplus R$.
* `DividedPowers.TateResolution.exteriorDividedPowerStructure`: the divided powers on the exterior
  algebra of $R^r$.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
-/

@[expose] public section

namespace DividedPowers.TateResolution

open scoped ExteriorAlgebra

universe u v

/-- The grading of the exterior algebra by the exterior powers, an abbreviation so that the
instances for the exterior powers are found. -/
abbrev exteriorGrade (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (m : ℕ) : Submodule R (ExteriorAlgebra R M) := ⋀[R]^m M

namespace ExteriorOddVariable

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The homomorphism $\bigwedge M \to \bigwedge (M \oplus R)$ of the inclusion. -/
noncomputable def incl :
    ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R (M × R) :=
  ExteriorAlgebra.map (LinearMap.inl R M R)

/-- The element $(0, 1)$ of degree $1$. -/
noncomputable def gen : ExteriorAlgebra R (M × R) :=
  ExteriorAlgebra.ι R ((0, 1) : M × R)

/-- The inclusion maps $x \in M$ to $(x, 0)$. -/
@[simp]
theorem incl_apply_ι (x : M) :
    incl (ExteriorAlgebra.ι R x) = ExteriorAlgebra.ι R ((x, 0) : M × R) :=
  ExteriorAlgebra.map_apply_ι _ x

private theorem incl_injective : Function.Injective (incl (R := R) (M := M)) := by
  refine Function.LeftInverse.injective (g := ExteriorAlgebra.map (LinearMap.fst R M R)) fun a ↦ ?_
  have h : (ExteriorAlgebra.map (LinearMap.fst R M R)).comp incl = AlgHom.id R _ := by
    rw [incl, ExteriorAlgebra.map_comp_map, LinearMap.fst_comp_inl, ExteriorAlgebra.map_id]
  exact AlgHom.congr_fun h a

/-- The element $(0, 1)$ has degree $1$. -/
theorem gen_mem : gen (R := R) (M := M) ∈ ⋀[R]^1 (M × R) :=
  ExteriorAlgebra.ι_mem_exteriorPower_one _

/-- The inclusion preserves degrees. -/
theorem incl_mem {m : ℕ} {a : ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^m M) :
    incl a ∈ ⋀[R]^m (M × R) :=
  ExteriorAlgebra.map_mem_exteriorPower _ ha

/-- The homomorphism $\bigwedge (M \oplus R) \to \bigwedge M$ of the projection. -/
noncomputable def proj :
    ExteriorAlgebra R (M × R) →ₐ[R] ExteriorAlgebra R M :=
  ExteriorAlgebra.map (LinearMap.fst R M R)

/-- The contraction by the projection to $R$. -/
noncomputable def contr :
    ExteriorAlgebra R (M × R) →ₗ[R] ExteriorAlgebra R (M × R) :=
  CliffordAlgebra.contractLeft (LinearMap.snd R M R)

/-- The projection is a left inverse of the inclusion. -/
@[simp]
theorem proj_incl (a : ExteriorAlgebra R M) : proj (incl a) = a := by
  have h : (proj (R := R) (M := M)).comp incl = AlgHom.id R _ := by
    rw [proj, incl, ExteriorAlgebra.map_comp_map, LinearMap.fst_comp_inl, ExteriorAlgebra.map_id]
  exact AlgHom.congr_fun h a

/-- The projection maps $(0, 1)$ to $0$. -/
@[simp]
theorem proj_gen : proj (gen (R := R) (M := M)) = 0 := by
  rw [gen, proj, ExteriorAlgebra.map_apply_ι, LinearMap.fst_apply, _root_.map_zero]

/-- The square of $(0, 1)$ is $0$. -/
@[simp]
theorem gen_mul_gen : gen (R := R) (M := M) * gen = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- The contraction is $0$ on the image of the inclusion. -/
@[simp]
theorem contr_incl (a : ExteriorAlgebra R M) : contr (incl a) = 0 := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact CliffordAlgebra.contractLeft_algebraMap _ _ _
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy, add_zero]
  | ι_mul x m hx =>
    rw [contr] at hx ⊢
    rw [_root_.map_mul, incl_apply_ι, CliffordAlgebra.contractLeft_ι_mul, hx, mul_zero, sub_zero]
    exact zero_smul R _

/-- The homomorphism $a + bT \mapsto a + b \wedge (0, 1)$ from the extension by an odd variable to
$\bigwedge (M \oplus R)$. -/
noncomputable def hom :
    OddVariableExtension (exteriorGrade R M) 1 →ₐ[R] ExteriorAlgebra R (M × R) :=
  { oddLift (exteriorGrade R M) (exteriorGrade R (M × R)) 1 odd_one incl.toRingHom
      (fun _ _ ↦ incl_mem) gen gen_mem with
    commutes' r := (oddLift_inclusion (exteriorGrade R M) (exteriorGrade R (M × R)) 1 odd_one
      incl.toRingHom (fun _ _ ↦ incl_mem) gen gen_mem _).trans (incl.commutes r) }

/-- The value at $a + bT$. -/
theorem hom_apply (x : OddVariableExtension (exteriorGrade R M) 1) :
    hom x = incl x.fst + incl (show ExteriorAlgebra R M from x.snd) * gen := rfl

/-- The homomorphism is the inclusion on $\bigwedge M$. -/
@[simp]
theorem hom_inclusion (a : ExteriorAlgebra R M) :
    hom (OddVariableExtension.inclusion (exteriorGrade R M) 1 a) = incl a :=
  oddLift_inclusion (exteriorGrade R M) (exteriorGrade R (M × R)) 1 odd_one incl.toRingHom
    (fun _ _ ↦ incl_mem) gen gen_mem a

/-- The homomorphism maps the variable to $(0, 1)$. -/
@[simp]
theorem hom_generator :
    hom (OddVariableExtension.generator (exteriorGrade R M) 1) = gen :=
  oddLift_generator (exteriorGrade R M) (exteriorGrade R (M × R)) 1 odd_one incl.toRingHom
    (fun _ _ ↦ incl_mem) gen gen_mem

/-- The homomorphism preserves degrees. -/
theorem hom_mem_exteriorPower (m : ℕ) (x : OddVariableExtension (exteriorGrade R M) 1)
    (hx : x ∈ OddVariableExtension.grade (exteriorGrade R M) 1 m) :
    hom x ∈ ⋀[R]^m (M × R) :=
  oddLift_mem_grade (exteriorGrade R M) (exteriorGrade R (M × R)) 1 odd_one incl.toRingHom
    (fun _ _ ↦ incl_mem) gen gen_mem m x hx

/-- The homomorphism is surjective. -/
theorem hom_surjective : Function.Surjective (hom (R := R) (M := M)) := by
  intro y
  change y ∈ (hom (R := R) (M := M)).range
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | ι_mul x p hx =>
    refine Subalgebra.mul_mem _ ⟨OddVariableExtension.inclusion (exteriorGrade R M) 1
      (ExteriorAlgebra.ι R p.1) + p.2 • OddVariableExtension.generator (exteriorGrade R M) 1, ?_⟩ hx
    change hom _ = ExteriorAlgebra.ι R p
    rw [_root_.map_add, _root_.map_smul, hom_inclusion, hom_generator, incl_apply_ι, gen,
      ← _root_.map_smul, ← _root_.map_add]
    simp

private theorem contractRight_incl (a : ExteriorAlgebra R M) :
    CliffordAlgebra.contractRight (incl a) (LinearMap.snd R M R) = 0 := by
  induction a using CliffordAlgebra.right_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact CliffordAlgebra.contractRight_algebraMap _ _ _
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, hx, hy, add_zero]
  | mul_ι m x hx =>
    rw [_root_.map_mul, incl_apply_ι, CliffordAlgebra.contractRight_mul_ι, hx, zero_mul, sub_zero]
    exact zero_smul R _

private theorem eq_zero_of_incl_add_incl_mul_gen_eq_zero {a b : ExteriorAlgebra R M}
    (h : incl a + incl b * gen = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    have h' := congrArg (CliffordAlgebra.contractRight · (LinearMap.snd R M R)) h
    simp only [_root_.map_add, LinearMap.add_apply, contractRight_incl, gen,
      CliffordAlgebra.contractRight_mul_ι, zero_mul, zero_add, sub_zero, _root_.map_zero,
      LinearMap.zero_apply] at h'
    exact incl_injective ((one_smul R (incl b)).symm.trans (h'.trans (_root_.map_zero _).symm))
  subst hb
  rw [_root_.map_zero, zero_mul, add_zero] at h
  exact ⟨incl_injective (h.trans (_root_.map_zero _).symm), rfl⟩

/-- The homomorphism is injective. -/
theorem hom_injective : Function.Injective (hom (R := R) (M := M)) :=
  (injective_iff_map_eq_zero _).2 fun _ hx ↦
    have h := eq_zero_of_incl_add_incl_mul_gen_eq_zero hx
    TrivSqZeroExt.ext h.1 h.2

/-- The extension of $\bigwedge M$ by one odd variable of degree $1$ is $\bigwedge (M \oplus R)$. -/
@[stacks 09PH "exterior algebra as an iterated odd variable extension"]
noncomputable def equiv :
    OddVariableExtension (exteriorGrade R M) 1 ≃ₐ[R] ExteriorAlgebra R (M × R) :=
  AlgEquiv.ofBijective hom ⟨hom_injective, hom_surjective⟩

/-- The isomorphism is the homomorphism `hom`. -/
@[simp]
theorem equiv_apply (x : OddVariableExtension (exteriorGrade R M) 1) :
    equiv x = hom x := rfl

/-- The isomorphism preserves the gradings. -/
theorem mem_grade_iff (m : ℕ) (x : OddVariableExtension (exteriorGrade R M) 1) :
    x ∈ OddVariableExtension.grade (exteriorGrade R M) 1 m ↔ equiv x ∈ ⋀[R]^m (M × R) :=
  mem_grade_iff_of_mapsTo (OddVariableExtension.grade (exteriorGrade R M) 1)
    (exteriorGrade R (M × R)) equiv hom_mem_exteriorPower m x

end ExteriorOddVariable

/-- The divided powers of $\bigwedge (M \oplus R)$ given by those of $\bigwedge M$. -/
noncomputable def exteriorProdDividedPowerStructure {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (γ : DividedPowerStructure (exteriorGrade R M)) :
    DividedPowerStructure (exteriorGrade R (M × R)) :=
  (oddVariableDividedPowerStructure (exteriorGrade R M) γ 1 Nat.one_pos odd_one).transport
    ExteriorOddVariable.equiv ExteriorOddVariable.mem_grade_iff

variable (R : Type u) [CommRing R]

/-- The isomorphism $R^r \oplus R \to R^{r + 1}$ whose first coordinate is the second summand. -/
def finSuccLinearEquiv (r : ℕ) :
    ((Fin r → R) × R) ≃ₗ[R] (Fin (r + 1) → R) :=
  (LinearEquiv.prodComm R (Fin r → R) R).trans
    (Fin.consLinearEquiv R (fun _ : Fin (r + 1) ↦ R))

/-- The positive even part of the exterior algebra of the zero module is zero. -/
theorem positiveEvenPart_exteriorGrade_eq_bot
    (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] :
    positiveEvenPart (exteriorGrade R M) = ⊥ :=
  le_bot_iff.1 (iSup_le fun d ↦ (ExteriorAlgebra.exteriorPower_eq_bot (2 * d + 1)).le)

/-- The divided powers of the exterior algebra of $R^r$, by induction on $r$. -/
noncomputable def exteriorDividedPowerStructure :
    ∀ r : ℕ, DividedPowerStructure (exteriorGrade R (Fin r → R))
  | 0 =>
    dividedPowerStructureOfPositiveEvenPartEqBot (exteriorGrade R (Fin 0 → R))
      (positiveEvenPart_exteriorGrade_eq_bot R (Fin 0 → R))
  | (r + 1) =>
    (exteriorProdDividedPowerStructure (exteriorDividedPowerStructure r)).transport
      (ExteriorAlgebra.mapAlgEquiv (finSuccLinearEquiv R r))
      (fun m x ↦ mem_grade_iff_of_mapsTo (exteriorGrade R ((Fin r → R) × R))
        (exteriorGrade R (Fin (r + 1) → R))
        (ExteriorAlgebra.mapAlgEquiv (finSuccLinearEquiv R r))
        (fun _ _ h ↦ ExteriorAlgebra.map_mem_exteriorPower _ h) m x)

end DividedPowers.TateResolution
