/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyIResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DualCover
public import Preliminaries.DifferentialGradedAlgebra.Module.Product
public import Preliminaries.DifferentialGradedAlgebra.Module.Shift
public import Preliminaries.DifferentialGradedAlgebra.Module.Subquotient

/-!
# The totalization of a tower of differential graded modules

Let `(A, d)` be a differential graded algebra, let `J₀ → J₁ → J₂ → ⋯` be a tower of right
differential graded `A`-modules with maps `gᵢ` such that `g_{i+1} ∘ gᵢ = 0`, and let `o` be an
integer. The totalization of `J` at offset `o` is the differential graded module with
`Iⁿ = ∏_{i ≥ 0} Jᵢ^{n - o - i}` and `d(x) = gᵢ(x) + (-1)^{o + i} d_{Jᵢ}(x)` for
`x ∈ Jᵢ^{n - o - i}`.

A differential graded module `M` has an injection into a module `I₀` that is an admissible extension
of products of shifts of the dual `A^∨` (`DifferentialGradedModule.exists_dual_injection`). The same
for the cokernel and so on gives a tower `I₀ → I₁ → ⋯` with a map `M → I₀`. Its totalization at
offset `0`, with the homomorphism from `M`, is a resolution of `M` by a module with property (I),
one with a filtration whose graded pieces are products of shifts of `A^∨`
(`DifferentialGradedModule.exists_propertyI_resolution`).

## Main definitions

* `DifferentialGradedModule.twist`: a differential graded module with a changed differential
* `DifferentialGradedModule.towerTotal`: the totalization of a tower
* `DifferentialGradedModule.towerTotal.lift`: a homomorphism into the totalization from its
  components
* `DifferentialGradedModule.DualResolutionStep`: such an injection for a module
* `DifferentialGradedModule.resolutionTotal`: the totalization `I` of the tower attached to `M`
* `DifferentialGradedModule.resolutionAug`: the homomorphism `M ⟶ I`

## Implementation notes

The `i`-th factor is the shift `Jᵢ[-o-i]`, whose differential has the sign `(-1)^{o+i}`. So the
totalization is the product `∏ᵢ Jᵢ[-o-i]` with the operator `x ↦ gᵢ(x)` added to the differential.
The offset is there for the filtration of `I`: its stages are the totalizations of the towers
`Jᵢ → J_{i+1} → ⋯` at offset `i`, which are not shifts of totalizations at offset `0`.

## References

* [Stacks Project, Tag 09KT](https://stacks.math.columbia.edu/tag/09KT)
* [Stacks Project, Tag 09KU](https://stacks.math.columbia.edu/tag/09KU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

section Twist

variable (P : DifferentialGradedModule A) (T : P.M →ₗ[R] P.M)

/-- Let `T` be an `R`-linear operator of degree one on `P` that commutes with the action of `A`, has
square zero and anticommutes with `d_P`. This is the graded module `P` with the differential
`d_P + T`. -/
@[implicit_reducible]
def twist
    (hsmul : ∀ (x : P.M) (a : A.A), T (MulOpposite.op a • x) = MulOpposite.op a • T x)
    (hgrading : ∀ (n : ℤ) (x : P.M), x ∈ P.grading n → T x ∈ P.grading (n + 1))
    (hTT : ∀ x : P.M, T (T x) = 0)
    (hanti : ∀ x : P.M, T (P.d x) + P.d (T x) = 0) : DifferentialGradedModule A where
  M := P.M
  grading := P.grading
  smul_mem := P.smul_mem
  d := P.d + T
  d_comp_d := by
    refine LinearMap.ext fun x ↦ ?_
    have hdd := LinearMap.congr_fun P.d_comp_d x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hdd, hTT, zero_add, add_zero,
      LinearMap.zero_apply]
    exact hanti x
  d_mem := fun n x hx ↦ Submodule.add_mem _ (P.d_mem n x hx) (hgrading n x hx)
  leibniz := by
    intro n m x a hx ha
    simp only [LinearMap.add_apply]
    rw [P.leibniz n m x a hx ha, hsmul x a, smul_add]
    abel

/-- A twist has the same grading as the module it twists. -/
@[simp] theorem twist_grading (hsmul hgrading hTT hanti) :
    (twist P T hsmul hgrading hTT hanti).grading = P.grading := rfl

end Twist

variable (J : ℕ → DifferentialGradedModule A) (o : ℤ)

/-- The `i`-th factor `Jᵢ[-o-i]` of the totalization of a tower `J` at offset `o`: the shift of
`Jᵢ` whose degree-`n` part is `Jᵢ^{n - o - i}` and whose differential is
`(-1)^{o + i} d_{Jᵢ}`. -/
@[implicit_reducible]
def towerFactor (i : ℕ) : DifferentialGradedModule A := shift (J i) (-(o + i))

/-- The degree-`n` part of the `i`-th factor of the totalization is `Jᵢ^{n - o - i}`. -/
theorem towerFactor_grading (i : ℕ) (n : ℤ) :
    (towerFactor J o i).grading n = (J i).grading (n - (o + i)) := by
  change (J i).grading (n + -(o + i)) = (J i).grading (n - (o + i))
  rw [sub_eq_add_neg]

/-- The differential of the `i`-th factor of the totalization is `(-1)^{o + i} d_{Jᵢ}`. -/
theorem towerFactor_d (i : ℕ) : (towerFactor J o i).d = (o + i).negOnePow • (J i).d := by
  change (-(o + i)).negOnePow • (J i).d = (o + i).negOnePow • (J i).d
  rw [Int.negOnePow_neg]

/-- The underlying graded module `∏ᵢ Jᵢ[-o-i]` of the totalization, carrying the *componentwise*
differential. The totalization itself is the twist of this by `towerTwist`. -/
@[implicit_reducible]
def towerProduct : DifferentialGradedModule A := product (towerFactor J o)

/-- The `i`-th projection of `∏ᵢ Jᵢ[-o-i]`, as a homomorphism of differential graded modules for
the componentwise differential. -/
def towerProduct.π (i : ℕ) : towerProduct J o ⟶ towerFactor J o i :=
  product.π (towerFactor J o) i

/-- An element of `∏ᵢ Jᵢ[-o-i]` has degree `n` if and only if its `i`-th component lies in
`Jᵢ^{n - o - i}` for all `i`. -/
theorem towerProduct.mem_grading_iff {n : ℤ} (x : (towerProduct J o).M) :
    x ∈ (towerProduct J o).grading n ↔
      ∀ i, (towerProduct.π J o i).toFun x ∈ (J i).grading (n - (o + i)) := by
  rw [show (towerProduct J o).grading n = (product (towerFactor J o)).grading n from rfl,
    product.mem_grading_iff]
  refine forall_congr' fun i ↦ ?_
  rw [towerFactor_grading]
  exact Iff.rfl

/-- The `i`-th projection of `∏ᵢ Jᵢ[-o-i]` turns the componentwise differential into
`(-1)^{o + i} d_{Jᵢ}`. -/
theorem towerProduct.π_d (i : ℕ) (y : (towerProduct J o).M) :
    (towerProduct.π J o i).toFun ((towerProduct J o).d y)
      = (((o + i).negOnePow : ℤ)) • (J i).d ((towerProduct.π J o i).toFun y) := by
  have h := LinearMap.congr_fun (towerProduct.π J o i).map_d y
  simp only [LinearMap.comp_apply] at h
  rw [h, towerFactor_d, LinearMap.smul_apply, Units.smul_def]

/-- The map into `∏ᵢ Jᵢ[-o-i]` with given `R`-linear components `T → Jᵢ` that send `Tⁿ` to
`Jᵢ^{n - o - i}`. -/
def towerProduct.liftGraded {T : DifferentialGradedModule A} (c : ∀ i, T.M →ₗ[R] (J i).M)
    (hgrading : ∀ (i : ℕ) (n : ℤ) (x : T.M), x ∈ T.grading n →
      c i x ∈ (J i).grading (n - (o + i))) :
    T.M →ₗ[R] (towerProduct J o).M :=
  LinearMap.codRestrict
    ((productSubmodule (towerFactor J o)).restrictScalars R)
    (LinearMap.pi c)
    fun x ↦ pi_mem_productSubmodule (towerFactor J o)
      (fun j ↦ (c j).toAddMonoidHom) id
      (fun j n y hy ↦ by rw [towerFactor_grading]; exact hgrading j n y hy) x

/-- The `i`-th component of a lift is the `i`-th given component map. -/
@[simp] theorem towerProduct.π_liftGraded {T : DifferentialGradedModule A}
    (c : ∀ i, T.M →ₗ[R] (J i).M)
    (hgrading : ∀ (i : ℕ) (n : ℤ) (x : T.M), x ∈ T.grading n →
      c i x ∈ (J i).grading (n - (o + i)))
    (i : ℕ) (x : T.M) :
    (towerProduct.π J o i).toFun (towerProduct.liftGraded J o c hgrading x) = c i x := rfl

/-- An element of `∏ᵢ Jᵢ[-o-i]` is determined by its components. -/
theorem towerProduct.eq_of_π_eq {x y : (towerProduct J o).M}
    (h : ∀ i, (towerProduct.π J o i).toFun x = (towerProduct.π J o i).toFun y) : x = y :=
  product.eq_of_π_eq (towerFactor J o) h

/-- Every family of components of matching degrees is the family of components of a point of
`∏ᵢ Jᵢ[-o-i]` of degree `n`. -/
theorem towerProduct.exists_mem_grading (n : ℤ) (q : ∀ i, (J i).M)
    (hq : ∀ i, q i ∈ (J i).grading (n - (o + i))) :
    ∃ y ∈ (towerProduct J o).grading n, ∀ i, (towerProduct.π J o i).toFun y = q i :=
  product.exists_mem_grading (towerFactor J o) n q fun i ↦ by
    rw [towerFactor_grading]; exact hq i

variable (g : ∀ i, J i ⟶ J (i + 1))

/-- The `i`-th component of the twisting operator: zero for `i = 0`, and `gᵢ` applied to the
`i`-th component for `i + 1`. -/
def towerTwistComp : ∀ i : ℕ, (towerProduct J o).M →ₗ[R] (J i).M
  | 0 => 0
  | (i + 1) => (g i).toFun ∘ₗ (towerProduct.π J o i).toFun

/-- The zeroth component of the twisting operator vanishes. -/
@[simp] theorem towerTwistComp_zero : towerTwistComp J o g 0 = 0 := rfl

/-- The `(i + 1)`-st component of the twisting operator is `gᵢ` on the `i`-th component. -/
@[simp] theorem towerTwistComp_succ (i : ℕ) (x : (towerProduct J o).M) :
    towerTwistComp J o g (i + 1) x = (g i).toFun ((towerProduct.π J o i).toFun x) := rfl

/-- The components of the twisting operator raise degrees by one. -/
theorem towerTwistComp_mem (i : ℕ) (n : ℤ) (x : (towerProduct J o).M)
    (hx : x ∈ (towerProduct J o).grading n) :
    towerTwistComp J o g i x ∈ (towerFactor J o i).grading (n + 1) := by
  rw [towerFactor_grading]
  cases i with
  | zero => simpa only [towerTwistComp_zero, LinearMap.zero_apply] using Submodule.zero_mem _
  | succ i =>
      rw [towerTwistComp_succ,
        show n + 1 - (o + ((i + 1 : ℕ) : ℤ)) = n - (o + (i : ℤ)) from by push_cast; ring]
      exact (g i).map_grading _ _ ((towerProduct.mem_grading_iff J o x).1 hx i)

/-- The operator `x ↦ gᵢ(x)` on `∏ᵢ Jᵢ[-o-i]`, which sends the `i`-th factor to the `(i + 1)`-st. -/
def towerTwist : (towerProduct J o).M →ₗ[R] (towerProduct J o).M :=
  LinearMap.codRestrict
    ((productSubmodule (towerFactor J o)).restrictScalars R)
    (LinearMap.pi (towerTwistComp J o g))
    fun x ↦ pi_mem_productSubmodule (towerFactor J o)
      (fun j ↦ (towerTwistComp J o g j).toAddMonoidHom) (fun n ↦ n + 1)
      (fun j n y hy ↦ towerTwistComp_mem J o g j n y hy) x

/-- The `i`-th projection reads the `i`-th component of the twisting operator. -/
@[simp] theorem towerProduct.π_towerTwist (i : ℕ) (x : (towerProduct J o).M) :
    (towerProduct.π J o i).toFun (towerTwist J o g x) = towerTwistComp J o g i x := rfl

/-- The twisting operator commutes with the right `A`-action. -/
theorem towerTwist_smul (x : (towerProduct J o).M) (a : A.A) :
    towerTwist J o g (MulOpposite.op a • x) = MulOpposite.op a • towerTwist J o g x := by
  refine towerProduct.eq_of_π_eq J o fun i ↦ ?_
  rw [towerProduct.π_towerTwist, (towerProduct.π J o i).map_smul, towerProduct.π_towerTwist]
  cases i with
  | zero => simp only [towerTwistComp_zero, LinearMap.zero_apply, smul_zero]
  | succ i =>
      rw [towerTwistComp_succ, towerTwistComp_succ, (towerProduct.π J o i).map_smul,
        (g i).map_smul]

/-- The twisting operator raises degrees by one. -/
theorem towerTwist_grading (n : ℤ) (x : (towerProduct J o).M)
    (hx : x ∈ (towerProduct J o).grading n) :
    towerTwist J o g x ∈ (towerProduct J o).grading (n + 1) :=
  (towerProduct.mem_grading_iff J o _).2 fun i ↦ by
    rw [towerProduct.π_towerTwist]
    have h := towerTwistComp_mem J o g i n x hx
    rwa [towerFactor_grading] at h

/-- The operator `x ↦ gᵢ(x)` has square zero. -/
theorem towerTwist_towerTwist
    (hg : ∀ (i : ℕ) (x : (J i).M), (g (i + 1)).toFun ((g i).toFun x) = 0)
    (x : (towerProduct J o).M) : towerTwist J o g (towerTwist J o g x) = 0 := by
  refine towerProduct.eq_of_π_eq J o fun i ↦ ?_
  rw [towerProduct.π_towerTwist, map_zero]
  cases i with
  | zero => simp only [towerTwistComp_zero, LinearMap.zero_apply]
  | succ i =>
      rw [towerTwistComp_succ, towerProduct.π_towerTwist]
      cases i with
      | zero => simp only [towerTwistComp_zero, LinearMap.zero_apply, map_zero]
      | succ i => rw [towerTwistComp_succ, hg i]

/-- The twisting operator anticommutes with the componentwise differential: the signs
`(-1)^{o + i}` and `(-1)^{o + i + 1}` of the two factors involved cancel. -/
theorem towerTwist_anticomm (x : (towerProduct J o).M) :
    towerTwist J o g ((towerProduct J o).d x) + (towerProduct J o).d (towerTwist J o g x) = 0 := by
  refine towerProduct.eq_of_π_eq J o fun i ↦ ?_
  rw [map_add, map_zero, towerProduct.π_towerTwist, towerProduct.π_d]
  cases i with
  | zero =>
      simp only [towerTwistComp_zero, LinearMap.zero_apply, towerProduct.π_towerTwist, map_zero,
        smul_zero, add_zero]
  | succ i =>
      rw [towerTwistComp_succ, towerProduct.π_towerTwist, towerTwistComp_succ,
        towerProduct.π_d]
      have hgd : (g i).toFun ((J i).d ((towerProduct.π J o i).toFun x))
          = (J (i + 1)).d ((g i).toFun ((towerProduct.π J o i).toFun x)) :=
        LinearMap.congr_fun (g i).map_d _
      rw [map_zsmul, hgd,
        show (o + ((i + 1 : ℕ) : ℤ)).negOnePow = -(o + (i : ℤ)).negOnePow from by
          rw [show o + ((i + 1 : ℕ) : ℤ) = (o + (i : ℤ)) + 1 from by push_cast; ring,
            Int.negOnePow_succ]]
      simp only [Units.val_neg, neg_smul, add_neg_cancel]

variable (hg : ∀ (i : ℕ) (x : (J i).M), (g (i + 1)).toFun ((g i).toFun x) = 0)

/-- The totalization at offset `o` of a tower `J₀ → J₁ → ⋯` with `g_{i+1} ∘ gᵢ = 0`: the
differential graded module with `Iⁿ = ∏_{i ≥ 0} Jᵢ^{n - o - i}` and
`d(x) = gᵢ(x) + (-1)^{o + i} d_{Jᵢ}(x)` for `x ∈ Jᵢ^{n - o - i}`. -/
@[implicit_reducible]
def towerTotal : DifferentialGradedModule A :=
  twist (towerProduct J o) (towerTwist J o g) (towerTwist_smul J o g) (towerTwist_grading J o g)
    (towerTwist_towerTwist J o g hg) (towerTwist_anticomm J o g)

/-- The `i`-th component of an element of the totalization. It does not commute with the
differentials. -/
def towerTotal.π (i : ℕ) : (towerTotal J o g hg).M →ₗ[R] (J i).M :=
  (towerProduct.π J o i).toFun

/-- An element of the totalization has degree `n` if and only if its `i`-th component lies in
`Jᵢ^{n - o - i}` for all `i`. -/
theorem towerTotal.mem_grading_iff {n : ℤ} (x : (towerTotal J o g hg).M) :
    x ∈ (towerTotal J o g hg).grading n ↔
      ∀ i, towerTotal.π J o g hg i x ∈ (J i).grading (n - (o + i)) :=
  towerProduct.mem_grading_iff J o x

/-- An element of the totalization is determined by its components. -/
theorem towerTotal.eq_of_π_eq {x y : (towerTotal J o g hg).M}
    (h : ∀ i, towerTotal.π J o g hg i x = towerTotal.π J o g hg i y) : x = y :=
  towerProduct.eq_of_π_eq J o h

/-- Every family of components of matching degrees is the family of components of a point of the
totalization of degree `n`. -/
theorem towerTotal.exists_mem_grading (n : ℤ) (q : ∀ i, (J i).M)
    (hq : ∀ i, q i ∈ (J i).grading (n - (o + i))) :
    ∃ y ∈ (towerTotal J o g hg).grading n, ∀ i, towerTotal.π J o g hg i y = q i :=
  towerProduct.exists_mem_grading J o n q hq

/-- The `i`-th component of `d(x)` is `(-1)^{o + i} d_{Jᵢ}(xᵢ)` plus the `i`-th component of
`x ↦ gᵢ(x)`. -/
theorem towerTotal.π_d (i : ℕ) (x : (towerTotal J o g hg).M) :
    towerTotal.π J o g hg i ((towerTotal J o g hg).d x)
      = (((o + i).negOnePow : ℤ)) • (J i).d (towerTotal.π J o g hg i x)
        + towerTwistComp J o g i x := by
  have key : towerTotal.π J o g hg i ((towerTotal J o g hg).d x)
      = (towerProduct.π J o i).toFun ((towerProduct J o).d x)
        + (towerProduct.π J o i).toFun (towerTwist J o g x) :=
    map_add (towerProduct.π J o i).toFun _ _
  exact key.trans (congrArg₂ _ (towerProduct.π_d ..) (towerProduct.π_towerTwist ..))

/-- The zeroth component of the differential: `d(x)₀ = (-1)^o d_{J₀}(x₀)`. -/
theorem towerTotal.π_d_zero (x : (towerTotal J o g hg).M) :
    towerTotal.π J o g hg 0 ((towerTotal J o g hg).d x)
      = ((o.negOnePow : ℤ)) • (J 0).d (towerTotal.π J o g hg 0 x) := by
  rw [towerTotal.π_d]
  simp only [towerTwistComp_zero, LinearMap.zero_apply, add_zero, Nat.cast_zero, add_zero]

/-- The other components of the differential: `d(x)_{i+1} = gᵢ(xᵢ) + (-1)^{o + i + 1}
d_{J_{i+1}}(x_{i+1})`. -/
theorem towerTotal.π_d_succ (i : ℕ) (x : (towerTotal J o g hg).M) :
    towerTotal.π J o g hg (i + 1) ((towerTotal J o g hg).d x)
      = (g i).toFun (towerTotal.π J o g hg i x)
        + (((o + ((i + 1 : ℕ) : ℤ)).negOnePow : ℤ)
          • (J (i + 1)).d (towerTotal.π J o g hg (i + 1) x)) := by
  have h := towerTwistComp_succ J o g i x
  rw [towerTotal.π_d, h]
  exact add_comm _ _

/-- The homomorphism into the totalization with given `A`-linear components `T → Jᵢ` that send `Tⁿ`
to `Jᵢ^{n - o - i}` and satisfy the relations for the differentials. -/
def towerTotal.lift {T : DifferentialGradedModule A} (c : ∀ i, T.M →ₗ[R] (J i).M)
    (hsmul : ∀ (i : ℕ) (x : T.M) (a : A.A),
      c i (MulOpposite.op a • x) = MulOpposite.op a • c i x)
    (hgrading : ∀ (i : ℕ) (n : ℤ) (x : T.M), x ∈ T.grading n →
      c i x ∈ (J i).grading (n - (o + i)))
    (hd0 : ∀ x : T.M, c 0 (T.d x) = ((o.negOnePow : ℤ)) • (J 0).d (c 0 x))
    (hdsucc : ∀ (i : ℕ) (x : T.M), c (i + 1) (T.d x)
      = (((o + ((i + 1 : ℕ) : ℤ)).negOnePow : ℤ)) • (J (i + 1)).d (c (i + 1) x)
        + (g i).toFun (c i x)) :
    T ⟶ towerTotal J o g hg where
  toFun := towerProduct.liftGraded J o c hgrading
  map_smul := fun x a ↦ towerTotal.eq_of_π_eq J o g hg fun i ↦ by
    have h1 : towerTotal.π J o g hg i
        (towerProduct.liftGraded J o c hgrading (MulOpposite.op a • x))
        = c i (MulOpposite.op a • x) := rfl
    have h2 : towerTotal.π J o g hg i
        (MulOpposite.op a • towerProduct.liftGraded J o c hgrading x)
        = MulOpposite.op a • c i x := (towerProduct.π J o i).map_smul _ a
    rw [h1, h2, hsmul i x a]
  map_grading := fun n x hx ↦ (towerTotal.mem_grading_iff J o g hg _).2 fun i ↦ by
    have h : towerTotal.π J o g hg i (towerProduct.liftGraded J o c hgrading x) = c i x := rfl
    rw [h]
    exact hgrading i n x hx
  map_d := by
    refine LinearMap.ext fun x ↦ towerTotal.eq_of_π_eq J o g hg fun i ↦ ?_
    have hl : towerTotal.π J o g hg i
        ((towerProduct.liftGraded J o c hgrading ∘ₗ T.d) x) = c i (T.d x) := rfl
    have hr : towerTotal.π J o g hg i
        (((towerTotal J o g hg).d ∘ₗ towerProduct.liftGraded J o c hgrading) x)
        = towerTotal.π J o g hg i
          ((towerTotal J o g hg).d (towerProduct.liftGraded J o c hgrading x)) := rfl
    rw [hl, hr, towerTotal.π_d]
    have hc : towerTotal.π J o g hg i (towerProduct.liftGraded J o c hgrading x) = c i x := rfl
    rw [hc]
    cases i with
    | zero =>
        rw [hd0 x, towerTwistComp_zero]
        simp only [Nat.cast_zero, add_zero, LinearMap.zero_apply, add_zero]
    | succ i =>
        rw [hdsucc i x, towerTwistComp_succ, towerProduct.π_liftGraded]

/-- The `i`-th component of a homomorphism into the totalization is the given `cᵢ`. -/
@[simp] theorem towerTotal.π_lift {T : DifferentialGradedModule A} (c : ∀ i, T.M →ₗ[R] (J i).M)
    (hsmul hgrading hd0 hdsucc) (i : ℕ) (x : T.M) :
    towerTotal.π J o g hg i
      ((towerTotal.lift J o g hg c hsmul hgrading hd0 hdsucc).toFun x) = c i x := rfl

/-- For a differential graded module `M`, an injection `φ : M → I` such that
`Coker(d_M) → Coker(d_I)` is injective and `I` is the middle term of an admissible short exact
sequence whose ends are products of shifts of `A^∨`. -/
structure DualResolutionStep (M : DifferentialGradedModule A) where
  /-- The module `M` is injected into. -/
  I : DifferentialGradedModule A
  /-- The injection. -/
  φ : M ⟶ I
  /-- The map `φ` is injective. -/
  injective : Function.Injective φ.toFun
  /-- The map `Coker(d_M) → Coker(d_I)` is injective. -/
  exists_eq_d : ∀ x : M.M, (∃ w : I.M, I.d w = φ.toFun x) → ∃ y : M.M, M.d y = x
  /-- The index set of the two products of shifts of `A^∨`. -/
  ι : Type u
  /-- The shifts attached to the factors. -/
  k : ι → ℤ
  /-- The inclusion of `I' = ∏ᵢ A^∨[kᵢ]`. -/
  sub : productDualShifts A k ⟶ I
  /-- The projection to `I'' = ∏ᵢ A^∨[kᵢ + 1]`. -/
  quot : I ⟶ productDualShifts A (fun c ↦ k c + 1)
  /-- The sequence `0 → I' → I → I'' → 0` is admissible short exact. -/
  ses : IsAdmissibleShortExact sub quot

/-- Every differential graded module has such an injection. -/
theorem nonempty_dualResolutionStep (M : DifferentialGradedModule A) :
    Nonempty (DualResolutionStep M) := by
  obtain ⟨ι, _, k, b, φ, hinj, hd, i, p, hses⟩ := exists_dual_injection A M
  exact ⟨⟨_, φ, hinj, hd, ι, k, i, p, hses⟩⟩

/-- A choice of resolution step for each module, from `nonempty_dualResolutionStep`. -/
def dualResolutionStep (M : DifferentialGradedModule A) : DualResolutionStep M :=
  (nonempty_dualResolutionStep M).some

variable (M : DifferentialGradedModule A)

/-- The modules `M₀ = M` and `M_{i+1} = Coker(Mᵢ → Iᵢ)`. -/
def resolutionModule : ℕ → DifferentialGradedModule A
  | 0 => M
  | (i + 1) => Hom.cokernelObj (dualResolutionStep (resolutionModule i)).φ

/-- The module `Iᵢ` into which `Mᵢ` is injected. -/
def resolutionI (i : ℕ) : DifferentialGradedModule A :=
  (dualResolutionStep (resolutionModule M i)).I

/-- The injection `Mᵢ → Iᵢ` of the resolution tower. -/
def resolutionφ (i : ℕ) : resolutionModule M i ⟶ resolutionI M i :=
  (dualResolutionStep (resolutionModule M i)).φ

/-- The transition map `fᵢ : Iᵢ → I_{i+1}` of the resolution tower, the composition of the
projection `Iᵢ → M_{i+1}` onto the cokernel with the injection `M_{i+1} → I_{i+1}`. -/
def resolutionMap (i : ℕ) : resolutionI M i ⟶ resolutionI M (i + 1) :=
  Hom.cokernelπ (resolutionφ M i) ≫ resolutionφ M (i + 1)

/-- A cokernel projection kills the image of the map it is the cokernel of. -/
private theorem cokernelπ_toFun_toFun {M N : DifferentialGradedModule A} (f : M ⟶ N) (x : M.M) :
    (Hom.cokernelπ f).toFun (f.toFun x) = 0 := by
  rw [Hom.cokernelπ_toFun_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨x, rfl⟩

/-- The composite `Iᵢ → I_{i+1} → I_{i+2}` is zero. -/
theorem resolutionMap_resolutionMap (i : ℕ) (x : (resolutionI M i).M) :
    (resolutionMap M (i + 1)).toFun ((resolutionMap M i).toFun x) = 0 :=
  (congrArg (resolutionφ M (i + 1 + 1)).toFun
    (cokernelπ_toFun_toFun (resolutionφ M (i + 1)) _)).trans (map_zero _)

/-- The injection `M → I₀`, as a linear map on `M`. -/
def resolutionφ₀ : M.M →ₗ[R] (resolutionI M 0).M := (resolutionφ M 0).toFun

/-- The zeroth injection commutes with the right `A`-action. -/
theorem resolutionφ₀_smul (x : M.M) (a : A.A) :
    resolutionφ₀ M (MulOpposite.op a • x) = MulOpposite.op a • resolutionφ₀ M x :=
  (resolutionφ M 0).map_smul x a

/-- The zeroth injection preserves degrees. -/
theorem resolutionφ₀_grading (n : ℤ) (x : M.M) (hx : x ∈ M.grading n) :
    resolutionφ₀ M x ∈ (resolutionI M 0).grading n :=
  (resolutionφ M 0).map_grading n x hx

/-- The zeroth injection commutes with the differentials. -/
theorem resolutionφ₀_d (x : M.M) :
    resolutionφ₀ M (M.d x) = (resolutionI M 0).d (resolutionφ₀ M x) :=
  LinearMap.congr_fun (resolutionφ M 0).map_d x

/-- The map `M → I₀` is injective. -/
theorem resolutionφ₀_injective : Function.Injective (resolutionφ₀ M) :=
  (dualResolutionStep (resolutionModule M 0)).injective

/-- The composite `M → I₀ → I₁` is zero. -/
theorem resolutionMap_resolutionφ₀ (x : M.M) :
    (resolutionMap M 0).toFun (resolutionφ₀ M x) = 0 :=
  (congrArg (resolutionφ M 1).toFun (cokernelπ_toFun_toFun (resolutionφ M 0) x)).trans
    (map_zero _)

/-- The totalization `I` at offset `0` of the tower `I₀ → I₁ → ⋯`, with `Iⁿ = ∏_{i ≥ 0} Iᵢ^{n - i}`.
-/
def resolutionTotal : DifferentialGradedModule A :=
  towerTotal (resolutionI M) 0 (resolutionMap M) (resolutionMap_resolutionMap M)

/-- The `i`-th component of a point of `I`. -/
def resolutionTotal.π (i : ℕ) : (resolutionTotal M).M →ₗ[R] (resolutionI M i).M :=
  towerTotal.π (resolutionI M) 0 (resolutionMap M) (resolutionMap_resolutionMap M) i

/-- The components of `M ⟶ I`: the injection `M → I₀`, and zero in the other degrees. -/
def resolutionAugComp : ∀ i : ℕ, M.M →ₗ[R] (resolutionI M i).M
  | 0 => resolutionφ₀ M
  | (_ + 1) => 0

/-- The zeroth component of the augmentation is the injection `M → I₀`. -/
@[simp] theorem resolutionAugComp_zero : resolutionAugComp M 0 = resolutionφ₀ M := rfl

/-- The higher components of the augmentation vanish. -/
@[simp] theorem resolutionAugComp_succ (i : ℕ) : resolutionAugComp M (i + 1) = 0 := rfl

/-- The homomorphism `M ⟶ I` whose zeroth component is `M → I₀` and whose other components are zero.
-/
def resolutionAug : M ⟶ resolutionTotal M :=
  towerTotal.lift (resolutionI M) 0 (resolutionMap M) (resolutionMap_resolutionMap M)
    (resolutionAugComp M)
    (fun i x a ↦ match i with
      | 0 => resolutionφ₀_smul M x a
      | _ + 1 => (smul_zero _).symm)
    (fun i n x hx ↦ match i with
      | 0 => by
        rw [resolutionAugComp_zero, Nat.cast_zero, add_zero, sub_zero]
        exact resolutionφ₀_grading M n x hx
      | _ + 1 => Submodule.zero_mem _)
    (fun x ↦ by
      rw [resolutionAugComp_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      exact resolutionφ₀_d M x)
    (fun i x ↦ by
      cases i with
      | zero =>
        simp only [resolutionAugComp_succ, resolutionAugComp_zero, LinearMap.zero_apply, map_zero,
          smul_zero, zero_add]
        exact (resolutionMap_resolutionφ₀ M x).symm
      | succ i =>
        simp only [resolutionAugComp_succ, LinearMap.zero_apply, map_zero, smul_zero, zero_add])

/-- The zeroth component of `M ⟶ I` is `M → I₀`. -/
theorem resolutionTotal.π_resolutionAug_zero (x : M.M) :
    resolutionTotal.π M 0 ((resolutionAug M).toFun x) = resolutionφ₀ M x := rfl

/-- The higher components of the augmentation vanish. -/
theorem resolutionTotal.π_resolutionAug_succ (i : ℕ) (x : M.M) :
    resolutionTotal.π M (i + 1) ((resolutionAug M).toFun x) = 0 := rfl

end DifferentialGradedModule

end
