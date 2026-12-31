/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/DifferentialGraded/EndomorphismAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.DirectSum.Ring
public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Preliminaries.DifferentialGradedAlgebra.Abelian.Basic
public import Preliminaries.DifferentialGradedAlgebra.DGCategory

/-!
# The endomorphism algebra of an object of a differential graded category

Let `A` be a differential graded category over a commutative ring `R` and let `x` be an object of
`A`. The graded module `⨁ₙ Homⁿ(x, x)` is a differential graded `R`-algebra, whose multiplication is
the composition.

## Main definitions

* `DGCategory.endAlgebra`: the differential graded algebra of the endomorphisms of `x`
* `DGCategory.endTotal`: its underlying module
* `DGCategory.endDifferential`: its differential

## Main results

* `DGCategory.comp_heq`: composition is compatible with equalities of degrees
* `DGCategory.endDifferential_of`: the differential on homogeneous elements
-/

@[expose] public section

open CategoryTheory

namespace DGCategory

universe w v u

variable {R : Type u} [CommRing R] (A : DGCategory.{w, v, u} R) (x : A.Obj)

/-! ### Transporting composition across a degree equality -/

variable {A} in
/-- Two compositions of the same pair of morphisms, landing in degrees that are equal, are
heterogeneously equal. -/
theorem comp_heq {x y z : A.Obj} {m n k k' : ℤ} {h : m + n = k} {h' : m + n = k'} (e : k = k')
    (f : A.Hom y z m) (g : A.Hom x y n) : HEq (A.comp h f g) (A.comp h' f g) := by
  cases e
  exact heq_of_eq (congrArg (fun q ↦ A.comp q f g) (Subsingleton.elim h h'))

/-! ### The graded ring and algebra structures -/

/-- The family of homogeneous endomorphism modules of `x`. -/
abbrev endFamily : ℤ → Type w := fun n ↦ A.Hom x x n

/-- The underlying module of the endomorphism differential graded algebra of `x`: the direct sum
of the homogeneous endomorphism modules. -/
abbrev endTotal : Type w := DirectSum ℤ (endFamily A x)

/-- Composition of homogeneous endomorphisms of `x`, in the degree `m + n`. -/
def endMul {m n : ℤ} (f : A.Hom x x m) (g : A.Hom x x n) : A.Hom x x (m + n) :=
  A.comp rfl f g

/-- Composing with a scalar multiple of the identity on the left is that scalar multiple. -/
theorem endMul_smul_id_left {n : ℤ} (r : R) (a : A.Hom x x n) :
    A.comp rfl (r • A.id x) a ≍ r • a := by
  have h : (0 : ℤ) + n = n := by lia
  exact (comp_heq (h' := h) h (r • A.id x) a).trans
    (heq_of_eq (by rw [A.comp_smul_left, A.id_comp]))

/-- Composing with a scalar multiple of the identity on the right is that scalar multiple. -/
theorem endMul_smul_id_right {n : ℤ} (r : R) (a : A.Hom x x n) :
    A.comp rfl a (r • A.id x) ≍ r • a := by
  have h : n + (0 : ℤ) = n := by lia
  exact (comp_heq (h' := h) h a (r • A.id x)).trans
    (heq_of_eq (by rw [A.comp_smul_right, A.comp_id]))

/-- The graded monoid structure on the homogeneous endomorphism modules of `x`: composition and the
identity of `x`. -/
@[instance_reducible]
def endGMonoid : GradedMonoid.GMonoid (endFamily A x) :=
  letI : GradedMonoid.GMul (endFamily A x) := ⟨fun f g ↦ endMul A x f g⟩
  letI : GradedMonoid.GOne (endFamily A x) := ⟨A.id x⟩
  { one_mul := fun f ↦ Sigma.ext (zero_add f.1)
      ((comp_heq (h' := zero_add f.1) (zero_add f.1) (A.id x) f.2).trans
        (heq_of_eq (A.id_comp f.2)))
    mul_one := fun f ↦ Sigma.ext (add_zero f.1)
      ((comp_heq (h' := add_zero f.1) (add_zero f.1) f.2 (A.id x)).trans
        (heq_of_eq (A.comp_id f.2)))
    mul_assoc := fun f g h ↦ Sigma.ext (add_assoc f.1 g.1 h.1)
      ((heq_of_eq (A.assoc rfl (add_assoc f.1 g.1 h.1).symm rfl rfl f.2 g.2 h.2).symm).trans
        (comp_heq (add_assoc f.1 g.1 h.1) f.2 _)) }

/-- The graded ring structure on the homogeneous endomorphism modules of `x`, with composition as
multiplication and the identity of `x` as unit. -/
@[instance_reducible]
noncomputable def endGRing : DirectSum.GRing (endFamily A x) where
  __ := endGMonoid A x
  mul_zero f := A.comp_zero_right rfl f
  zero_mul g := A.comp_zero_left rfl g
  mul_add f g h := A.comp_add_right rfl f g h
  add_mul f g h := A.comp_add_left rfl f g h
  natCast n := n • A.id x
  natCast_zero := zero_smul ℕ (A.id x)
  natCast_succ n := succ_nsmul (A.id x) n
  intCast z := z • A.id x
  intCast_ofNat n := natCast_zsmul (A.id x) n
  intCast_negSucc_ofNat n := negSucc_zsmul (A.id x) n

/-- The graded `R`-algebra structure on the homogeneous endomorphism modules of `x`, with `r`
acting as `r • 𝟙 x`. -/
@[instance_reducible]
noncomputable def endGAlgebra :
    @DirectSum.GAlgebra ℤ R (endFamily A x) inferInstance inferInstance inferInstance inferInstance
      (endGRing A x).toGSemiring := by
  classical
  letI : DirectSum.GRing (endFamily A x) := endGRing A x
  letI : DirectSum.GSemiring (endFamily A x) := (endGRing A x).toGSemiring
  refine {
    toFun := {
      toFun := fun r ↦ r • A.id x
      map_zero' := zero_smul R (A.id x)
      map_add' := fun r s ↦ add_smul r s (A.id x) }
    map_one := one_smul R (A.id x)
    map_mul := ?_
    commutes := ?_
    smul_def := ?_ }
  · intro r s
    refine Sigma.ext (zero_add (0 : ℤ)).symm (HEq.symm ?_)
    refine (endMul_smul_id_left A x r (s • A.id x)).trans (heq_of_eq ?_)
    exact smul_smul r s (A.id x)
  · rintro r ⟨n, a⟩
    exact Sigma.ext ((zero_add n).trans (add_zero n).symm)
      ((endMul_smul_id_left A x r a).trans (endMul_smul_id_right A x r a).symm)
  · rintro r ⟨n, a⟩
    exact Sigma.ext (zero_add n).symm (endMul_smul_id_left A x r a).symm

/-! ### The differential -/

/-- The differential of `A` on the degree-`n` endomorphisms of `x`, as an `R`-linear map. -/
def endDifferentialComponent (n : ℤ) : A.Hom x x n →ₗ[R] A.Hom x x (n + 1) where
  toFun f := A.d f
  map_add' := A.d_add
  map_smul' := A.d_smul

/-- The differential of the endomorphism differential graded algebra of `x`. -/
def endDifferential : endTotal A x →ₗ[R] endTotal A x :=
  DirectSum.toModule R ℤ (endTotal A x) fun n ↦
    (DirectSum.lof R ℤ (endFamily A x) (n + 1)).comp (endDifferentialComponent A x n)

/-- The differential of `endAlgebra` sends a homogeneous endomorphism `f` of degree `n` to `A.d f`,
placed in degree `n + 1`. -/
@[simp]
theorem endDifferential_of (n : ℤ) (f : A.Hom x x n) :
    endDifferential A x (DirectSum.of (endFamily A x) n f) =
      DirectSum.of (endFamily A x) (n + 1) (A.d f) := by
  change DirectSum.toModule R ℤ (endTotal A x)
      (fun i ↦ (DirectSum.lof R ℤ (endFamily A x) (i + 1)).comp (endDifferentialComponent A x i))
      (DirectSum.lof R ℤ (endFamily A x) n f) = _
  rw [DirectSum.toModule_lof]
  exact DirectSum.lof_eq_of R ℤ (endFamily A x) (n + 1) (A.d f)

/-- The ring structure on the direct sum of the homogeneous endomorphism modules. -/
noncomputable instance endTotalRing : Ring (endTotal A x) := by
  classical
  letI : DirectSum.GRing (endFamily A x) := endGRing A x
  exact DirectSum.ring (endFamily A x)

/-- The `R`-module structure on the direct sum of the homogeneous endomorphism modules. -/
noncomputable instance endTotalModule : Module R (endTotal A x) := by
  classical
  letI : DirectSum.GRing (endFamily A x) := endGRing A x
  letI : DirectSum.GSemiring (endFamily A x) := (endGRing A x).toGSemiring
  letI : Ring (endTotal A x) := endTotalRing A x
  letI : DirectSum.GAlgebra R (endFamily A x) := endGAlgebra A x
  exact inferInstance

/-- The `R`-algebra structure on the direct sum of the homogeneous endomorphism modules. -/
noncomputable instance endTotalAlgebra : Algebra R (endTotal A x) := by
  classical
  letI : DirectSum.GRing (endFamily A x) := endGRing A x
  letI : DirectSum.GSemiring (endFamily A x) := (endGRing A x).toGSemiring
  letI : Ring (endTotal A x) := endTotalRing A x
  letI : DirectSum.GAlgebra R (endFamily A x) := endGAlgebra A x
  exact inferInstance

/-- Composing two homogeneous endomorphisms and placing the result in two equal degrees gives the
same element of the direct sum. -/
theorem endOf_comp_degree {m n k k' : ℤ} (h : m + n = k) (h' : m + n = k') (e : k = k')
    (f : A.Hom x x m) (g : A.Hom x x n) :
    DirectSum.of (endFamily A x) k (A.comp h f g) =
      DirectSum.of (endFamily A x) k' (A.comp h' f g) :=
  DirectSum.of_eq_of_heq e (comp_heq e f g)

/-- Multiplication in `endTotal` is composition in `A`. -/
theorem endTotal_of_mul_of {m n : ℤ} (f : A.Hom x x m) (g : A.Hom x x n) :
    DirectSum.of (endFamily A x) m f * DirectSum.of (endFamily A x) n g =
      DirectSum.of (endFamily A x) (m + n) (A.comp rfl f g) := by
  classical
  let _ : DirectSum.GRing (endFamily A x) := endGRing A x
  let _ : DirectSum.GSemiring (endFamily A x) := (endGRing A x).toGSemiring
  have h := DirectSum.of_mul_of (A := endFamily A x) f g
  rwa [show (GradedMonoid.GMul.mul f g : endFamily A x (m + n)) = A.comp rfl f g by
    with_unfolding_all rfl] at h

/-- The unit of `endTotal` is the identity of `x`. -/
theorem endTotal_one_eq : (1 : endTotal A x) = DirectSum.of (endFamily A x) 0 (A.id x) := by
  classical
  let _ : DirectSum.GRing (endFamily A x) := endGRing A x
  let _ : DirectSum.GSemiring (endFamily A x) := (endGRing A x).toGSemiring
  have h := DirectSum.one_def (A := endFamily A x)
  rwa [show (GradedMonoid.GOne.one : endFamily A x 0) = A.id x by with_unfolding_all rfl] at h

/-! ### The endomorphism differential graded algebra -/

private theorem endDifferential_comp_self : endDifferential A x ∘ₗ endDifferential A x = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  | of n f => simp [A.d_d]

/-- The Leibniz rule for homogeneous endomorphisms. -/
private theorem endDifferential_of_mul_of {m n : ℤ} (f : A.Hom x x m) (g : A.Hom x x n) :
    endDifferential A x (DirectSum.of (endFamily A x) m f * DirectSum.of (endFamily A x) n g) =
      endDifferential A x (DirectSum.of (endFamily A x) m f) * DirectSum.of (endFamily A x) n g +
        (m.negOnePow : ℤ) • (DirectSum.of (endFamily A x) m f *
          endDifferential A x (DirectSum.of (endFamily A x) n g)) := by
  have h₁ : (m + 1) + n = (m + n) + 1 := by lia
  have h₂ : m + (n + 1) = (m + n) + 1 := by lia
  have hd := A.leibniz (f := g) (g := f) (h := rfl)
  rw [← Int.coe_negOnePow R m, Int.cast_smul_eq_zsmul] at hd
  rw [endDifferential_of, endDifferential_of, endTotal_of_mul_of, endTotal_of_mul_of,
    endTotal_of_mul_of, endDifferential_of, endOf_comp_degree A x rfl h₁ h₁ (A.d f) g,
    endOf_comp_degree A x rfl h₂ h₂ f (A.d g), ← map_zsmul, ← map_add]
  exact congrArg _ hd

/-- The tautological grading of the direct sum is a grading of the algebra. -/
private theorem gradedMonoid_rangeGrading :
    SetLike.GradedMonoid (DirectSum.rangeGrading R (endFamily A x)) where
  one_mem := ⟨A.id x, (DirectSum.lof_eq_of ..).trans (endTotal_one_eq A x).symm⟩
  mul_mem m n a b ha hb := by
    obtain ⟨f, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := hb
    exact ⟨endMul A x f g, (DirectSum.lof_eq_of ..).trans (endTotal_of_mul_of A x f g).symm⟩

/-- The differential graded algebra `⨁ₙ Homⁿ(x, x)` of the endomorphisms of `x`, with composition as
multiplication. -/
@[implicit_reducible]
noncomputable def endAlgebra : DifferentialGradedAlgebra R :=
  letI : DirectSum.Decomposition (DirectSum.rangeGrading R (endFamily A x)) :=
    DirectSum.rangeGradingDecomposition R (endFamily A x)
  letI : SetLike.GradedMonoid (DirectSum.rangeGrading R (endFamily A x)) := by
    exact gradedMonoid_rangeGrading A x
  { A := endTotal A x
    grading := DirectSum.rangeGrading R (endFamily A x)
    gradedAlg := DirectSum.IsInternal.gradedAlgebra (DirectSum.Decomposition.isInternal _)
    d := endDifferential A x
    d_comp_d := by exact endDifferential_comp_self A x
    d_mem n a ha := by
      obtain ⟨f, rfl⟩ := ha
      exact ⟨A.d f, (DirectSum.lof_eq_of ..).trans (endDifferential_of A x n f).symm⟩
    leibniz m n a b ha hb := by
      obtain ⟨f, rfl⟩ := ha
      obtain ⟨g, rfl⟩ := hb
      exact endDifferential_of_mul_of A x f g }

/-- The underlying algebra of `endAlgebra` is the direct sum of the homogeneous endomorphism
modules. -/
@[simp] theorem endAlgebra_A : (endAlgebra A x).A = endTotal A x := rfl

/-- The grading of `endAlgebra` is the tautological grading of the direct sum. -/
@[simp] theorem endAlgebra_grading (n : ℤ) :
    (endAlgebra A x).grading n = DirectSum.rangeGrading R (endFamily A x) n := rfl

/-- The differential of `endAlgebra` is `endDifferential`. -/
@[simp] theorem endAlgebra_d : (endAlgebra A x).d = endDifferential A x := rfl

end DGCategory
