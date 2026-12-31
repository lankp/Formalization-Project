/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/SplitEqualizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Mathlib.Logic.Equiv.PartialEquiv
public import SchemeTheory.Descent.Module.DescentData

/-!
# The split equalizer of a descent datum

Let `D` be a descent datum with module `N` and isomorphism `φ`.

## Main definitions

* `ModuleCat.DescentData.descentComparisonHom`: the map `N → A ⊗[R] N`, `n ↦ φ (n ⊗ 1)`.
* `ModuleCat.DescentData.transition12AfterUnitHom`: the map `x ↦ φ₁₂ (x ⊗ 1)` from `A ⊗[R] N` to
  `A ⊗[R] A ⊗[R] N`.
* `ModuleCat.DescentData.rightUnitBaseChangeHom`: the map `a ⊗ n ↦ a ⊗ 1 ⊗ n`.

## Main results

* `ModuleCat.DescentData.isSplitEqualizer_descentComparison`: the first map is a split equalizer of
  the other two.

## References

* [Stacks Project, Tag 08WZ](https://stacks.math.columbia.edu/tag/08WZ)
* [Stacks Project, Tag 08X1](https://stacks.math.columbia.edu/tag/08X1)
-/

@[expose] public section

universe u v w

noncomputable section

namespace ModuleCat.DescentData

open CategoryTheory TensorProduct

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The element `φ (n ⊗ 1)`. -/
def descentComparisonLeft (D : DescentData.{u, v, w} R A) (n : D.module) :
    A ⊗[R] restrictModule R A D.module :=
  D.transitionRestrictScalars R A (n ⊗ₜ[R] (1 : A))

/-- The linear map `x ↦ φ₁₂ (x ⊗ 1)`. -/
def transition12AfterUnit (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] restrictModule R A D.module) →ₗ[R]
      ((A ⊗[R] A) ⊗[R] restrictModule R A D.module) :=
  (transition12 R A D.module D.transition).comp
    ((TensorProduct.mk R (A ⊗[R] restrictModule R A D.module) A).flip 1)

/-- The linear map `a ⊗ n ↦ (a ⊗ 1) ⊗ n`. -/
def rightUnitBaseChange (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] restrictModule R A D.module) →ₗ[R]
      ((A ⊗[R] A) ⊗[R] restrictModule R A D.module) :=
  TensorProduct.map ((TensorProduct.mk R A A).flip 1) LinearMap.id

/-- The action of `a ⊗ 1` on `A ⊗[R] N` is that of `a` on the first factor. -/
private theorem target_first_factor_smul (N : ModuleCat.{w} A) (a : A)
    (x : A ⊗[R] restrictModule R A N) :
    (a ⊗ₜ[R] (1 : A)) • x = a • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul b n =>
      rw [targetTensor_smul_tmul]
      simp [smul_tmul']

/-- An additive map from a tensor product commutes with the action of `a` if it does so on pure
tensors. -/
private theorem map_smul_of_tmul {R A M N Y F : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [AddCommMonoid Y] [DistribSMul A (M ⊗[R] N)]
    [DistribSMul A Y] [FunLike F (M ⊗[R] N) Y] [AddMonoidHomClass F (M ⊗[R] N) Y] (f : F)
    (a : A) (h : ∀ (m : M) (n : N), f (a • m ⊗ₜ[R] n) = a • f (m ⊗ₜ[R] n))
    (x : M ⊗[R] N) : f (a • x) = a • f x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul m n => exact h m n

/-- The map `n ↦ φ (n ⊗ 1)` is additive. -/
private theorem descentComparisonLeft_add (D : DescentData.{u, v, w} R A)
    (x y : D.module) :
    descentComparisonLeft R A D (x + y) =
      descentComparisonLeft R A D x + descentComparisonLeft R A D y := by
  change D.transition
      (((show restrictModule R A D.module from x) +
        (show restrictModule R A D.module from y)) ⊗ₜ[R] (1 : A)) =
    D.transition ((show restrictModule R A D.module from x) ⊗ₜ[R] (1 : A)) +
      D.transition ((show restrictModule R A D.module from y) ⊗ₜ[R] (1 : A))
  rw [add_tmul, map_add]

/-- The map `n ↦ φ (n ⊗ 1)` is `A`-linear. -/
private theorem descentComparisonLeft_smul (D : DescentData.{u, v, w} R A) (a : A)
    (n : D.module) :
    descentComparisonLeft R A D (a • n) = a • descentComparisonLeft R A D n := by
  have h : D.transition ((a ⊗ₜ[R] (1 : A)) • ((show restrictModule R A D.module from n) ⊗ₜ[R]
      (1 : A))) = (a ⊗ₜ[R] (1 : A)) • D.transition (n ⊗ₜ[R] (1 : A)) :=
    D.transition.map_smul _ _
  have hn : restrictedScalarAction R A D.module a n = a • n :=
    restrictedScalarAction_apply R A D.module a n
  rwa [sourceTensor_smul_tmul, hn, one_mul, target_first_factor_smul] at h

/-- The associativity isomorphism is linear for the action of `A` on the first factor. -/
private theorem assoc_symm_first_smul (N : ModuleCat.{w} A) (a b : A)
    (z : A ⊗[R] restrictModule R A N) :
    (TensorProduct.assoc R A A (restrictModule R A N)).symm
        ((a * b) ⊗ₜ[R] z) =
      a • (TensorProduct.assoc R A A (restrictModule R A N)).symm (b ⊗ₜ[R] z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz', smul_add]
  | tmul c n => simp [TensorProduct.assoc_symm_tmul, smul_tmul']

/-- The `R`-linear map `a ⊗ n ↦ a • n`. -/
private def equalizerLeftRetractionR (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] restrictModule R A D.module) →ₗ[R] restrictModule R A D.module :=
  TensorProduct.lift (restrictedScalarAction R A D.module).toLinearMap

/-- The `R`-linear map `a ⊗ b ↦ a * b`. -/
private def equalizerScalarProductR : A ⊗[R] A →ₗ[R] A :=
  TensorProduct.lift (LinearMap.mul R A)

/-- The `A`-linear map `a ⊗ n ↦ a • n`. -/
private def equalizerLeftRetraction (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] restrictModule R A D.module) →ₗ[A] D.module where
  toFun x := equalizerLeftRetractionR R A D x
  map_add' x y := (equalizerLeftRetractionR R A D).map_add x y
  map_smul' a x := map_smul_of_tmul (equalizerLeftRetractionR R A D) a (fun b n ↦ by
    change (show D.module from restrictedScalarAction R A D.module (a * b) n) =
      a • (show D.module from restrictedScalarAction R A D.module b n)
    rw [restrictedScalarAction_apply, restrictedScalarAction_apply]
    exact (mul_smul a b (show D.module from n))) x

/-- The maps `equalizerLeftRetraction` and `equalizerLeftRetractionR` have the same values. -/
private theorem equalizerLeftRetraction_apply (D : DescentData.{u, v, w} R A)
    (x : A ⊗[R] restrictModule R A D.module) :
    equalizerLeftRetraction R A D x = equalizerLeftRetractionR R A D x := rfl

/-- The `A`-linear map `a ⊗ n ↦ a • n` to the lift of `N` to a higher universe. -/
private def equalizerLeftRetractionLift (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] restrictModule R A D.module) →ₗ[A] ULift.{v} D.module where
  toFun x := ULift.up (equalizerLeftRetraction R A D x)
  map_add' x y := congrArg ULift.up ((equalizerLeftRetraction R A D).map_add x y)
  map_smul' a x := congrArg ULift.up ((equalizerLeftRetraction R A D).map_smul a x)

/-- The `A`-linear map `a ⊗ b ↦ a * b`. -/
private def equalizerScalarProduct : (A ⊗[R] A) →ₗ[A] A where
  toFun := equalizerScalarProductR R A
  map_add' x y := (equalizerScalarProductR R A).map_add x y
  map_smul' a x := map_smul_of_tmul (equalizerScalarProductR R A) a (fun b c ↦ mul_assoc a b c) x

/-- The `R`-linear map `(a ⊗ b) ⊗ n ↦ (a * b) ⊗ n`. -/
private def equalizerRightRetractionR (D : DescentData.{u, v, w} R A) :
    ((A ⊗[R] A) ⊗[R] restrictModule R A D.module) →ₗ[R]
      (A ⊗[R] restrictModule R A D.module) :=
  TensorProduct.map ((equalizerScalarProduct R A).restrictScalars R) LinearMap.id

/-- The `A`-linear map `(a ⊗ b) ⊗ n ↦ (a * b) ⊗ n`. -/
private def equalizerRightRetraction (D : DescentData.{u, v, w} R A) :
    ((A ⊗[R] A) ⊗[R] restrictModule R A D.module) →ₗ[A]
      (A ⊗[R] restrictModule R A D.module) where
  toFun x := equalizerRightRetractionR R A D x
  map_add' x y := (equalizerRightRetractionR R A D).map_add x y
  map_smul' a x := map_smul_of_tmul (equalizerRightRetractionR R A D) a (fun p n ↦ by
    change equalizerRightRetractionR R A D ((a • p) ⊗ₜ[R] n) =
      a • equalizerRightRetractionR R A D (p ⊗ₜ[R] n)
    simp only [equalizerRightRetractionR, TensorProduct.map_tmul,
      LinearMap.restrictScalars_apply, smul_tmul']
    rw [(equalizerScalarProduct R A).map_smul]) x

/-- The `A`-linear map `N → A ⊗[R] N`, `n ↦ φ (n ⊗ 1)`. -/
noncomputable def descentComparisonHom (D : DescentData.{u, v, w} R A) :
    ULift.{v} D.module →ₗ[A] (A ⊗[R] restrictModule R A D.module) where
  toFun x := descentComparisonLeft R A D x.down
  map_add' x y := by
    exact descentComparisonLeft_add R A D x.down y.down
  map_smul' a x := by
    exact descentComparisonLeft_smul R A D a x.down

/-- The `A`-linear map `x ↦ φ₁₂ (x ⊗ 1)`. -/
noncomputable def transition12AfterUnitHom (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] restrictModule R A D.module) →ₗ[A]
      ((A ⊗[R] A) ⊗[R] restrictModule R A D.module) where
  toFun x := transition12AfterUnit R A D x
  map_add' x y := (transition12AfterUnit R A D).map_add x y
  map_smul' a x := by
    exact map_smul_of_tmul (transition12AfterUnit R A D) a
      (fun b n ↦ assoc_symm_first_smul R A D.module a b (D.transition (n ⊗ₜ[R] (1 : A)))) x

/-- The `A`-linear map `a ⊗ n ↦ (a ⊗ 1) ⊗ n`. -/
noncomputable def rightUnitBaseChangeHom (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] restrictModule R A D.module) →ₗ[A]
      ((A ⊗[R] A) ⊗[R] restrictModule R A D.module) where
  toFun x := rightUnitBaseChange R A D x
  map_add' x y := (rightUnitBaseChange R A D).map_add x y
  map_smul' a x := by
    exact map_smul_of_tmul (rightUnitBaseChange R A D) a (fun _ _ ↦ rfl) x

/-- The value of `descentComparisonHom` at `n` is `φ (n ⊗ 1)`. -/
theorem descentComparisonHom_apply (D : DescentData.{u, v, w} R A) (n : D.module) :
    descentComparisonHom R A D (ULift.up n) = descentComparisonLeft R A D n := rfl

/-- The map `transition12AfterUnitHom` as an `R`-linear map is `transition12AfterUnit`. -/
theorem transition12AfterUnitHom_restrictScalars (D : DescentData.{u, v, w} R A) :
    (transition12AfterUnitHom R A D).restrictScalars R = transition12AfterUnit R A D := rfl

/-- The map `rightUnitBaseChangeHom` as an `R`-linear map is `rightUnitBaseChange`. -/
theorem rightUnitBaseChangeHom_restrictScalars (D : DescentData.{u, v, w} R A) :
    (rightUnitBaseChangeHom R A D).restrictScalars R = rightUnitBaseChange R A D := rfl

/-- The `R`-linear map `n ⊗ a ↦ a • n`. -/
private def sourceUnitCollapse (D : DescentData.{u, v, w} R A) :
    (restrictModule R A D.module ⊗[R] A) →ₗ[R] restrictModule R A D.module :=
  (equalizerLeftRetractionR R A D).comp
    (TensorProduct.comm R (restrictModule R A D.module) A).toLinearMap

/-- The map `sourceUnitCollapse` sends `n ⊗ 1` to `n`. -/
private theorem sourceUnitCollapse_tmul (D : DescentData.{u, v, w} R A)
    (n : restrictModule R A D.module) :
    sourceUnitCollapse R A D (n ⊗ₜ[R] (1 : A)) = n := by
  simp [sourceUnitCollapse, equalizerLeftRetractionR,
    TensorProduct.comm_tmul, TensorProduct.lift.tmul]

/-- The map `n ↦ φ (n ⊗ 1)` is injective. -/
private theorem descentComparisonLeft_injective (D : DescentData.{u, v, w} R A) :
    Function.Injective (descentComparisonLeft R A D) := by
  intro x y h
  have hθ : D.transition (x ⊗ₜ[R] (1 : A)) =
      D.transition (y ⊗ₜ[R] (1 : A)) := by
    simpa [descentComparisonLeft, transitionRestrictScalars_apply] using h
  have hxy := congrArg (sourceUnitCollapse R A D) (D.transition.injective hθ)
  have hx := sourceUnitCollapse_tmul R A D (show restrictModule R A D.module from x)
  have hy := sourceUnitCollapse_tmul R A D (show restrictModule R A D.module from y)
  rwa [hx, hy] at hxy

/-- Exchanging the last two factors of `x ⊗ 1` gives `rightUnitBaseChange`. -/
private theorem rightComm_unit (D : DescentData.{u, v, w} R A)
    (x : A ⊗[R] restrictModule R A D.module) :
    (TensorProduct.rightComm R A (restrictModule R A D.module) A)
        (x ⊗ₜ[R] (1 : A)) = rightUnitBaseChange R A D x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_tmul, map_add, hx, hy, map_add]
  | tmul a n =>
      simp [rightUnitBaseChange, TensorProduct.rightComm_tmul,
        TensorProduct.map_tmul, TensorProduct.mk_apply]

/-- The two maps to `A ⊗[R] A ⊗[R] N` agree on the elements `φ (n ⊗ 1)`. -/
private theorem descentComparison_cocycle (D : DescentData.{u, v, w} R A)
    (n : D.module) :
    transition12AfterUnit R A D (descentComparisonLeft R A D n) =
      rightUnitBaseChange R A D (descentComparisonLeft R A D n) := by
  have h := congrArg (fun f ↦ f ((n ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A))) D.cocycle
  change transition12 R A D.module D.transition
      ((transition01 R A D.module D.transition)
        ((n ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A))) =
    transition02 R A D.module D.transition
      ((n ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A)) at h
  rw [transition01, LinearMap.rTensor_tmul] at h
  change transition12AfterUnit R A D (D.transition (n ⊗ₜ[R] (1 : A))) =
    (TensorProduct.rightComm R A (restrictModule R A D.module) A)
      (D.transition (n ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A)) at h
  rw [rightComm_unit] at h
  simpa [descentComparisonLeft, transitionRestrictScalars_apply] using h

/-- The map `equalizerRightRetractionR` is a retraction of `rightUnitBaseChange`. -/
private theorem equalizerRightRetraction_unit (D : DescentData.{u, v, w} R A)
    (x : A ⊗[R] restrictModule R A D.module) :
    equalizerRightRetractionR R A D (rightUnitBaseChange R A D x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul a n =>
      change (a * 1) ⊗ₜ[R] n = a ⊗ₜ[R] n
      simp

/-- The map `equalizerRightRetractionR` sends `a ⊗ x` to `a • x`. -/
private theorem equalizerRightRetraction_assoc (D : DescentData.{u, v, w} R A)
    (a : A) (x : A ⊗[R] restrictModule R A D.module) :
    equalizerRightRetractionR R A D
        ((TensorProduct.assoc R A A (restrictModule R A D.module)).symm
          (a ⊗ₜ[R] x)) = a • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy, smul_add]
  | tmul b n =>
      change (a * b) ⊗ₜ[R] n = a • (b ⊗ₜ[R] n)
      simp [smul_tmul']

/-- The composite of `x ↦ φ₁₂ (x ⊗ 1)` and `(a ⊗ b) ⊗ n ↦ (a * b) ⊗ n` is that of `a ⊗ n ↦ a • n`
and `n ↦ φ (n ⊗ 1)`. -/
private theorem equalizerRightRetraction_transition (D : DescentData.{u, v, w} R A)
    (x : A ⊗[R] restrictModule R A D.module) :
    equalizerRightRetractionR R A D (transition12AfterUnit R A D x) =
      descentComparisonLeft R A D (equalizerLeftRetractionR R A D x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add]
      exact (descentComparisonLeft_add R A D _ _).symm
  | tmul a n =>
      change equalizerRightRetractionR R A D
          ((TensorProduct.assoc R A A (restrictModule R A D.module)).symm
            (a ⊗ₜ[R] D.transition (n ⊗ₜ[R] (1 : A)))) =
        descentComparisonLeft R A D (a • n)
      rw [equalizerRightRetraction_assoc]
      exact (descentComparisonLeft_smul R A D a n).symm

/-- The map `a ⊗ n ↦ a • n` is a retraction of `n ↦ φ (n ⊗ 1)`. -/
private theorem descentComparison_unit (D : DescentData.{u, v, w} R A)
    (n : D.module) :
    equalizerLeftRetractionR R A D (descentComparisonLeft R A D n) = n := by
  have hc := descentComparison_cocycle R A D n
  have ht := equalizerRightRetraction_transition R A D
    (descentComparisonLeft R A D n)
  have hg := equalizerRightRetraction_unit R A D
    (descentComparisonLeft R A D n)
  have h := congrArg (equalizerRightRetractionR R A D) hc
  rw [ht, hg] at h
  exact descentComparisonLeft_injective R A D h

/-- The retractions `r` and `t` of the split equalizer `isSplitEqualizer_descentComparison`, as
`R`-linear maps. -/
theorem exists_retractions (D : DescentData.{u, v, w} R A) :
    ∃ (r : (A ⊗[R] restrictModule R A D.module) →ₗ[R] restrictModule R A D.module)
      (t : ((A ⊗[R] A) ⊗[R] restrictModule R A D.module) →ₗ[R]
        (A ⊗[R] restrictModule R A D.module)),
      (∀ n, transition12AfterUnit R A D (descentComparisonLeft R A D n) =
        rightUnitBaseChange R A D (descentComparisonLeft R A D n)) ∧
      (∀ n, r (descentComparisonLeft R A D n) = n) ∧
      (∀ x, t (rightUnitBaseChange R A D x) = x) ∧
      ∀ x, t (transition12AfterUnit R A D x) = descentComparisonLeft R A D (r x) :=
  ⟨equalizerLeftRetractionR R A D, equalizerRightRetractionR R A D,
    descentComparison_cocycle R A D, descentComparison_unit R A D,
    equalizerRightRetraction_unit R A D, equalizerRightRetraction_transition R A D⟩

/-- The map `n ↦ φ (n ⊗ 1)` is a split equalizer of the two maps from `A ⊗[R] N` to
`A ⊗[R] A ⊗[R] N`. -/
@[stacks 08WZ]
theorem isSplitEqualizer_descentComparison
    (D : DescentData.{u, v, w} R A) :
    Nonempty (IsSplitEqualizer
      (ModuleCat.ofHom (transition12AfterUnitHom R A D))
      (ModuleCat.ofHom (rightUnitBaseChangeHom R A D))
      (ModuleCat.ofHom (descentComparisonHom R A D))) := by
  refine ⟨{
    leftRetraction := ModuleCat.ofHom (equalizerLeftRetractionLift R A D)
    rightRetraction := ModuleCat.ofHom (equalizerRightRetraction R A D)
    condition := ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    ι_leftRetraction := ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    bottom_rightRetraction := ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    top_rightRetraction := ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_) }⟩
  · exact descentComparison_cocycle R A D z.down
  · exact congrArg ULift.up (descentComparison_unit R A D z.down)
  · exact equalizerRightRetraction_unit R A D x
  · exact equalizerRightRetraction_transition R A D x

/-- The map `descentComparisonHom` is injective. -/
theorem descentComparisonHom_injective (D : DescentData.{u, v, w} R A) :
    Function.Injective (descentComparisonHom R A D) := by
  have hmono : Mono (ModuleCat.ofHom (descentComparisonHom R A D) :
      ModuleCat.of A (ULift.{v} D.module) ⟶
        ModuleCat.of A (A ⊗[R] restrictModule R A D.module)) :=
    CategoryTheory.Limits.Fork.IsLimit.mono
      (Classical.choice (isSplitEqualizer_descentComparison R A D)).isEqualizer
  exact (ModuleCat.mono_iff_injective
    (ModuleCat.ofHom (descentComparisonHom R A D))).mp hmono

end ModuleCat.DescentData
