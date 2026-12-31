/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleTensorEquivalence
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedRestriction
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorAlgebraComparison

/-!
# Restriction of scalars along `B → Aᵒᵖ ⊗_R B`

Restriction of scalars along a homomorphism `A → B` of differential graded algebras commutes with
direct sums and with shifts, and it preserves admissible short exact sequences. The restriction of
the module `Aᵒᵖ ⊗_R B` to `B` is `(A ⊗_R B)_B`.

## Main definitions

* `DifferentialGradedModule.restrictScalarsDirectSumObjIso`,
  `DifferentialGradedModule.restrictScalarsShiftIso`: the compatibility with direct sums and with
  shifts.
* `DifferentialGraded.Bimodule.oppTensorEquiv`: the isomorphism `Aᵒᵖ ⊗_R B ≃ A ⊗_R B` of modules
  over `R`.
* `DifferentialGraded.Bimodule.baseChangeRegularIso`: the restriction of `Aᵒᵖ ⊗_R B` to `B` is
  `(A ⊗_R B)_B`.
* `DifferentialGraded.Bimodule.ofTensorRightModuleToTensorIso`: the restriction of a bimodule, as a
  module over `Aᵒᵖ ⊗_R B`, to `B` is its underlying `B`-module.

## References

* [Stacks Project, Tag 0FQJ](https://stacks.math.columbia.edu/tag/0FQJ)
* [Stacks Project, Tag 0BZ4](https://stacks.math.columbia.edu/tag/0BZ4)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- A homomorphism of *graded* right `B`-modules is a homomorphism of graded right `A`-modules
between the restrictions along `φ : A → B`. -/
def restrictScalarsGradedHom (φ : A.Hom B) {N N' : DifferentialGradedModule B}
    (f : GradedHom N N') : GradedHom (restrictScalars φ N) (restrictScalars φ N') where
  toFun := f.toFun
  map_smul x a := f.map_smul x (φ.toAlgebraHom a)
  map_grading := f.map_grading

/-- Restriction of scalars preserves admissible short exact sequences. -/
theorem restrictScalarsHom_isAdmissibleShortExact (φ : A.Hom B)
    {K L M : DifferentialGradedModule B} (i : K ⟶ L) (p : L ⟶ M)
    (h : IsAdmissibleShortExact i p) :
    IsAdmissibleShortExact (restrictScalarsHom φ i) (restrictScalarsHom φ p) where
  injective := h.injective
  surjective := h.surjective
  exact := h.exact
  admissibleMono :=
    ⟨restrictScalarsGradedHom φ h.admissibleMono.choose, h.admissibleMono.choose_spec⟩
  admissibleEpi :=
    ⟨restrictScalarsGradedHom φ h.admissibleEpi.choose, h.admissibleEpi.choose_spec⟩

/-- Restriction of scalars commutes with direct sums. -/
def restrictScalarsDirectSumObjIso (φ : A.Hom B) {ι : Type u}
    (N : ι → DifferentialGradedModule B) :
    restrictScalars φ (directSumObj N) ≅ directSumObj (fun i ↦ restrictScalars φ (N i)) :=
  Hom.isoOfBijective
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
    Function.bijective_id

/-- Isomorphisms `N i ≅ N' i` induce an isomorphism of the direct sums. -/
def directSumObjMapIso {ι : Type u} [DecidableEq ι] {N N' : ι → DifferentialGradedModule B}
    (e : ∀ i, N i ≅ N' i) : directSumObj N ≅ directSumObj N' where
  hom := directSumMap fun i ↦ (e i).hom
  inv := directSumMap fun i ↦ (e i).inv
  hom_inv_id := directSum_hom_ext fun j ↦ by
    rw [Category.comp_id, ← Category.assoc, directSumInj_comp_directSumMap, Category.assoc,
      directSumInj_comp_directSumMap, Iso.hom_inv_id_assoc]
  inv_hom_id := directSum_hom_ext fun j ↦ by
    rw [Category.comp_id, ← Category.assoc, directSumInj_comp_directSumMap, Category.assoc,
      directSumInj_comp_directSumMap, Iso.inv_hom_id_assoc]

/-- Restriction of scalars commutes with shifts. -/
def restrictScalarsShiftIso (φ : A.Hom B) (N : DifferentialGradedModule B) (k : ℤ) :
    restrictScalars φ (shift N k) ≅ shift (restrictScalars φ N) k :=
  Hom.isoOfBijective
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
    Function.bijective_id

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R]

variable (A B : DifferentialGradedAlgebra.{u, u} R)

/-- The identification of the carrier of `Aᵒᵖ ⊗_R B` with that of `A ⊗_R B`: the identification
`DifferentialGraded.Opposite.equiv` of the graded opposite of `A` with `A`, tensored with the
identity of `B`. -/
def oppTensorEquiv : (tensorAlgebra A B).A ≃ₗ[R] (tensorProduct A B).A :=
  ((GradedTensorProduct.of R (oppAlgebra A).grading B.grading).symm.trans
    (TensorProduct.congr (DifferentialGradedAlgebra.opposite R A).equiv
      (LinearEquiv.refl R B.A))).trans (GradedTensorProduct.of R A.grading B.grading)

/-- The identification of carriers on a pure tensor. -/
theorem oppTensorEquiv_tmul (a : (oppAlgebra A).A) (b : B.A) :
    oppTensorEquiv A B ((a ᵍ⊗ₜ[R] b : (oppAlgebra A).grading ᵍ⊗[R] B.grading)) =
      (((DifferentialGradedAlgebra.opposite R A).equiv a) ᵍ⊗ₜ[R] b :
        A.grading ᵍ⊗[R] B.grading) :=
  rfl

/-- The identification of carriers preserves the grading. -/
theorem oppTensorEquiv_mem_grading (n : ℤ) (x : (tensorAlgebra A B).A)
    (hx : x ∈ (tensorAlgebra A B).grading n) :
    oppTensorEquiv A B x ∈ (tensorProduct A B).grading n := by
  refine tensorProductGrading_induction (oppAlgebra A) B n
    (motive := fun x ↦ oppTensorEquiv A B x ∈ (tensorProduct A B).grading n) ?_ ?_ ?_ ?_ x hx
  · simpa only [map_zero] using ((tensorProduct A B).grading n).zero_mem
  · intro y z hy hz
    simpa only [map_add] using ((tensorProduct A B).grading n).add_mem hy hz
  · intro r y hy
    simpa only [map_smul] using ((tensorProduct A B).grading n).smul_mem r hy
  · intro p q a b ha hb hpq
    rw [oppTensorEquiv_tmul]
    rw [← hpq]
    exact tmul_mem_grading A B p q _ b
      (((DifferentialGradedAlgebra.opposite R A).mem_grading_iff p a).mp ha) hb

/-- The identification of carriers commutes with the signed differentials. -/
theorem oppTensorEquiv_d (x : (tensorAlgebra A B).A) :
    oppTensorEquiv A B ((tensorAlgebra A B).d x) =
      (tensorProduct A B).d (oppTensorEquiv A B x) := by
  refine tensorProduct_induction (oppAlgebra A) B
    (P := fun x ↦ oppTensorEquiv A B ((tensorAlgebra A B).d x) =
      (tensorProduct A B).d (oppTensorEquiv A B x)) ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro y z hy hz
    simp only [map_add, hy, hz]
  · intro m n a b
    have hma : ((DifferentialGradedAlgebra.opposite R A).equiv (a : (oppAlgebra A).A)) ∈
        A.grading m :=
      ((DifferentialGradedAlgebra.opposite R A).mem_grading_iff m _).mp a.property
    rw [tensorProductDifferential_tmul (oppAlgebra A) B m a (b : B.A), map_add,
      oppTensorEquiv_tmul, map_zsmul, oppTensorEquiv_tmul, oppTensorEquiv_tmul,
      tensorProductDifferential_tmul A B m
        (⟨_, hma⟩ : A.grading m) (b : B.A),
      (DifferentialGradedAlgebra.opposite R A).map_d]

/-- The identification of carriers is right linear for multiplication by `1 ⊗ b`, which is the
right `B`-action on either tensor product algebra. -/
theorem oppTensorEquiv_mul_includeRight (x : (tensorAlgebra A B).A) (b : B.A) :
    oppTensorEquiv A B
        (x * (tensorIncludeRightHom (oppAlgebra A) B).toAlgebraHom b) =
      oppTensorEquiv A B x * (tensorIncludeRightHom A B).toAlgebraHom b := by
  have hopp : ((tensorIncludeRightHom (oppAlgebra A) B).toAlgebraHom b :
      (tensorAlgebra A B).A) =
      ((1 : (oppAlgebra A).A) ᵍ⊗ₜ[R] b : (oppAlgebra A).grading ᵍ⊗[R] B.grading) := rfl
  have hplain : ((tensorIncludeRightHom A B).toAlgebraHom b : (tensorProduct A B).A) =
      ((1 : A.A) ᵍ⊗ₜ[R] b : A.grading ᵍ⊗[R] B.grading) := rfl
  refine tensorProduct_induction (oppAlgebra A) B
    (P := fun x ↦ oppTensorEquiv A B
        (x * (tensorIncludeRightHom (oppAlgebra A) B).toAlgebraHom b) =
      oppTensorEquiv A B x * (tensorIncludeRightHom A B).toAlgebraHom b) ?_ ?_ ?_ x
  · simp only [zero_mul, map_zero]
  · intro y z hy hz
    simp only [add_mul, map_add, hy, hz]
  · intro m n a b'
    rw [hopp, hplain, tmul_mul_one_tmul (oppAlgebra A) B (a : (oppAlgebra A).A) (b' : B.A) b,
      oppTensorEquiv_tmul, oppTensorEquiv_tmul, tmul_mul_one_tmul A B _ (b' : B.A) b]

/-- The restriction of the module `Aᵒᵖ ⊗_R B` to `B` is `(A ⊗_R B)_B`. -/
def baseChangeRegularIso :
    ofTensorRightModule A B (regularModule (tensorAlgebra A B)) ≅ baseChangeModule A B :=
  Hom.isoOfBijective
    { toFun := (oppTensorEquiv A B).toLinearMap
      map_smul := fun x b ↦ oppTensorEquiv_mul_includeRight A B x b
      map_grading := oppTensorEquiv_mem_grading A B
      map_d := LinearMap.ext (oppTensorEquiv_d A B) }
    (oppTensorEquiv A B).bijective

/-- The restriction of `⨁ᵢ (Aᵒᵖ ⊗_R B)[kᵢ]` to `B` is `⨁ᵢ (A ⊗_R B)_B[kᵢ]`. -/
def baseChangeDirectSumShiftsIso {ι : Type u} [DecidableEq ι] (k : ι → ℤ) :
    ofTensorRightModule A B (directSumShifts (tensorAlgebra A B) k) ≅
      directSumObj (fun i ↦ shift (baseChangeModule A B) (k i)) :=
  restrictScalarsDirectSumObjIso (tensorIncludeRightHom (oppAlgebra A) B)
      (fun i ↦ shift (regularModule (tensorAlgebra A B)) (k i)) ≪≫
    directSumObjMapIso (fun i ↦
      restrictScalarsShiftIso (tensorIncludeRightHom (oppAlgebra A) B)
          (regularModule (tensorAlgebra A B)) (k i) ≪≫
        (shiftFunctor B (k i)).mapIso (baseChangeRegularIso A B))

/-- The restriction to `B` of a bimodule `M`, as a module over `Aᵒᵖ ⊗_R B`, is the `B`-module `M`.
-/
def ofTensorRightModuleToTensorIso (M : Bimodule A B) :
    ofTensorRightModule A B (toTensorModule A B M) ≅ M.rightModule :=
  Hom.isoOfBijective
    { toFun := LinearMap.id
      map_smul := fun x b ↦ tensorActionApply_includeRight A B M b x
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
    Function.bijective_id

end DifferentialGraded.Bimodule

end
