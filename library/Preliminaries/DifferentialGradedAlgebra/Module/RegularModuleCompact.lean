/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/RegularModuleCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryCoproducts
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleCohomology
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators

/-!
# The regular module is a compact object of the derived category

For every family of objects `Fᵢ` of `D(A, d)`, the map `⨁ᵢ Hom(A, Fᵢ) → Hom(A, ∐ᵢ Fᵢ)` is bijective.

## Main definitions

* `DifferentialGradedModule.rightMulHom`: right multiplication by a cocycle of degree zero, as a
  homomorphism of differential graded modules out of the regular module.

## Main results

* `DifferentialGradedModule.hom_ext_toFun_one`: a homomorphism out of the regular module is
  determined by its value at the unit.
* `DifferentialGradedModule.exists_eq_sum_comp_directSumInj`: a homomorphism from the regular
  module into a direct sum of differential graded modules is a finite sum of homomorphisms into
  the summands, composed with the coprojections.
* `DifferentialGradedModule.isCompactObject_q_regularModule`: the image of the regular module in
  `D(A, d)` is a compact object.

## References

* [Stacks Project, Tag 07LS](https://stacks.math.columbia.edu/tag/07LS)
* [Stacks Project, Tag 09QI](https://stacks.math.columbia.edu/tag/09QI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u v

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

section Regular

variable {M : DifferentialGradedModule.{u, v, v} A}

/-- The homomorphism `A ⟶ M`, `a ↦ x a`, for a cocycle `x` of degree zero. -/
def rightMulHom (x : M.M) (hx : x ∈ M.grading 0) (hdx : M.d x = 0) : regularModule A ⟶ M where
  toFun :=
    { toFun := fun a ↦ MulOpposite.op a • x
      map_add' := fun a b ↦ by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun r a ↦ by
        change MulOpposite.op (r • a) • x = r • (MulOpposite.op a • x)
        rw [MulOpposite.op_smul, smul_assoc] }
  map_smul b a := by
    have h : (MulOpposite.op a • b : A.A) = b * a := by
      simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    change MulOpposite.op (MulOpposite.op a • b : A.A) • x
      = MulOpposite.op a • (MulOpposite.op b • x)
    rw [h, MulOpposite.op_mul, mul_smul]
  map_grading n b hb := by
    have hb' : b ∈ A.grading n := hb
    change MulOpposite.op b • x ∈ M.grading n
    simpa only [zero_add] using M.smul_mem 0 n x b hx hb'
  map_d := LinearMap.ext fun b ↦ by
    change MulOpposite.op (A.d b) • x = M.d (MulOpposite.op b • x)
    rw [M.leibniz_apply 0 x hx b, hdx, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul]

/-- Right multiplication acts by right multiplication. -/
@[simp] theorem rightMulHom_toFun_apply (x : M.M) (hx : x ∈ M.grading 0) (hdx : M.d x = 0)
    (a : A.A) : (rightMulHom x hx hdx).toFun a = MulOpposite.op a • x :=
  rfl

/-- Right multiplication by `x` sends the unit to `x`. -/
@[simp] theorem rightMulHom_toFun_one (x : M.M) (hx : x ∈ M.grading 0) (hdx : M.d x = 0) :
    (rightMulHom x hx hdx).toFun (1 : A.A) = x := by
  rw [rightMulHom_toFun_apply, MulOpposite.op_one, one_smul]

/-- A homomorphism out of the regular module is right multiplication by its value at the
unit. -/
theorem toFun_eq_op_smul_toFun_one (f : regularModule A ⟶ M) (a : A.A) :
    f.toFun a = MulOpposite.op a • f.toFun (1 : A.A) := by
  simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] using
    f.map_smul (1 : A.A) a

/-- Two homomorphisms out of the regular module agreeing at the unit are equal. -/
theorem hom_ext_toFun_one {f g : regularModule A ⟶ M}
    (h : f.toFun (1 : A.A) = g.toFun (1 : A.A)) : f = g :=
  Hom.ext (LinearMap.ext fun a ↦ by
    rw [toFun_eq_op_smul_toFun_one f a, toFun_eq_op_smul_toFun_one g a, h])

/-- The value at the unit of a homomorphism out of the regular module is homogeneous of degree
zero. -/
theorem toFun_one_mem_grading (f : regularModule A ⟶ M) : f.toFun (1 : A.A) ∈ M.grading 0 :=
  f.map_grading 0 (1 : A.A) (SetLike.one_mem_graded A.grading)

/-- The value at the unit of a homomorphism out of the regular module is a cocycle. -/
theorem d_toFun_one (f : regularModule A ⟶ M) : M.d (f.toFun (1 : A.A)) = 0 := by
  have h : f.toFun (A.d (1 : A.A)) = M.d (f.toFun (1 : A.A)) :=
    LinearMap.congr_fun f.map_d (1 : A.A)
  rw [← h, A.d_one, map_zero]

/-- The evaluation at `1` of homomorphisms from the regular module. -/
def evalAtOne (M : DifferentialGradedModule.{u, v, v} A) : (regularModule A ⟶ M) →+ M.M where
  toFun f := f.toFun (1 : A.A)
  map_zero' := by rw [Hom.hom_zero_toFun, LinearMap.zero_apply]
  map_add' f g := by rw [Hom.hom_add_toFun, LinearMap.add_apply]

/-- The value at the unit of a finite sum of homomorphisms out of the regular module. -/
theorem toFun_one_sum {ι : Type*} (s : Finset ι) (f : ι → (regularModule A ⟶ M)) :
    (∑ i ∈ s, f i).toFun (1 : A.A) = ∑ i ∈ s, (f i).toFun (1 : A.A) :=
  map_sum (evalAtOne M) f s

end Regular

section DirectSum

variable {ι : Type v} [DecidableEq ι] (N : ι → DifferentialGradedModule.{u, v, v} A)

/-- A homomorphism from the regular module to a direct sum is a finite sum of homomorphisms to the
summands. -/
theorem exists_eq_sum_comp_directSumInj (g : regularModule A ⟶ directSumObj N) :
    ∃ (s : Finset ι) (h : ∀ i, regularModule A ⟶ N i),
      g = ∑ i ∈ s, h i ≫ directSumInj N i := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : ⨁ i, (N i).M, g.toFun (1 : A.A) = v := ⟨_, rfl⟩
  have hmem : ∀ i, v i ∈ (N i).grading 0 := hv ▸ toFun_one_mem_grading g
  have hd : ∀ i, (N i).d (v i) = 0 := by
    intro i
    have h0 : (directSumObj N).d (g.toFun (1 : A.A)) = 0 := d_toFun_one g
    rw [hv] at h0
    exact (directSumObj_d_apply N v i).symm.trans (congrArg (fun x : ⨁ i, (N i).M ↦ x i) h0)
  refine ⟨DFinsupp.support v, fun i ↦ rightMulHom (v i) (hmem i) (hd i), hom_ext_toFun_one ?_⟩
  rw [toFun_one_sum, hv]
  refine (DirectSum.sum_support_of v).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Hom.comp_toFun_apply, rightMulHom_toFun_one, directSumInj_toFun_apply]

end DirectSum

section Compact

/-- The functor from differential graded modules to `D(A, d)`. -/
private abbrev toDerived (A : DifferentialGradedAlgebra.{u, u} R) :
    DifferentialGradedModule A ⥤ derivedCategory A :=
  toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q

variable (A : DifferentialGradedAlgebra.{u, u} R) {ι : Type u} [DecidableEq ι]
  (N : ι → DifferentialGradedModule.{u, u, u} A)

/-- The direct sum `⨁ᵢ Nᵢ` is a direct sum in `D(A, d)`. -/
private def isColimitCofanDerived :
    IsColimit (Cofan.mk ((toDerived A).obj (directSumObj N))
      fun i ↦ (toDerived A).map (directSumInj N i)) :=
  isColimitCofanMkObjOfIsColimit (toDerived A) N (directSumInj N) (isColimitDirectSumObj N)

/-- The map `⨁ᵢ Hom(A, Nᵢ) → Hom(A, ⨁ᵢ Nᵢ)` in `D(A, d)` is surjective. -/
private theorem surjective_cofanMap_directSumInj :
    Function.Surjective (cofanMap ((toDerived A).obj (regularModule A))
      fun i ↦ (toDerived A).map (directSumInj N i)) := by
  classical
  intro Ψ
  obtain ⟨ψ, hψ⟩ := (quasiIsomorphismsQ_map_bijective_regularModule A
    ((toHomotopyCategory A).obj (directSumObj N))).2 Ψ
  obtain ⟨g, rfl⟩ : ∃ g : regularModule A ⟶ directSumObj N,
      (toHomotopyCategory A).map g = ψ := by
    induction ψ using Quot.inductionOn with
    | _ g => exact ⟨g, rfl⟩
  obtain ⟨s, h, hsum⟩ := exists_eq_sum_comp_directSumInj N g
  refine ⟨∑ i ∈ s, DirectSum.of _ i ((toDerived A).map (h i)), ?_⟩
  rw [map_sum]
  simp only [cofanMap_of, ← Functor.map_comp]
  rw [← Functor.map_sum, ← hsum]
  exact hψ

/-- The map `⨁ᵢ Hom(A, Nᵢ) → Hom(A, ⨁ᵢ Nᵢ)` in `D(A, d)` is bijective. -/
private theorem bijective_cofanMap_directSumInj :
    Function.Bijective (cofanMap ((toDerived A).obj (regularModule A))
      fun i ↦ (toDerived A).map (directSumInj N i)) :=
  ⟨injective_cofanMap _ _ (isColimitCofanDerived A N),
    surjective_cofanMap_directSumInj A N⟩

/-- The map `⨁ᵢ Hom(A, Fᵢ) → Hom(A, ∐ᵢ Fᵢ)` is bijective if `Fᵢ` is the image of `Nᵢ`. -/
private theorem bijective_cofanMap_sigmaι_of_iso (F : ι → derivedCategory A) [HasCoproduct F]
    (e : ∀ i, (toDerived A).obj (N i) ≅ F i) :
    Function.Bijective
      (cofanMap ((toDerived A).obj (regularModule A)) (Limits.Sigma.ι F)) :=
  bijective_cofanMap_of_iso _ (fun i ↦ (toDerived A).map (directSumInj N i))
    (Limits.Sigma.ι F) e
    ((isColimitCofanDerived A N).coconePointsIsoOfNatIso (coproductIsCoproduct F)
      (Discrete.natIso fun i ↦ e i.as))
    (fun i ↦ (isColimitCofanDerived A N).comp_coconePointsIsoOfNatIso_hom
      (coproductIsCoproduct F) (Discrete.natIso fun i ↦ e i.as) ⟨i⟩)
    (bijective_cofanMap_directSumInj A N)

/-- The regular module is a compact object of `D(A, d)`. -/
instance isCompactObject_q_regularModule :
    IsCompactObject.{u}
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A)) where
  bijective_toAddMonoid_rightComp_sigmaι F :=
    bijective_cofanMap_sigmaι_of_iso A
      (fun i ↦ ((quasiIsomorphisms A).Q.objPreimage (F i)).as) F
      (fun i ↦ (quasiIsomorphisms A).Q.objObjPreimageIso (F i))

end Compact

end DifferentialGradedModule

end
