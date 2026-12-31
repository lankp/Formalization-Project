/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; homogeneous elements are compared
through their maps; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryComp
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryHomotopyCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHom
public import Preliminaries.Tags.StacksAttribute

/-!
# The internal hom functor of a bimodule

For a differential graded `(A, B)`-bimodule `N`, the internal hom `P ↦ Hom^•_B(N, P)` is a functor
of differential graded categories from right differential graded `B`-modules to right differential
graded `A`-modules. It induces functors on the categories of differential graded modules and on
their homotopy categories.

## Main definitions

* `DifferentialGradedModule.homDGFunctor`: the internal hom functor of DG categories
* `DifferentialGradedModule.homModuleFunctor`: the functor on differential graded modules
* `DifferentialGradedModule.homHomotopyCategoryFunctor`: the functor on homotopy categories

## References

* [Stacks Project, Tag 0FQQ](https://stacks.math.columbia.edu/tag/0FQQ)
-/

@[expose] public section

open CategoryTheory

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R]
variable (A B : DifferentialGradedAlgebra R)
variable (N : DifferentialGradedModule B)
variable (L : BimoduleStructure A B N)

/-- A presentation of the internal hom `Hom^•_B(N, P)` as a right differential graded
`A`-module. -/
noncomputable def homModulePresentation (P : DifferentialGradedModule B) :
    HomModuleData A B N P L :=
  (shiftHomModuleIso A B N P L 0).choose

/-- Postcomposition with a degree-`n` homogeneous map `X → Y`, as an `R`-linear map from
degree-`p` to degree-`n + p` homogeneous maps out of `N`. -/
def homogeneousMapPostcompₗ {X Y : DifferentialGradedModule B} {n : ℤ} (p : ℤ)
    (f : HomogeneousMap B X Y n) :
    HomogeneousMap B N X p →ₗ[R] HomogeneousMap B N Y (n + p) where
  toFun g := homogeneousMapComp B (rfl : n + p = n + p) f g
  map_add' g h := by
    apply Subtype.ext
    ext x
    simp [homogeneousMapComp]
  map_smul' r g := by
    apply Subtype.ext
    ext x
    simp [homogeneousMapComp]

/-- Postcomposition with a degree-`n` homogeneous map, on the degree-`p` piece of a presentation
of the internal hom. -/
noncomputable def homPostcompComponent {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n p : ℤ) (f : HomogeneousMap B X Y n) : HX.module.grading p →ₗ[R] HY.module.M :=
  (HY.module.grading (n + p)).subtype.comp
    ((HY.homogeneousEquiv (n + p)).symm.toLinearMap.comp
      ((homogeneousMapPostcompₗ B N p f).comp (HX.homogeneousEquiv p).toLinearMap))

/-- Postcomposition with a degree-`n` homogeneous map `X → Y`, as an `R`-linear map between
presentations of the internal homs out of `N`. -/
noncomputable def homPostcomp {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n : ℤ) (f : HomogeneousMap B X Y n) : HX.module.M →ₗ[R] HY.module.M :=
  (DirectSum.toModule R ℤ HY.module.M fun p ↦
    homPostcompComponent A B N L HX HY n p f).comp
    (DirectSum.decomposeLinearEquiv HX.module.grading).toLinearMap

private theorem homPostcomp_apply {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n p : ℤ) (f : HomogeneousMap B X Y n) (g : HX.module.grading p) :
    homPostcomp A B N L HX HY n f (g : HX.module.M) =
      ((HY.homogeneousEquiv (n + p)).symm
        (homogeneousMapComp B (rfl : n + p = n + p) f (HX.homogeneousEquiv p g)) :
          HY.module.M) := by
  change (DirectSum.toModule R ℤ HY.module.M
    (fun i ↦ homPostcompComponent A B N L HX HY n i f))
    ((DirectSum.decomposeLinearEquiv HX.module.grading) (g : HX.module.M)) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe]
  exact DirectSum.toModule_lof ..

/-- Postcomposition with a degree-`n` homogeneous map raises degrees by `n`. -/
private theorem homPostcomp_mem {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n p : ℤ) (f : HomogeneousMap B X Y n) {x : HX.module.M}
    (hx : x ∈ HX.module.grading p) :
    homPostcomp A B N L HX HY n f x ∈ HY.module.grading (p + n) := by
  rw [homPostcomp_apply A B N L HX HY n p f ⟨x, hx⟩]
  simpa only [add_comm p n] using
    ((HY.homogeneousEquiv (n + p)).symm
      (homogeneousMapComp B rfl f (HX.homogeneousEquiv p ⟨x, hx⟩))).property

/-- Postcomposition commutes with the right action of a homogeneous element of `A`. -/
private theorem homPostcomp_op_smul {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n p m : ℤ) (f : HomogeneousMap B X Y n)
    (g : HX.module.grading p) (a : A.grading m) :
    homPostcomp A B N L HX HY n f (MulOpposite.op (a : A.A) • (g : HX.module.M)) =
      MulOpposite.op (a : A.A) • homPostcomp A B N L HX HY n f (g : HX.module.M) := by
  let z := (HY.homogeneousEquiv (n + p)).symm (homogeneousMapComp B rfl f (HX.homogeneousEquiv p g))
  rw [homPostcomp_apply A B N L HX HY n p f g]
  refine (homPostcomp_apply A B N L HX HY n (p + m) f
    ⟨_, HX.module.smul_mem p m _ _ g.2 a.2⟩).trans ?_
  refine HY.coe_eq_of_homogeneousEquiv (add_assoc n p m).symm _
    ⟨_, HY.module.smul_mem (n + p) m z _ z.2 a.2⟩ fun q x ↦ ?_
  rw [LinearEquiv.apply_symm_apply, HY.map_smul (n + p) m q z a x, LinearEquiv.apply_symm_apply]
  exact congrArg f.1 (HX.map_smul p m q g a x)

/-- Postcomposition is linear for the right action of `A`. -/
private theorem homPostcomp_smul {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n : ℤ) (f : HomogeneousMap B X Y n) (a : A.A) (x : HX.module.M) :
    homPostcomp A B N L HX HY n f (MulOpposite.op a • x) =
      MulOpposite.op a • homPostcomp A B N L HX HY n f x := by
  induction x using DirectSum.Decomposition.inductionOn HX.module.grading with
  | zero => simp
  | @homogeneous p g =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | @homogeneous m a => exact homPostcomp_op_smul A B N L HX HY n p m f g a
    | add a b ha hb =>
      simpa only [map_add, add_smul, MulOpposite.op_add] using congrArg₂ (· + ·) ha hb
  | add x y hx hy =>
    simpa only [map_add, smul_add] using congrArg₂ (· + ·) hx hy

/-- Postcomposition with a degree-`n` homogeneous map `X → Y`, as a degree-`n` homogeneous map
between presentations of the internal homs out of `N`. -/
noncomputable def homPostcompHomogeneousMap {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n : ℤ) (f : HomogeneousMap B X Y n) :
    HomogeneousMap A HX.module HY.module n :=
  ⟨homPostcomp A B N L HX HY n f,
    fun p x hx ↦ by exact homPostcomp_mem A B N L HX HY n p f hx,
    by exact homPostcomp_smul A B N L HX HY n f⟩

/-- On a homogeneous element `g` of degree `p`, `homPostcompHomogeneousMap` composes the
homogeneous map corresponding to `g` with `f`. -/
theorem homPostcompHomogeneousMap_apply {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n p : ℤ) (f : HomogeneousMap B X Y n) (g : HX.module.grading p) :
    (homPostcompHomogeneousMap A B N L HX HY n f).1 (g : HX.module.M) =
      ((HY.homogeneousEquiv (n + p)).symm
        (homogeneousMapComp B (rfl : n + p = n + p) f (HX.homogeneousEquiv p g)) :
          HY.module.M) :=
  homPostcomp_apply A B N L HX HY n p f g

/-- Postcomposition is compatible with the differentials. -/
private theorem homPostcompHomogeneousMap_d {X Y : DifferentialGradedModule B}
    (HX : HomModuleData A B N X L) (HY : HomModuleData A B N Y L)
    (n : ℤ) (f : HomogeneousMap B X Y n) :
    homPostcompHomogeneousMap A B N L HX HY (n + 1) (homogeneousMapDifferential B f) =
      homogeneousMapDifferential A (homPostcompHomogeneousMap A B N L HX HY n f) := by
  refine homogeneousMap_ext fun p x ↦ ?_
  let g := HX.homogeneousEquiv p x
  have hx : HX.module.d x = HX.module.gradedDifferential p x := rfl
  rw [homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, homPostcompHomogeneousMap_apply,
    homPostcompHomogeneousMap_apply, HomModuleData.d_homogeneousEquiv_symm, hx,
    homPostcompHomogeneousMap_apply, HX.map_d,
    HomModuleData.coe_homogeneousEquiv_symm_congr HY (show n + 1 + p = n + p + 1 by lia) _
      (homogeneousMapComp B (by lia) (homogeneousMapDifferential B f) g) rfl,
    HomModuleData.coe_homogeneousEquiv_symm_congr HY (show n + (p + 1) = n + p + 1 by lia) _
      (homogeneousMapComp B (by lia) f (homogeneousMapDifferential B g)) rfl,
    show homogeneousMapDifferential B (homogeneousMapComp B rfl f g) = _ from
      (dgCategory B).leibniz (rfl : n + p = n + p) f g, map_add, map_smul]
  exact (add_sub_cancel_right _ _).symm

/-- The internal hom functor `P ↦ Hom^•_B(N, P)` of differential graded categories. -/
@[stacks 0FQQ "the DG functor"]
noncomputable def homDGFunctor : DGCategory.DGFunctor (dgCategory B) (dgCategory A) where
  obj P := (homModulePresentation A B N L P).module
  map {X Y n} f := homPostcompHomogeneousMap A B N L (homModulePresentation A B N L X)
    (homModulePresentation A B N L Y) n f
  map_add f g := homogeneousMap_ext fun p x ↦
    (homPostcompHomogeneousMap_apply A B N L _ _ _ p _ x).trans <|
      (congrArg Subtype.val (map_add ((homModulePresentation A B N L _).homogeneousEquiv _).symm
        (homogeneousMapComp B rfl f _) (homogeneousMapComp B rfl g _))).trans
      (congrArg₂ (· + ·) (homPostcompHomogeneousMap_apply A B N L _ _ _ p f x)
        (homPostcompHomogeneousMap_apply A B N L _ _ _ p g x)).symm
  map_smul r f := homogeneousMap_ext fun p x ↦
    (homPostcompHomogeneousMap_apply A B N L _ _ _ p _ x).trans <|
      (congrArg Subtype.val (map_smul ((homModulePresentation A B N L _).homogeneousEquiv _).symm
        r (homogeneousMapComp B rfl f _))).trans
      (congrArg (r • ·) (homPostcompHomogeneousMap_apply A B N L _ _ _ p f x)).symm
  map_d f := by exact homPostcompHomogeneousMap_d A B N L _ _ _ f
  map_comp h g f := by
    refine homogeneousMap_ext fun p x ↦ ?_
    refine (homPostcompHomogeneousMap_apply A B N L _ _ _ p _ x).trans ?_
    refine .trans ?_ (congrArg
      (homPostcompHomogeneousMap A B N L (homModulePresentation A B N L _)
        (homModulePresentation A B N L _) _ g).1
      (homPostcompHomogeneousMap_apply A B N L _ _ _ p f x)).symm
    refine .trans ?_ (homPostcompHomogeneousMap_apply A B N L _ _ _ _ g _).symm
    rw [LinearEquiv.apply_symm_apply]
    exact HomModuleData.coe_homogeneousEquiv_symm_congr _ (by lia) _ _ rfl
  map_id X := by
    refine homogeneousMap_ext fun p x ↦ ?_
    refine (homPostcompHomogeneousMap_apply A B N L _ _ _ p _ x).trans ?_
    exact HomModuleData.coe_eq_of_homogeneousEquiv _ (zero_add p) _ x fun q y ↦ by
      rw [LinearEquiv.apply_symm_apply]; rfl

/-- The internal hom functor on differential graded modules. -/
@[stacks 0FQQ "the functor on DG modules",
  stacks 09LG "the induced functor `Mod_(B,d) → Mod_(A,d)`"]
noncomputable def homModuleFunctor :
    DifferentialGradedModule B ⥤ DifferentialGradedModule A :=
  (dgCategoryCompEquivalence B).1.inverse ⋙
    (homDGFunctor A B N L).onComp ⋙ (dgCategoryCompEquivalence A).1.functor

/-- The internal hom functor `K(B, d) ⥤ K(A, d)`. -/
@[stacks 0FQQ "the functor on homotopy categories"]
noncomputable def homHomotopyCategoryFunctor :
    HomotopyCategory B ⥤ HomotopyCategory A :=
  (homotopyCategoryEquivalence B).functor ⋙
    (homDGFunctor A B N L).onK ⋙ (homotopyCategoryEquivalence A).inverse

end DifferentialGradedModule
