/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorAlgebraPullbackIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators

/-!
# The inverse image of the exterior algebra of a sheaf of modules

## Main definitions

* `DCAG.PullbackExteriorAlgebra.comparisonGradedAlgebra`: the inverse image `f^* A` of a sheaf of
  graded algebras.
* `DCAG.PullbackExteriorAlgebra.pullbackGenerator`: the morphism `f^* M ⟶ f^* A_1` of a morphism `M
  ⟶ A_1`.
* `DCAG.PullbackExteriorAlgebra.comparisonUnitalHom`: the homomorphism `f^* A ⟶ B` that `κ : f^* M ⟶
  B_1` gives.
* `DCAG.PullbackExteriorAlgebra.descUnitalHom`: the homomorphism `B ⟶ f^* A` for an exterior algebra
  `B` of `f^* M`.
* `DCAG.PullbackExteriorAlgebra.pieceIso`: the isomorphism `f^* A_n ≅ B_n` for exterior algebras `A`
  of `M` and `B` of `f^* M`.
* `DCAG.PullbackExteriorAlgebra.sheafIso`: the isomorphism of `f^*` of the direct sum of the `A_n`
  with that of the `B_n`.
* `DCAG.PullbackExteriorAlgebra.exteriorAlgebraPullbackIso`: the inverse image of the exterior
  algebra of `M` is the exterior algebra of `f^* M`.

## Main results

* `DCAG.PullbackExteriorAlgebra.squareZero_pullbackGenerator`: if the squares of the sections of `M`
  are zero in `A`, then so are those of `f^* M` in `f^* A`.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace PresheafOfModules
open DCAG.PullbackTensorCoherence SheafOfModules.GradedAlgebra

open scoped TensorProduct

universe u

namespace DCAG.PullbackExteriorAlgebra

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y))

/-- The multiplication `f^* A_i ⊗ f^* A_j ⟶ f^* A_{i+j}`. -/
noncomputable def comparisonMul (i j : ℤ) :
    (pullbackFunctor f).obj (A.piece i) ⊗ (pullbackFunctor f).obj (A.piece j) ⟶
      (pullbackFunctor f).obj (A.piece (i + j)) :=
  letI := pullbackComparisonMonoidal f
  DCAG.MonoidalGraded.mapMul (F := pullbackFunctor f) (X := A.piece i) (Y := A.piece j)
    (Z := A.piece (i + j)) (mulHom A i j)

/-- The unit `𝒪_X ⟶ f^* A_0`. -/
noncomputable def comparisonOne : 𝟙_ (SheafOfModules.{u} (structureRingSheaf X)) ⟶
    (pullbackFunctor f).obj (A.piece 0) :=
  letI := pullbackComparisonMonoidal f
  DCAG.MonoidalGraded.mapOne (F := pullbackFunctor f) (X := A.piece 0) (oneHom A)

/-- The multiplication of `f^* A` is the inverse image of that of `A` after `f^* A_i ⊗ f^* A_j ≅
f^*(A_i ⊗ A_j)`. -/
theorem comparisonMul_eq (i j : ℤ) :
    comparisonMul f A i j =
      inv (pullbackTensorComparison f (A.piece i) (A.piece j)) ≫
        (pullbackFunctor f).map (mulHom A i j) :=
  rfl

/-- The unit of `f^* A` is the inverse image of that of `A` after `𝒪_X ≅ f^* 𝒪_Y`. -/
theorem comparisonOne_eq :
    comparisonOne f A =
      inv (pullbackUnitComparison f) ≫ (pullbackFunctor f).map (oneMorphism A) :=
  rfl

/-- The product of `f^* x` and `f^* y` is `f^*(x y)`. -/
theorem comparisonMul_tmul_pullbackUnit (i j : ℤ) (U : (Opens Y.carrier)ᵒᵖ)
    (x : (A.piece i).val.obj U) (y : (A.piece j).val.obj U) :
    (comparisonMul f A i j).val.app ((opensMap f).op.obj U)
        (tmul X ((pullbackFunctor f).obj (A.piece i)) ((pullbackFunctor f).obj (A.piece j))
          ((opensMap f).op.obj U) (pullbackUnit f (A.piece i) U x)
          (pullbackUnit f (A.piece j) U y)) =
      pullbackUnit f (A.piece (i + j)) U ((A.mul i j).app U x y) := by
  rw [comparisonMul_eq, SheafOfModules.comp_val_app_apply,
    ← pullbackTensorComparison_pullbackUnit, inv_val_app_apply, pullbackUnit_naturality,
    mulHom_tmul]

/-- The unit of `f^* A` is the inverse image of that of `A`, on sections. -/
theorem comparisonOne_val_app_oneSec (U : (Opens Y.carrier)ᵒᵖ) :
    (comparisonOne f A).val.app ((opensMap f).op.obj U)
        (oneSec X ((opensMap f).op.obj U)) =
      pullbackUnit f (A.piece 0) U (A.one.eval U) := by
  rw [comparisonOne_eq, SheafOfModules.comp_val_app_apply, ← pullbackUnitComparison_oneSec,
    inv_val_app_apply, pullbackUnit_naturality]
  exact congrArg (pullbackUnit f (A.piece 0) U) (oneMorphism_val_app_oneSec A U)

/-- The multiplication of `f^* A` is associative. -/
theorem comparisonMul_assoc (i j k : ℤ) :
    comparisonMul f A i j ▷ (pullbackFunctor f).obj (A.piece k) ≫ comparisonMul f A (i + j) k =
      (α_ ((pullbackFunctor f).obj (A.piece i)) ((pullbackFunctor f).obj (A.piece j))
            ((pullbackFunctor f).obj (A.piece k))).hom ≫
        (pullbackFunctor f).obj (A.piece i) ◁ comparisonMul f A j k ≫
          comparisonMul f A i (j + k) ≫
            eqToHom (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n))
              (add_assoc i j k).symm) := by
  let _ := pullbackComparisonMonoidal f
  refine (DCAG.MonoidalGraded.mapMul_assoc (pullbackFunctor f) (mulHom A i j)
    (mulHom A j k) (mulHom A (i + j) k)
    (mulHom A i (j + k) ≫ eqToHom (congrArg A.piece (add_assoc i j k).symm))
    (mulHom_assoc A i j k)).trans ?_
  refine congrArg (fun ϑ ↦ (α_ ((pullbackFunctor f).obj (A.piece i))
      ((pullbackFunctor f).obj (A.piece j)) ((pullbackFunctor f).obj (A.piece k))).hom ≫
    (pullbackFunctor f).obj (A.piece i) ◁ comparisonMul f A j k ≫ ϑ) ?_
  exact (DCAG.MonoidalGraded.mapMul_comp (pullbackFunctor f) (mulHom A i (j + k))
    (eqToHom (congrArg A.piece (add_assoc i j k).symm))).trans
    (congrArg (fun ϑ ↦ comparisonMul f A i (j + k) ≫ ϑ)
      (eqToHom_map (pullbackFunctor f) (congrArg A.piece (add_assoc i j k).symm)))

/-- The unit of `f^* A` is a left unit. -/
theorem comparisonOne_mul (i : ℤ) :
    comparisonOne f A ▷ (pullbackFunctor f).obj (A.piece i) ≫ comparisonMul f A 0 i =
      (λ_ ((pullbackFunctor f).obj (A.piece i))).hom ≫
        eqToHom (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (zero_add i).symm) := by
  let _ := pullbackComparisonMonoidal f
  refine (DCAG.MonoidalGraded.mapOne_mul (pullbackFunctor f) (oneMorphism A) (mulHom A 0 i)
    (eqToHom (congrArg A.piece (zero_add i).symm)) (oneMorphism_mulHom A i)).trans ?_
  rw [eqToHom_map]

/-- The unit of `f^* A` is a right unit. -/
theorem comparisonMul_one (i : ℤ) :
    (pullbackFunctor f).obj (A.piece i) ◁ comparisonOne f A ≫ comparisonMul f A i 0 =
      (ρ_ ((pullbackFunctor f).obj (A.piece i))).hom ≫
        eqToHom (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_zero i).symm) := by
  let _ := pullbackComparisonMonoidal f
  refine (DCAG.MonoidalGraded.mapMul_one (pullbackFunctor f) (oneMorphism A) (mulHom A i 0)
    (eqToHom (congrArg A.piece (add_zero i).symm)) (mulHom_oneMorphism A i)).trans ?_
  rw [eqToHom_map]

/-- The inverse image `f^* A` of a sheaf of graded algebras. -/
noncomputable def comparisonGradedAlgebra :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X) :=
  ofMorphismData (Osharp := X.sheaf)
    (structureSheafRing X).property
    (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (comparisonMul f A) (comparisonOne f A)
    (comparisonMul_assoc f A) (comparisonOne_mul f A) (comparisonMul_one f A)

/-- The product of two sections of `f^* A`. -/
theorem comparisonGradedAlgebra_mul_app (i j : ℤ) (W : (Opens X.carrier)ᵒᵖ)
    (x : ((pullbackFunctor f).obj (A.piece i)).val.obj W)
    (y : ((pullbackFunctor f).obj (A.piece j)).val.obj W) :
    ((comparisonGradedAlgebra f A).mul i j).app W x y =
      (comparisonMul f A i j).val.app W
        (tmul X ((pullbackFunctor f).obj (A.piece i)) ((pullbackFunctor f).obj (A.piece j))
          W x y) :=
  rfl

/-- The unit of `f^* A` as a section. -/
theorem comparisonGradedAlgebra_one_eval (W : (Opens X.carrier)ᵒᵖ) :
    (comparisonGradedAlgebra f A).one.eval W = (comparisonOne f A).val.app W (oneSec X W) :=
  rfl

/-- The product of inverse images of sections in `f^* A`. -/
theorem comparisonGradedAlgebra_mul_pullbackUnit (i j : ℤ) (U : (Opens Y.carrier)ᵒᵖ)
    (x : (A.piece i).val.obj U) (y : (A.piece j).val.obj U) :
    ((comparisonGradedAlgebra f A).mul i j).app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece i) U x) (pullbackUnit f (A.piece j) U y) =
      pullbackUnit f (A.piece (i + j)) U ((A.mul i j).app U x y) :=
  (comparisonGradedAlgebra_mul_app f A i j _ _ _).trans
    (comparisonMul_tmul_pullbackUnit f A i j U x y)

/-- The unit of `f^* A` over an inverse image of an open set. -/
theorem comparisonGradedAlgebra_one_eval_pullbackUnit (U : (Opens Y.carrier)ᵒᵖ) :
    (comparisonGradedAlgebra f A).one.eval ((opensMap f).op.obj U) =
      pullbackUnit f (A.piece 0) U (A.one.eval U) :=
  comparisonOne_val_app_oneSec f A U

/-! ### The unit of `f^* ⊣ f_*` as a homomorphism of sheaves of graded algebras -/

/-- The homomorphism `A ⟶ f_* f^* A` of sheaves of graded algebras. -/
noncomputable def pullbackUnitalHom :
    UnitalHom A (pushforwardRingedSpace f (comparisonGradedAlgebra f A)) where
  app n := (pullbackAdjunction f).unit.app (A.piece n)
  map_mul i j U x y := (comparisonGradedAlgebra_mul_pullbackUnit f A i j U x y).symm
  map_one U := (comparisonGradedAlgebra_one_eval_pullbackUnit f A U).symm

/-- The homomorphism `pullbackUnitalHom` in degree `n`. -/
@[simp] theorem pullbackUnitalHom_app (n : ℤ) :
    (pullbackUnitalHom f A).app n = (pullbackAdjunction f).unit.app (A.piece n) :=
  rfl

/-- The direct image of a homomorphism of sheaves of graded algebras. -/
noncomputable def pushforwardUnitalHom
    {B D : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)} (g : UnitalHom B D) :
    UnitalHom (pushforwardRingedSpace f B) (pushforwardRingedSpace f D) where
  app n := (pushforwardFunctor f).map (g.app n)
  map_mul i j U x y := g.map_mul i j ((opensMap f).op.obj U) x y
  map_one U := g.map_one ((opensMap f).op.obj U)

/-- The homomorphism `pushforwardUnitalHom` in degree `n`. -/
@[simp] theorem pushforwardUnitalHom_app
    {B D : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)} (g : UnitalHom B D)
    (n : ℤ) :
    (pushforwardUnitalHom f g).app n = (pushforwardFunctor f).map (g.app n) :=
  rfl

/-! ### Square-zero-ness of a pulled-back degree-one generator -/

section SquareZero

open DCAG.SheafOfModules DCAG.PullbackUnitGenerators

variable {M : SheafOfModules.{u} (structureRingSheaf Y)} (ι : M ⟶ A.piece 1)

/-- The morphism `f^* M ⟶ f^* A_1` of a morphism `M ⟶ A_1`. -/
noncomputable def pullbackGenerator :
    (pullbackFunctor f).obj M ⟶ (comparisonGradedAlgebra f A).piece 1 :=
  (pullbackFunctor f).map ι

/-- The bilinear map `(x, y) ↦ ι(x) ι(y)` on `f^* M` with values in `f^* A_2`. -/
noncomputable def genBilinear : SheafOfModules.BilinearMap ((pullbackFunctor f).obj M)
    ((pullbackFunctor f).obj M) ((comparisonGradedAlgebra f A).piece (1 + 1)) :=
  (((comparisonGradedAlgebra f A).mul 1 1).compLeft (pullbackGenerator f A ι).val).compRight
    (pullbackGenerator f A ι).val

/-- The map `genBilinear` on sections. -/
@[simp] theorem genBilinear_app (W : (Opens X.carrier)ᵒᵖ)
    (x y : ((pullbackFunctor f).obj M).val.obj W) :
    (genBilinear f A ι).app W x y =
      ((comparisonGradedAlgebra f A).mul 1 1).app W
        ((pullbackGenerator f A ι).val.app W x) ((pullbackGenerator f A ι).val.app W y) :=
  rfl

variable {W W' : (Opens X.carrier)ᵒᵖ}

/-- The map `genBilinear` on inverse images of sections. -/
theorem genBilinear_pullbackUnit (V : (Opens Y.carrier)ᵒᵖ) (t t' : M.val.obj V) :
    (genBilinear f A ι).app ((opensMap f).op.obj V) (pullbackUnit f M V t)
        (pullbackUnit f M V t') =
      pullbackUnit f (A.piece (1 + 1)) V ((A.mul 1 1).app V (ι.val.app V t) (ι.val.app V t')) :=
  (congrArg₂ (fun a b ↦ ((comparisonGradedAlgebra f A).mul 1 1).app ((opensMap f).op.obj V) a b)
      (pullbackUnit_naturality f ι V t) (pullbackUnit_naturality f ι V t')).trans
    (comparisonGradedAlgebra_mul_pullbackUnit f A 1 1 V (ι.val.app V t) (ι.val.app V t'))

/-- The generators of the span of inverse images of sections are restrictions of such. -/
theorem mem_unitSections_of_mem_generators {x : ((pullbackFunctor f).obj M).val.obj W}
    (hx : x ∈ {z | ∃ (Z : (Opens X.carrier)ᵒᵖ) (g : Z ⟶ W)
      (w : ((pullbackFunctor f).obj M).val.obj Z),
      w ∈ unitSections f M Z ∧ ((pullbackFunctor f).obj M).val.map g w = z}) :
    x ∈ unitSections f M W := by
  obtain ⟨Z, g, w, hw, rfl⟩ := hx
  exact map_mem_unitSections f M g hw

variable (hι : SquareZero ι)

include hι

/-- The square of the inverse image of a section is zero. -/
theorem genBilinear_self_eq_zero_of_mem_unitSections
    {x : ((pullbackFunctor f).obj M).val.obj W} (hx : x ∈ unitSections f M W) :
    (genBilinear f A ι).app W x x = 0 := by
  obtain ⟨V, g, t, rfl⟩ := hx
  refine ((genBilinear f A ι).naturality g (pullbackUnitSection f M V t)
    (pullbackUnitSection f M V t)).symm.trans ?_
  refine (congrArg (((comparisonGradedAlgebra f A).piece (1 + 1)).val.map g) ?_).trans
    (map_zero _)
  refine (genBilinear_pullbackUnit f A ι V t t).trans ?_
  rw [hι V t]
  exact map_zero _

/-- Inverse images of sections anticommute. -/
theorem genBilinear_add_eq_zero_of_mem_unitSections
    {x y : ((pullbackFunctor f).obj M).val.obj W} (hx : x ∈ unitSections f M W)
    (hy : y ∈ unitSections f M W) :
    (genBilinear f A ι).app W x y + (genBilinear f A ι).app W y x = 0 := by
  have h := genBilinear_self_eq_zero_of_mem_unitSections f A ι hι
    (add_mem_unitSections f M hx hy)
  rw [DCAG.BilinearMap.map_add_left, map_add, map_add,
    genBilinear_self_eq_zero_of_mem_unitSections f A ι hι hx,
    genBilinear_self_eq_zero_of_mem_unitSections f A ι hι hy, zero_add, add_zero] at h
  exact h

/-- The elements of the span of inverse images of sections anticommute. -/
theorem genBilinear_add_eq_zero_of_mem_span {x y : ((pullbackFunctor f).obj M).val.obj W}
    (hx : x ∈ (spanSubmodule ((pullbackFunctor f).obj M) (unitSections f M)).obj W)
    (hy : y ∈ (spanSubmodule ((pullbackFunctor f).obj M) (unitSections f M)).obj W) :
    (genBilinear f A ι).app W x y + (genBilinear f A ι).app W y x = 0 := by
  refine Submodule.span_induction₂ (p := fun x y _ _ ↦
      (genBilinear f A ι).app W x y + (genBilinear f A ι).app W y x = 0)
    (fun x y hx hy ↦ genBilinear_add_eq_zero_of_mem_unitSections f A ι hι
      (mem_unitSections_of_mem_generators f hx) (mem_unitSections_of_mem_generators f hy))
    ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · intro y _
    rw [map_zero, AddMonoidHom.zero_apply, map_zero, add_zero]
  · intro x _
    rw [map_zero, map_zero, AddMonoidHom.zero_apply, add_zero]
  · intro x x' z _ _ _ h1 h2
    rw [DCAG.BilinearMap.map_add_left, map_add, add_add_add_comm, h1, h2, add_zero]
  · intro x y y' _ _ _ h1 h2
    rw [map_add, DCAG.BilinearMap.map_add_left, add_add_add_comm, h1, h2, add_zero]
  · intro r x y _ _ h
    rw [(genBilinear f A ι).map_smul_left, (genBilinear f A ι).map_smul_right, ← smul_add, h,
      smul_zero]
  · intro r x y _ _ h
    rw [(genBilinear f A ι).map_smul_right, (genBilinear f A ι).map_smul_left, ← smul_add, h,
      smul_zero]

/-- The squares of the elements of the span of inverse images of sections are zero. -/
theorem genBilinear_self_eq_zero_of_mem_span {x : ((pullbackFunctor f).obj M).val.obj W}
    (hx : x ∈ (spanSubmodule ((pullbackFunctor f).obj M) (unitSections f M)).obj W) :
    (genBilinear f A ι).app W x x = 0 := by
  refine Submodule.span_induction (p := fun x _ ↦ (genBilinear f A ι).app W x x = 0)
    ?_ ?_ ?_ ?_ hx
  · intro x hxm
    exact genBilinear_self_eq_zero_of_mem_unitSections f A ι hι
      (mem_unitSections_of_mem_generators f hxm)
  · exact map_zero ((genBilinear f A ι).app W 0)
  · intro x y hx' hy' h1 h2
    rw [DCAG.BilinearMap.map_add_left, map_add, map_add, h1, h2,
      zero_add, add_zero]
    exact genBilinear_add_eq_zero_of_mem_span f A ι hι hx' hy'
  · intro r x _ h
    rw [(genBilinear f A ι).map_smul_left, (genBilinear f A ι).map_smul_right, h, smul_zero,
      smul_zero]

/-- If the squares of the sections of `M` are zero in `A`, then so are those of `f^* M` in `f^* A`.
-/
theorem squareZero_pullbackGenerator : SquareZero (pullbackGenerator f A ι) := by
  intro W s
  refine ((comparisonGradedAlgebra f A).piece (1 + 1)).isSheaf.isSeparated W.unop
    (spanSieve ((pullbackFunctor f).obj M) (unitSections f M) s)
    (spanSieve_mem f M W s) _ 0 fun W' i hi ↦ ?_
  exact ((genBilinear f A ι).naturality i.op s s).trans
    ((genBilinear_self_eq_zero_of_mem_span f A ι hι hi).trans (map_zero _).symm)

end SquareZero

/-! ### The comparison morphism as a homomorphism of sheaves of graded algebras -/

section Comparison

variable {M : SheafOfModules.{u} (structureRingSheaf Y)} {ι : M ⟶ A.piece 1}
  {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}
  {κ : (pullbackFunctor f).obj M ⟶ B.piece 1}
  (hA : IsExteriorAlgebra A ι) (hκ : SquareZero κ)

/-- The morphism `f^* A_n ⟶ B_n` that `κ : f^* M ⟶ B_1` gives. -/
noncomputable def comparisonHom (n : ℤ) :
    (pullbackFunctor f).obj (A.piece n) ⟶ B.piece n :=
  pullbackComparison f hA hκ n

/-- Equal morphisms of modules have equal values. -/
private theorem congr_val_app {P Q : SheafOfModules.{u} (structureRingSheaf X)} {φ ψ : P ⟶ Q}
    (h : φ = ψ) (W : (Opens X.carrier)ᵒᵖ) (x : P.val.obj W) :
    φ.val.app W x = ψ.val.app W x := by
  rw [h]

/-- The morphism `comparisonHom` is multiplicative on inverse images of sections. -/
theorem comparisonHom_mul (i j : ℤ) (U : (Opens Y.carrier)ᵒᵖ) (x : (A.piece i).val.obj U)
    (y : (A.piece j).val.obj U) :
    (comparisonHom f A hA hκ (i + j)).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece (i + j)) U ((A.mul i j).app U x y)) =
      (B.mul i j).app ((opensMap f).op.obj U)
        ((comparisonHom f A hA hκ i).val.app ((opensMap f).op.obj U)
          (pullbackUnit f (A.piece i) U x))
        ((comparisonHom f A hA hκ j).val.app ((opensMap f).op.obj U)
          (pullbackUnit f (A.piece j) U y)) :=
  pullbackComparison_mul f hA hκ i j U x y

/-- The morphism `comparisonHom` sends the inverse image of `1` to `1`. -/
theorem comparisonHom_one (U : (Opens Y.carrier)ᵒᵖ) :
    (comparisonHom f A hA hκ 0).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece 0) U (A.one.eval U)) =
      B.one.eval ((opensMap f).op.obj U) :=
  pullbackComparison_one f hA hκ U

/-- The morphism `comparisonHom` in degree one is `κ` on inverse images of sections. -/
theorem comparisonHom_generator (U : (Opens Y.carrier)ᵒᵖ) (s : M.val.obj U) :
    (comparisonHom f A hA hκ 1).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece 1) U (ι.val.app U s)) =
      κ.val.app ((opensMap f).op.obj U) (pullbackUnit f M U s) :=
  pullbackComparison_generator f hA hκ U s

/-- The morphism `comparisonHom` on inverse images of sections is the homomorphism `A ⟶ f_* B`. -/
theorem comparisonHom_unit (n : ℤ) (U : (Opens Y.carrier)ᵒᵖ) (x : (A.piece n).val.obj U) :
    (comparisonHom f A hA hκ n).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece n) U x) =
      ((pushforwardDesc f hA hκ).app n).val.app U x :=
  pullbackComparison_unit f hA hκ n U x

/-- The morphisms `comparisonHom` commute with the inverse image of the multiplication of `A`. -/
theorem map_mulHom_comp_comparisonHom (i j : ℤ) :
    (pullbackFunctor f).map (mulHom A i j) ≫ comparisonHom f A hA hκ (i + j) =
      pullbackTensorComparison f (A.piece i) (A.piece j) ≫
        (comparisonHom f A hA hκ i ⊗ₘ comparisonHom f A hA hκ j) ≫ mulHom B i j :=
  pullback_tensor_hom_ext f fun U x y ↦ by
    rw [SheafOfModules.comp_val_app_apply ((pullbackFunctor f).map (mulHom A i j))
        (comparisonHom f A hA hκ (i + j)), pullbackUnit_naturality, mulHom_tmul,
      SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackTensorComparison_pullbackUnit, tensorHom_tmul, mulHom_tmul]
    exact comparisonHom_mul f A hA hκ i j U x y

/-- The morphisms `comparisonHom` commute with multiplication. -/
theorem comparisonMul_comp_comparisonHom (i j : ℤ) :
    comparisonMul f A i j ≫ comparisonHom f A hA hκ (i + j) =
      (comparisonHom f A hA hκ i ⊗ₘ comparisonHom f A hA hκ j) ≫ mulHom B i j := by
  rw [comparisonMul_eq, Category.assoc, IsIso.inv_comp_eq, map_mulHom_comp_comparisonHom]

/-- The morphism `comparisonHom` commutes with the inverse image of the unit of `A`. -/
theorem map_oneMorphism_comp_comparisonHom :
    (pullbackFunctor f).map (oneMorphism A) ≫ comparisonHom f A hA hκ 0 =
      pullbackUnitComparison f ≫ oneMorphism B :=
  pullback_hom_ext f fun U r ↦
    (congrArg ((comparisonHom f A hA hκ 0).val.app ((opensMap f).op.obj U))
          ((pullbackUnit_naturality f (oneMorphism A) U r).trans
            ((congrArg (pullbackUnit f (A.piece 0) U)
                (SheafOfModules.GradedAlgebra.oneHom_val_app A U r)).trans
              (pullbackUnit_smul f (A.piece 0) U r (A.one.eval U))))).trans
      ((((comparisonHom f A hA hκ 0).val.app ((opensMap f).op.obj U)).hom.map_smul
            (sharp f U r) (pullbackUnit f (A.piece 0) U (A.one.eval U))).trans
        ((congrArg (fun z ↦ sharp f U r • z) (comparisonHom_one f A hA hκ U)).trans
          ((SheafOfModules.GradedAlgebra.oneHom_val_app B ((opensMap f).op.obj U)
              (sharp f U r)).symm.trans
            (congrArg ((oneMorphism B).val.app ((opensMap f).op.obj U))
              (pullbackUnitComparison_pullbackUnit f U r).symm))))

/-- The morphism `comparisonHom` commutes with units. -/
theorem comparisonOne_comp_comparisonHom :
    comparisonOne f A ≫ comparisonHom f A hA hκ 0 = oneMorphism B := by
  rw [comparisonOne_eq, Category.assoc, IsIso.inv_comp_eq, map_oneMorphism_comp_comparisonHom]

/-- The homomorphism `f^* A ⟶ B` that `κ : f^* M ⟶ B_1` gives. -/
noncomputable def comparisonUnitalHom : UnitalHom (comparisonGradedAlgebra f A) B where
  app n := comparisonHom f A hA hκ n
  map_mul i j W x y :=
    (congrArg ((comparisonHom f A hA hκ (i + j)).val.app W)
          (comparisonGradedAlgebra_mul_app f A i j W x y)).trans
      ((congrArg (fun φ : (pullbackFunctor f).obj (A.piece i) ⊗
            (pullbackFunctor f).obj (A.piece j) ⟶ B.piece (i + j) ↦
          φ.val.app W (tmul X ((pullbackFunctor f).obj (A.piece i))
            ((pullbackFunctor f).obj (A.piece j)) W x y))
          (comparisonMul_comp_comparisonHom f A hA hκ i j)).trans
        ((congrArg ((mulHom B i j).val.app W)
            (tensorHom_tmul (comparisonHom f A hA hκ i) (comparisonHom f A hA hκ j)
              W x y)).trans
          (mulHom_tmul B i j W _ _)))
  map_one W :=
    (congrArg ((comparisonHom f A hA hκ 0).val.app W)
          (comparisonGradedAlgebra_one_eval f A W)).trans
      ((congrArg (fun φ : 𝟙_ (SheafOfModules.{u} (structureRingSheaf X)) ⟶ B.piece 0 ↦
            φ.val.app W (oneSec X W))
          (comparisonOne_comp_comparisonHom f A hA hκ)).trans
        (oneMorphism_val_app_oneSec B W))

/-- The homomorphism `comparisonUnitalHom` in degree `n`. -/
@[simp] theorem comparisonUnitalHom_app (n : ℤ) :
    (comparisonUnitalHom f A hA hκ).app n = comparisonHom f A hA hκ n :=
  rfl

/-- The homomorphism `f^* A ⟶ B` extends `κ`. -/
theorem pullbackGenerator_comp_comparisonHom :
    pullbackGenerator f A ι ≫ comparisonHom f A hA hκ 1 = κ :=
  pullback_hom_ext f fun U s ↦
    (congrArg ((comparisonHom f A hA hκ 1).val.app ((opensMap f).op.obj U))
        (pullbackUnit_naturality f ι U s)).trans
      (comparisonHom_generator f A hA hκ U s)

end Comparison

/-! ### Invertibility of the comparison morphism -/

section Invertibility

variable {M : SheafOfModules.{u} (structureRingSheaf Y)} {ι : M ⟶ A.piece 1}
  {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}
  {κ : (pullbackFunctor f).obj M ⟶ B.piece 1}
  (hA : IsExteriorAlgebra A ι) (hκ : SquareZero κ) (hB : IsExteriorAlgebra B κ)

/-- The homomorphism `A ⟶ f_* B` extends the morphism `M ⟶ f_* B_1`. -/
theorem pushforwardDesc_extends :
    ι ≫ (pushforwardDesc f hA hκ).app 1 = pushforwardGenerator f κ :=
  hA.desc_extends _ (pushforwardGenerator f κ) (squareZero_pushforwardGenerator f hκ)

/-- The homomorphism `B ⟶ f^* A` for an exterior algebra `B` of `f^* M`. -/
noncomputable def descUnitalHom : UnitalHom B (comparisonGradedAlgebra f A) :=
  hB.desc (comparisonGradedAlgebra f A) (pullbackGenerator f A ι)
    (squareZero_pullbackGenerator f A ι hA.1)

/-- The homomorphism `B ⟶ f^* A` extends `f^* M ⟶ f^* A_1`. -/
theorem descUnitalHom_extends :
    κ ≫ (descUnitalHom f A hA hB).app 1 = pullbackGenerator f A ι :=
  hB.desc_extends _ (pullbackGenerator f A ι) (squareZero_pullbackGenerator f A ι hA.1)

include hA in
/-- The squares of the images of the sections of `M` in `f_* f^* A` are zero. -/
theorem squareZero_comp_pullbackUnitalHom :
    SquareZero (ι ≫ (pullbackUnitalHom f A).app 1) := fun U s ↦
  (comparisonGradedAlgebra_mul_pullbackUnit f A 1 1 U (ι.val.app U s) (ι.val.app U s)).trans
    ((congrArg (pullbackUnit f (A.piece (1 + 1)) U) (hA.1 U s)).trans (map_zero _))

/-- The composition `B ⟶ f^* A ⟶ B` is the identity. -/
theorem descUnitalHom_comp_comparisonUnitalHom :
    (descUnitalHom f A hA hB).comp (comparisonUnitalHom f A hA hκ) = UnitalHom.id B :=
  hB.eq_id ((Category.assoc κ ((descUnitalHom f A hA hB).app 1)
        (comparisonHom f A hA hκ 1)).symm.trans
    ((congrArg (fun φ : (pullbackFunctor f).obj M ⟶ (comparisonGradedAlgebra f A).piece 1 ↦
          φ ≫ comparisonHom f A hA hκ 1) (descUnitalHom_extends f A hA hB)).trans
      (pullbackGenerator_comp_comparisonHom f A hA hκ)))

/-- The composition `B_n ⟶ f^* A_n ⟶ B_n` is the identity. -/
theorem descUnitalHom_app_comp_comparisonHom (n : ℤ) :
    (descUnitalHom f A hA hB).app n ≫ comparisonHom f A hA hκ n = 𝟙 (B.piece n) :=
  congrArg (fun g : UnitalHom B B ↦ g.app n)
    (descUnitalHom_comp_comparisonUnitalHom f A hA hκ hB)

/-- The composition `A ⟶ f_* B ⟶ f_* f^* A` is `pullbackUnitalHom`. -/
theorem pushforwardDesc_comp_eq_pullbackUnitalHom :
    (pushforwardDesc f hA hκ).comp (pushforwardUnitalHom f (descUnitalHom f A hA hB)) =
      pullbackUnitalHom f A := by
  have hgen : ι ≫ ((pushforwardDesc f hA hκ).comp
        (pushforwardUnitalHom f (descUnitalHom f A hA hB))).app 1 =
      ι ≫ (pullbackUnitalHom f A).app 1 := by
    ext U s
    have h1 : ((pushforwardDesc f hA hκ).app 1).val.app U (ι.val.app U s) =
        κ.val.app ((opensMap f).op.obj U) (pullbackUnit f M U s) :=
      (congr_val_app (pushforwardDesc_extends f A hA hκ) U s).trans
        (pushforwardGenerator_val_app f κ U s)
    have h2 : ((descUnitalHom f A hA hB).app 1).val.app ((opensMap f).op.obj U)
          (κ.val.app ((opensMap f).op.obj U) (pullbackUnit f M U s)) =
        pullbackUnit f (A.piece 1) U (ι.val.app U s) :=
      (congr_val_app (descUnitalHom_extends f A hA hB) _ _).trans (pullbackUnit_naturality f ι U s)
    exact (congrArg (((descUnitalHom f A hA hB).app 1).val.app ((opensMap f).op.obj U)) h1).trans h2
  exact (hA.desc_unique _ _ (squareZero_comp_pullbackUnitalHom f A hA) hgen).trans
    (hA.desc_unique _ _ (squareZero_comp_pullbackUnitalHom f A hA) rfl).symm

/-- The composition `f^* A_n ⟶ B_n ⟶ f^* A_n` is the identity. -/
theorem comparisonHom_comp_descUnitalHom_app (n : ℤ) :
    comparisonHom f A hA hκ n ≫ (descUnitalHom f A hA hB).app n =
      𝟙 ((pullbackFunctor f).obj (A.piece n)) :=
  pullback_hom_ext f fun U x ↦
    (congrArg (((descUnitalHom f A hA hB).app n).val.app ((opensMap f).op.obj U))
        (comparisonHom_unit f A hA hκ n U x)).trans
      (congr_val_app (congrArg (·.app n)
        (pushforwardDesc_comp_eq_pullbackUnitalHom f A hA hκ hB)) U x)

include hB in
/-- The morphism `f^* A_n ⟶ B_n` is an isomorphism. -/
theorem isIso_comparisonHom (n : ℤ) : IsIso (comparisonHom f A hA hκ n) :=
  ⟨(descUnitalHom f A hA hB).app n, comparisonHom_comp_descUnitalHom_app f A hA hκ hB n,
    descUnitalHom_app_comp_comparisonHom f A hA hκ hB n⟩

include hB in
/-- The morphism `pullbackComparison` is an isomorphism. -/
theorem isIso_pullbackComparison (n : ℤ) : IsIso (pullbackComparison f hA hκ n) :=
  isIso_comparisonHom f A hA hκ hB n

include hB in
/-- The isomorphism `f^* A_n ≅ B_n` for exterior algebras `A` of `M` and `B` of `f^* M`. -/
noncomputable def pieceIso (n : ℤ) : (pullbackFunctor f).obj (A.piece n) ≅ B.piece n :=
  @asIso _ _ _ _ (comparisonHom f A hA hκ n) (isIso_comparisonHom f A hA hκ hB n)

/-- The isomorphism `pieceIso` is `comparisonHom`. -/
@[simp] theorem pieceIso_hom (n : ℤ) :
    (pieceIso f A hA hκ hB n).hom = comparisonHom f A hA hκ n :=
  rfl

include hB in
/-- The isomorphism of `f^*` of the direct sum of the `A_n` with that of the `B_n`. -/
noncomputable def sheafIso :
    (pullbackFunctor f).obj (∐ fun n : ℕ ↦ A.piece (n : ℤ)) ≅ ∐ fun n : ℕ ↦ B.piece (n : ℤ) :=
  @asIso _ _ _ _ (pullbackComparisonSigma f hA hκ)
    (isIso_pullbackComparisonSigma f hA hκ fun n ↦ isIso_pullbackComparison f A hA hκ hB (n : ℤ))

/-- The isomorphism `sheafIso` is `pullbackComparisonSigma`. -/
@[simp] theorem sheafIso_hom :
    (sheafIso f A hA hκ hB).hom = pullbackComparisonSigma f hA hκ :=
  rfl

end Invertibility

/-! ### The inverse image of the exterior algebra -/

section Statement

/-- The isomorphism of `f^* ⋀(M)` with `⋀(f^* M)`, in every degree and on direct sums. -/
structure ExteriorAlgebraPullbackIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y))
    {M : SheafOfModules.{u} (structureRingSheaf Y)} (ι : M ⟶ A.piece 1)
    (B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X))
    (κ : (pullbackFunctor f).obj M ⟶ B.piece 1) where
  /-- The comparison in each integer degree. -/
  app (n : ℤ) : (pullbackFunctor f).obj (A.piece n) ≅ B.piece n
  /-- The comparison of the underlying direct-sum sheaves. -/
  sheafIso : (pullbackFunctor f).obj (∐ fun n : ℕ ↦ A.piece (n : ℤ)) ≅
    ∐ fun n : ℕ ↦ B.piece (n : ℤ)
  /-- The underlying sheaf comparison restricts to the comparison of each homogeneous
  summand. -/
  sheafIso_ι (n : ℕ) :
    (pullbackFunctor f).map (Sigma.ι (fun m : ℕ ↦ A.piece (m : ℤ)) n) ≫ sheafIso.hom =
      (app n).hom ≫ Sigma.ι (fun m : ℕ ↦ B.piece (m : ℤ)) n
  /-- Multiplication is preserved on the pulled-back local sections. -/
  map_mul (i j : ℤ) (U : (Opens Y.carrier)ᵒᵖ) (a : (A.piece i).val.obj U)
      (b : (A.piece j).val.obj U) :
    (app (i + j)).hom.val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece (i + j)) U ((A.mul i j).app U a b)) =
      (B.mul i j).app ((opensMap f).op.obj U)
        ((app i).hom.val.app ((opensMap f).op.obj U) (pullbackUnit f (A.piece i) U a))
        ((app j).hom.val.app ((opensMap f).op.obj U) (pullbackUnit f (A.piece j) U b))
  /-- The degree-zero unit is preserved. -/
  map_one (U : (Opens Y.carrier)ᵒᵖ) :
    (app 0).hom.val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece 0) U (A.one.eval U)) = B.one.eval ((opensMap f).op.obj U)
  /-- The comparison restricts to the canonical pullback of the degree-one generator. -/
  map_generator (U : (Opens Y.carrier)ᵒᵖ) (s : M.val.obj U) :
    (app 1).hom.val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece 1) U (ι.val.app U s)) =
      κ.val.app ((opensMap f).op.obj U) (pullbackUnit f M U s)

variable {f : X ⟶ Y} {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)}
  {M : SheafOfModules.{u} (structureRingSheaf Y)} {ι : M ⟶ A.piece 1}
  {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}
  {κ : (pullbackFunctor f).obj M ⟶ B.piece 1}

variable (f A ι B κ)

/-- The inverse image of the exterior algebra of `M` is the exterior algebra of `f^* M`. -/
@[stacks 01CI "exterior algebra"]
noncomputable def exteriorAlgebraPullbackIso (hA : IsExteriorAlgebra A ι)
    (hB : IsExteriorAlgebra B κ) : ExteriorAlgebraPullbackIso f A ι B κ where
  app n := pieceIso f A hA hB.1 hB n
  sheafIso := sheafIso f A hA hB.1 hB
  sheafIso_ι n := pullbackComparisonSigma_ι f hA hB.1 n
  map_mul i j U a b := comparisonHom_mul f A hA hB.1 i j U a b
  map_one U := comparisonHom_one f A hA hB.1 U
  map_generator U s := comparisonHom_generator f A hA hB.1 U s

end Statement

end DCAG.PullbackExteriorAlgebra

end
