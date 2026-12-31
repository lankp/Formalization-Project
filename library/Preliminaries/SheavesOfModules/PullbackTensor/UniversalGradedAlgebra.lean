/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensor/UniversalGradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra

/-!
# The inverse image of the symmetric algebra of a sheaf of modules

## Main definitions

* `DCAG.RingedSpace.pullbackAlgebraDesc`: the homomorphism `A ⟶ f_* B` that a morphism `f^* F ⟶ B_1`
  gives.
* `DCAG.RingedSpace.pullbackAlgebraUnitalHom`: the homomorphism `f^* A ⟶ B` that a morphism `f^* F ⟶
  B_1` gives.

## Main results

* `DCAG.RingedSpace.bilinear_app_eq_of_pullbackUnit`: two bilinear maps out of `f^* M × f^* N` are
  equal if they agree on inverse images of sections.
* `DCAG.RingedSpace.pullbackAlgebraUnitalHom_unique`: There is only one homomorphism `f^* A ⟶ B`
  that extends the given morphism.
* `DCAG.RingedSpace.isUniversal_pullbackGradedAlgebra`: the inverse image of a universal graded
  algebra is universal.
* `DCAG.RingedSpace.isSymmetricAlgebra_pullbackGradedAlgebra`: the inverse image of the symmetric
  algebra of `F` is the symmetric algebra of `f^* F`.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct

universe u

namespace DCAG.RingedSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction
open SheafOfModules.GradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The inverse image of modules is a left adjoint. -/
instance isLeftAdjoint_pullbackFunctor : (pullbackFunctor f).IsLeftAdjoint :=
  (pullbackAdjunction f).isLeftAdjoint

/-! ### Bilinear extensionality for a pair of pullbacks -/

section BilinearExt

variable {M N : SheafOfModules.{u} (structureRingSheaf Y)}
  {P : SheafOfModules.{u} (structureRingSheaf X)}
  (β γ : SheafOfModules.BilinearMap ((pullbackFunctor f).obj M) ((pullbackFunctor f).obj N) P)

/-- Two bilinear maps out of `f^* M × f^* N` agree on inverse images of sections. -/
private def AgreeOnPullbackUnit : Prop :=
  ∀ (V : (Opens Y.carrier)ᵒᵖ) (a : M.val.obj V) (b : N.val.obj V),
    β.app ((opensMap f).op.obj V) (pullbackUnit f M V a) (pullbackUnit f N V b) =
      γ.app ((opensMap f).op.obj V) (pullbackUnit f M V a) (pullbackUnit f N V b)

/-- Two bilinear maps that agree on inverse images of sections agree on a germ of `f^* a` and any
germ. -/
private lemma stalkMul_eq_of_pullbackUnit (h : AgreeOnPullbackUnit f β γ) (p : X.carrier)
    (V : Opens Y.carrier) (hx : f.hom.base p ∈ V) (a : M.val.obj (op V))
    (gy : grpStalk X ((pullbackFunctor f).obj N).val p) :
    stalkMul β p (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hx
        (pullbackUnit f M (op V) a)) gy =
      stalkMul γ p (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hx
        (pullbackUnit f M (op V) a)) gy :=
  LinearMap.congr_fun
    (pullbackStalk_linearMap_ext f N p
      (stalkMulLeft β p (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hx
        (pullbackUnit f M (op V) a)))
      (stalkMulLeft γ p (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hx
        (pullbackUnit f M (op V) a)))
      (fun W hw b ↦ by
        have hxW : f.hom.base p ∈ V ⊓ W := ⟨hx, hw⟩
        simp only [stalkMulLeft_apply]
        rw [← grpGerm_pullbackUnit_restrict f M p (inf_le_left : V ⊓ W ≤ V) hxW a,
          ← grpGerm_pullbackUnit_restrict f N p (inf_le_right : V ⊓ W ≤ W) hxW b,
          stalkMul_grpGerm β p ((opensMap f).obj (V ⊓ W)) hxW,
          stalkMul_grpGerm γ p ((opensMap f).obj (V ⊓ W)) hxW]
        exact congrArg _ (h (op (V ⊓ W)) _ _))) gy

/-- Two bilinear maps out of `f^* M × f^* N` are equal if they agree on inverse images of sections.
-/
theorem bilinear_app_eq_of_pullbackUnit
    (h : ∀ (V : (Opens Y.carrier)ᵒᵖ) (a : M.val.obj V) (b : N.val.obj V),
      β.app ((opensMap f).op.obj V) (pullbackUnit f M V a) (pullbackUnit f N V b) =
        γ.app ((opensMap f).op.obj V) (pullbackUnit f M V a) (pullbackUnit f N V b))
    (U : Opens X.carrier) (x : ((pullbackFunctor f).obj M).val.obj (op U))
    (y : ((pullbackFunctor f).obj N).val.obj (op U)) :
    β.app (op U) x y = γ.app (op U) x y := by
  refine section_ext_grpGerm P U _ _ fun p hp ↦ ?_
  rw [← stalkMul_grpGerm β p U hp x y, ← stalkMul_grpGerm γ p U hp x y]
  exact LinearMap.congr_fun
    (pullbackStalk_linearMap_ext f M p
      (stalkMulRight β p (grpGerm X ((pullbackFunctor f).obj N).val p U hp y))
      (stalkMulRight γ p (grpGerm X ((pullbackFunctor f).obj N).val p U hp y))
      (fun V hx a ↦ stalkMul_eq_of_pullbackUnit f β γ h p V hx a _)) _

end BilinearExt

/-! ### The pulled-back generator -/

section Generator

variable {F : SheafOfModules.{u} (structureRingSheaf Y)}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)} {ι : F ⟶ A.piece 1}

/-- The product of `f^* a` and `f^* b` for sections `a`, `b` of `F` is the inverse image of their
product. -/
private lemma pullbackBilinear_generator_pullbackUnit (i j : ℤ) (V : (Opens Y.carrier)ᵒᵖ)
    (ιi : F ⟶ A.piece i) (ιj : F ⟶ A.piece j) (a b : F.val.obj V) :
    (pullbackBilinear f (A.mul i j)).app ((opensMap f).op.obj V)
        (Hom.app ((pullbackFunctor f).map ιi).val ((opensMap f).op.obj V)
          (pullbackUnit f F V a))
        (Hom.app ((pullbackFunctor f).map ιj).val ((opensMap f).op.obj V)
          (pullbackUnit f F V b)) =
      pullbackUnit f (A.piece (i + j)) V
        ((A.mul i j).app V (Hom.app ιi.val V a) (Hom.app ιj.val V b)) := by
  rw [pullbackUnit_naturality f ιi V a, pullbackUnit_naturality f ιj V b]
  exact pullbackBilinear_pullbackUnit f (A.mul i j) V _ _

/-- If the sections of `F` commute in `A`, then those of `f^* F` commute in `f^* A`. -/
theorem pairwiseCommutes_pullbackGradedAlgebra (hι : PairwiseCommutes ι) :
    PairwiseCommutes (A := pullbackGradedAlgebra f A) ((pullbackFunctor f).map ι) := by
  intro U s t
  obtain ⟨U⟩ := U
  exact bilinear_app_eq_of_pullbackUnit f
    (((pullbackBilinear f (A.mul 1 1)).compLeft ((pullbackFunctor f).map ι).val).compRight
      ((pullbackFunctor f).map ι).val)
    ((((pullbackBilinear f (A.mul 1 1)).compLeft ((pullbackFunctor f).map ι).val).compRight
      ((pullbackFunctor f).map ι).val).flip)
    (fun V a b ↦
      ((pullbackBilinear_generator_pullbackUnit f 1 1 V ι ι a b).trans
        (congrArg (pullbackUnit f (A.piece (1 + 1)) V) (hι V a b))).trans
        (pullbackBilinear_generator_pullbackUnit f 1 1 V ι ι b a).symm) U s t

end Generator

/-! ### The comparison with a graded algebra on the source -/

section Comparison

variable {F : SheafOfModules.{u} (structureRingSheaf Y)}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)} {ι : F ⟶ A.piece 1}
  {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}
  {κ : (pullbackFunctor f).obj F ⟶ B.piece 1}
  {P : ∀ B' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y),
    (F ⟶ B'.piece 1) → Prop}

/-- If the sections of `f^* F` commute in `B`, then those of `F` commute in `f_* B`. -/
theorem pairwiseCommutes_pushforwardGenerator (hκ : PairwiseCommutes κ) :
    PairwiseCommutes (pushforwardGenerator f κ) := fun U x y ↦
  (congrArg₂ (fun p q ↦ (B.mul 1 1).app ((opensMap f).op.obj U) p q)
      (pushforwardGenerator_val_app f κ U x) (pushforwardGenerator_val_app f κ U y)).trans
    ((hκ ((opensMap f).op.obj U) _ _).trans
      (congrArg₂ (fun p q ↦ (B.mul 1 1).app ((opensMap f).op.obj U) p q)
        (pushforwardGenerator_val_app f κ U y).symm
        (pushforwardGenerator_val_app f κ U x).symm))

variable (hA : IsUniversal P A ι)
  (hκ : P (pushforwardRingedSpace f B) (pushforwardGenerator f κ))

/-- The homomorphism `A ⟶ f_* B` that a morphism `f^* F ⟶ B_1` gives. -/
noncomputable def pullbackAlgebraDesc : UnitalHom A (pushforwardRingedSpace f B) :=
  hA.desc _ (pushforwardGenerator f κ) hκ

/-- The morphism `f^* A_n ⟶ B_n` that a morphism `f^* F ⟶ B_1` gives. -/
noncomputable def pullbackAlgebraCmp (n : ℤ) :
    (pullbackFunctor f).obj (A.piece n) ⟶ B.piece n :=
  ((pullbackAdjunction f).homEquiv (A.piece n) (B.piece n)).symm
    ((pullbackAlgebraDesc f hA hκ).app n)

/-- The morphism `pullbackAlgebraCmp` on inverse images of sections. -/
theorem pullbackAlgebraCmp_pullbackUnit (n : ℤ) (V : (Opens Y.carrier)ᵒᵖ)
    (x : (A.piece n).val.obj V) :
    Hom.app (pullbackAlgebraCmp f hA hκ n).val ((opensMap f).op.obj V)
        (pullbackUnit f (A.piece n) V x) =
      Hom.app ((pullbackAlgebraDesc f hA hκ).app n).val V x :=
  homEquiv_symm_val_app_unit f ((pullbackAlgebraDesc f hA hκ).app n) V x

/-- The morphisms `pullbackAlgebraCmp` are multiplicative. -/
theorem pullbackAlgebraCmp_map_mul (i j : ℤ) (U : Opens X.carrier)
    (x : ((pullbackFunctor f).obj (A.piece i)).val.obj (op U))
    (y : ((pullbackFunctor f).obj (A.piece j)).val.obj (op U)) :
    Hom.app (pullbackAlgebraCmp f hA hκ (i + j)).val (op U)
        ((pullbackBilinear f (A.mul i j)).app (op U) x y) =
      (B.mul i j).app (op U)
        (Hom.app (pullbackAlgebraCmp f hA hκ i).val (op U) x)
        (Hom.app (pullbackAlgebraCmp f hA hκ j).val (op U) y) :=
  bilinear_app_eq_of_pullbackUnit f
    ((pullbackBilinear f (A.mul i j)).postcomp (pullbackAlgebraCmp f hA hκ (i + j)).val)
    (((B.mul i j).compLeft (pullbackAlgebraCmp f hA hκ i).val).compRight
      (pullbackAlgebraCmp f hA hκ j).val)
    (fun V a b ↦ by
      rw [DCAG.BilinearMap.postcomp_app, DCAG.BilinearMap.compRight_app,
        DCAG.BilinearMap.compLeft_app, pullbackBilinear_pullbackUnit f (A.mul i j) V a b,
        pullbackAlgebraCmp_pullbackUnit, pullbackAlgebraCmp_pullbackUnit,
        pullbackAlgebraCmp_pullbackUnit]
      exact (pullbackAlgebraDesc f hA hκ).map_mul i j V a b) U x y

/-- The morphism `pullbackAlgebraCmp` in degree zero sends `1` to `1`. -/
theorem pullbackAlgebraCmp_map_one (U : Opens X.carrier) :
    Hom.app (pullbackAlgebraCmp f hA hκ 0).val (op U)
        ((pullbackSectionsUnit f (A.piece 0) A.one).eval (op U)) =
      B.one.eval (op U) := by
  have htop : Hom.app (pullbackAlgebraCmp f hA hκ 0).val (op (⊤ : Opens X.carrier))
      (pullbackUnitTop f (A.piece 0) A.one) = B.one.eval (op (⊤ : Opens X.carrier)) :=
    (pullbackAlgebraCmp_pullbackUnit f hA hκ 0 (op (⊤ : Opens Y.carrier)) _).trans
      ((pullbackAlgebraDesc f hA hκ).map_one (op (⊤ : Opens Y.carrier)))
  have hnat := naturality_apply (pullbackAlgebraCmp f hA hκ 0).val
    (homOfLE (le_top : U ≤ (⊤ : Opens X.carrier))).op (pullbackUnitTop f (A.piece 0) A.one)
  refine hnat.trans ?_
  rw [htop]
  exact PresheafOfModules.sections_property B.one
    (homOfLE (le_top : U ≤ (⊤ : Opens X.carrier))).op

/-- The homomorphism `f^* A ⟶ B` that a morphism `f^* F ⟶ B_1` gives. -/
noncomputable def pullbackAlgebraUnitalHom : UnitalHom (pullbackGradedAlgebra f A) B where
  app n := pullbackAlgebraCmp f hA hκ n
  map_mul i j U x y := by
    obtain ⟨U⟩ := U
    exact pullbackAlgebraCmp_map_mul f hA hκ i j U x y
  map_one U := by
    obtain ⟨U⟩ := U
    exact pullbackAlgebraCmp_map_one f hA hκ U

/-- The homomorphism `pullbackAlgebraUnitalHom` in degree `n`. -/
@[simp] theorem pullbackAlgebraUnitalHom_app (n : ℤ) :
    (pullbackAlgebraUnitalHom f hA hκ).app n = pullbackAlgebraCmp f hA hκ n := rfl

/-- The homomorphism `f^* A ⟶ B` extends the given morphism `f^* F ⟶ B_1`. -/
theorem pullbackAlgebraUnitalHom_extends :
    (pullbackFunctor f).map ι ≫ (pullbackAlgebraUnitalHom f hA hκ).app 1 = κ :=
  (((pullbackAdjunction f).homEquiv_naturality_left_symm ι
        ((pullbackAlgebraDesc f hA hκ).app 1)).symm.trans
      (congrArg ((pullbackAdjunction f).homEquiv F (B.piece 1)).symm
        (hA.desc_extends _ (pushforwardGenerator f κ) hκ))).trans
    (((pullbackAdjunction f).homEquiv F (B.piece 1)).symm_apply_apply κ)

end Comparison

/-! ### Uniqueness of the comparison -/

section Uniqueness

variable {F : SheafOfModules.{u} (structureRingSheaf Y)}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)} {ι : F ⟶ A.piece 1}
  {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}
  {κ : (pullbackFunctor f).obj F ⟶ B.piece 1}
  {P : ∀ B' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y),
    (F ⟶ B'.piece 1) → Prop}
  (e : ∀ n : ℤ, (pullbackFunctor f).obj (A.piece n) ⟶ B.piece n)

/-- The homomorphism `A ⟶ f_* B` adjoint to a homomorphism `f^* A ⟶ B`. -/
private noncomputable def transposeUnitalHom
    (emul : ∀ (i j : ℤ) (U : Opens X.carrier)
      (x : ((pullbackFunctor f).obj (A.piece i)).val.obj (op U))
      (y : ((pullbackFunctor f).obj (A.piece j)).val.obj (op U)),
      Hom.app (e (i + j)).val (op U) ((pullbackBilinear f (A.mul i j)).app (op U) x y) =
        (B.mul i j).app (op U) (Hom.app (e i).val (op U) x) (Hom.app (e j).val (op U) y))
    (eone : ∀ U : Opens X.carrier,
      Hom.app (e 0).val (op U) ((pullbackSectionsUnit f (A.piece 0) A.one).eval (op U)) =
        B.one.eval (op U)) :
    UnitalHom A (pushforwardRingedSpace f B) where
  app n := (pullbackAdjunction f).homEquiv (A.piece n) (B.piece n) (e n)
  map_mul i j V a b := by
    obtain ⟨V⟩ := V
    change Hom.app
        ((pullbackAdjunction f).homEquiv (A.piece (i + j)) (B.piece (i + j))
          (e (i + j))).val (op V) ((A.mul i j).app (op V) a b) =
      (B.mul i j).app ((opensMap f).op.obj (op V))
        (Hom.app ((pullbackAdjunction f).homEquiv (A.piece i) (B.piece i) (e i)).val (op V) a)
        (Hom.app ((pullbackAdjunction f).homEquiv (A.piece j) (B.piece j) (e j)).val (op V) b)
    rw [homEquiv_val_app, homEquiv_val_app, homEquiv_val_app,
      ← pullbackBilinear_pullbackUnit f (A.mul i j) (op V) a b]
    exact emul i j ((opensMap f).obj V) _ _
  map_one V := by
    obtain ⟨V⟩ := V
    change Hom.app ((pullbackAdjunction f).homEquiv (A.piece 0) (B.piece 0) (e 0)).val (op V)
        (A.one.eval (op V)) = B.one.eval ((opensMap f).op.obj (op V))
    rw [homEquiv_val_app, ← pullbackSectionsUnit_eval f (A.piece 0) A.one V]
    exact eone ((opensMap f).obj V)

variable (hA : IsUniversal P A ι)
  (hκ : P (pushforwardRingedSpace f B) (pushforwardGenerator f κ))

/-- A homomorphism `f^* A ⟶ B` that extends the given morphism is `pullbackAlgebraCmp` in every
degree. -/
theorem eq_pullbackAlgebraCmp
    (emul : ∀ (i j : ℤ) (U : Opens X.carrier)
      (x : ((pullbackFunctor f).obj (A.piece i)).val.obj (op U))
      (y : ((pullbackFunctor f).obj (A.piece j)).val.obj (op U)),
      Hom.app (e (i + j)).val (op U) ((pullbackBilinear f (A.mul i j)).app (op U) x y) =
        (B.mul i j).app (op U) (Hom.app (e i).val (op U) x) (Hom.app (e j).val (op U) y))
    (eone : ∀ U : Opens X.carrier,
      Hom.app (e 0).val (op U) ((pullbackSectionsUnit f (A.piece 0) A.one).eval (op U)) =
        B.one.eval (op U))
    (hgen : (pullbackFunctor f).map ι ≫ e 1 = κ) (n : ℤ) :
    e n = pullbackAlgebraCmp f hA hκ n := by
  have hGgen : ι ≫ (transposeUnitalHom f e emul eone).app 1 = pushforwardGenerator f κ :=
    ((pullbackAdjunction f).homEquiv_naturality_left ι (e 1)).symm.trans
      (congrArg ((pullbackAdjunction f).homEquiv F (B.piece 1)) hgen)
  have hn : (pullbackAdjunction f).homEquiv (A.piece n) (B.piece n) (e n) =
      (pullbackAlgebraDesc f hA hκ).app n :=
    congrArg (fun h : UnitalHom A (pushforwardRingedSpace f B) ↦ h.app n)
      (hA.desc_unique _ (pushforwardGenerator f κ) hκ hGgen)
  exact (((pullbackAdjunction f).homEquiv (A.piece n) (B.piece n)).symm_apply_apply
    (e n)).symm.trans
    (congrArg (fun h ↦ ((pullbackAdjunction f).homEquiv (A.piece n) (B.piece n)).symm h) hn)

/-- There is only one homomorphism `f^* A ⟶ B` that extends the given morphism. -/
theorem pullbackAlgebraUnitalHom_unique {g : UnitalHom (pullbackGradedAlgebra f A) B}
    (hg : (pullbackFunctor f).map ι ≫ g.app 1 = κ) : g = pullbackAlgebraUnitalHom f hA hκ :=
  UnitalHom.ext fun n ↦
    eq_pullbackAlgebraCmp f (fun m ↦ g.app m) hA hκ
      (fun i j U x y ↦ g.map_mul i j (op U) x y) (fun U ↦ g.map_one (op U)) hg n

end Uniqueness

/-! ### Universality of the pulled-back algebra -/

section Universal

variable {F : SheafOfModules.{u} (structureRingSheaf Y)}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)} {ι : F ⟶ A.piece 1}
  {P : ∀ B' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y),
    (F ⟶ B'.piece 1) → Prop}
  {Q : ∀ B' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X),
    ((pullbackFunctor f).obj F ⟶ B'.piece 1) → Prop}

/-- The inverse image of a universal graded algebra is universal. -/
theorem isUniversal_pullbackGradedAlgebra (hA : IsUniversal P A ι)
    (htr : ∀ (B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X))
      (κ : (pullbackFunctor f).obj F ⟶ B.piece 1), Q B κ →
      P (pushforwardRingedSpace f B) (pushforwardGenerator f κ))
    (hQ : Q (pullbackGradedAlgebra f A) ((pullbackFunctor f).map ι)) :
    IsUniversal Q (pullbackGradedAlgebra f A) ((pullbackFunctor f).map ι) :=
  ⟨hQ, fun B κ hκ ↦
    ⟨pullbackAlgebraUnitalHom f hA (htr B κ hκ),
      pullbackAlgebraUnitalHom_extends f hA (htr B κ hκ),
      fun _ hg ↦ pullbackAlgebraUnitalHom_unique f hA (htr B κ hκ) hg⟩⟩

/-- The inverse image of the symmetric algebra of `F` is the symmetric algebra of `f^* F`. -/
theorem isSymmetricAlgebra_pullbackGradedAlgebra (hA : IsSymmetricAlgebra A ι) :
    IsSymmetricAlgebra (pullbackGradedAlgebra f A) ((pullbackFunctor f).map ι) :=
  isUniversal_pullbackGradedAlgebra f hA.isUniversal
    (fun _ _ hκ ↦ pairwiseCommutes_pushforwardGenerator f hκ)
    (pairwiseCommutes_pullbackGradedAlgebra f hA.1)

end Universal

end DCAG.RingedSpace

end
