/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/Transpose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.BilinearExt

/-!
# Homomorphisms from the pullback of a sheaf of graded algebras

Let `f : X ⟶ Y` be a morphism of ringed spaces, `A` a sheaf of graded `𝒪_Y`-algebras and `C` a
sheaf of graded `𝒪_X`-algebras.

## Main definitions

* `DCAG.RingedSpace.pushforwardAlgebra`: the sheaf of graded algebras `f_*C`.
* `DCAG.RingedSpace.transposeUnitalHom`: the unital homomorphism `f^*A ⟶ C` that corresponds to
  `A ⟶ f_*C`.

## Main results

* `DCAG.RingedSpace.transposeApp_pullbackUnit`: it sends the pullback of a section `a` of `A` to
  the image of `a` in `f_*C`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u

namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction
  SheafOfModules.GradedAlgebra

section Postcomp

variable {X : RingedSpace.{u, u}} {M N P P' : SheafOfModules.{u} (structureRingSheaf X)}

/-- The composition of a bilinear map of sheaves of modules with a morphism. -/
def bilinPostcomp (β : SheafOfModules.BilinearMap M N P) (φ : P ⟶ P') :
    SheafOfModules.BilinearMap M N P' where
  app U := AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.mk' (fun y ↦ φ.val.app U (β.app U x y))
      (fun y y' ↦ by
        change φ.val.app U (β.app U x (y + y')) =
          φ.val.app U (β.app U x y) + φ.val.app U (β.app U x y')
        rw [map_add (β.app U x) y y', map_add]))
    (fun x x' ↦ by
      ext y
      change φ.val.app U (β.app U (x + x') y) =
        φ.val.app U (β.app U x y) + φ.val.app U (β.app U x' y)
      rw [β.map_add_left U x x' y, map_add])
  map_smul_left U r x y := by
    change φ.val.app U (β.app U (r • x) y) = r • φ.val.app U (β.app U x y)
    rw [β.map_smul_left U r x y]
    exact _root_.map_smul (ConcreteCategory.hom (φ.val.app U)) r _
  map_smul_right U r x y := by
    change φ.val.app U (β.app U x (r • y)) = r • φ.val.app U (β.app U x y)
    rw [β.map_smul_right U r x y]
    exact _root_.map_smul (ConcreteCategory.hom (φ.val.app U)) r _
  naturality {U V} g x y :=
    (naturality_apply φ.val g (β.app U x y)).symm.trans
      (congrArg (fun z ↦ φ.val.app V z) (β.naturality g x y))

/-- The values of the composition of a bilinear map with a morphism. -/
@[simp] lemma bilinPostcomp_app (β : SheafOfModules.BilinearMap M N P) (φ : P ⟶ P')
    (U : (Opens X.carrier)ᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (bilinPostcomp β φ).app U x y = φ.val.app U (β.app U x y) := rfl

end Postcomp

section Transpose

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)}
  {C : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}

/-- The pushforward `f_*C` of a sheaf of graded algebras. It is an abbreviation that fixes the sheaf
of rings, so that the lemmas on `pushforwardRingedSpace` apply. -/
noncomputable abbrev pushforwardAlgebra
    (C : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)) :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y) :=
  pushforwardRingedSpace f C

/-- The morphism `(f^*A)_n ⟶ C_n` that corresponds to the component of `A ⟶ f_*C` in degree `n`. -/
noncomputable def transposeApp (h : UnitalHom A (pushforwardAlgebra f C)) (n : ℤ) :
    (pullbackGradedAlgebra f A).piece n ⟶ C.piece n :=
  ((pullbackAdjunction f).homEquiv (A.piece n) (C.piece n)).symm (h.app n)

/-- The morphism `(f^*A)_n ⟶ C_n` sends the pullback of a section `a` of `A_n` to its image under `A
⟶ f_*C`. -/
lemma transposeApp_pullbackUnit (h : UnitalHom A (pushforwardAlgebra f C)) (n : ℤ)
    (V : Opens Y.carrier) (a : (A.piece n).val.obj (op V)) :
    (transposeApp f h n).val.app (op ((opensMap f).obj V))
        (pullbackUnit f (A.piece n) (op V) a) =
      (h.app n).val.app (op V) a :=
  homEquiv_symm_val_app_unit f (M := A.piece n) (N := C.piece n) (h.app n) (op V) a

/-- The morphism `(f^*A)₀ ⟶ C₀` sends the global section `1` to `1`. -/
private lemma transposeApp_one_top (h : UnitalHom A (pushforwardAlgebra f C)) :
    (transposeApp f h 0).val.app (op (⊤ : Opens X.carrier))
        ((pullbackGradedAlgebra f A).one.eval (op ⊤)) =
      C.one.eval (op (⊤ : Opens X.carrier)) :=
  (congrArg ((transposeApp f h 0).val.app (op (⊤ : Opens X.carrier)))
    (pullbackSectionsUnit_eval f (A.piece 0) A.one ⊤)).trans
      ((transposeApp_pullbackUnit f h 0 ⊤ _).trans (h.map_one (op (⊤ : Opens Y.carrier))))

/-- The unital homomorphism `f^*A ⟶ C` that corresponds to `A ⟶ f_*C`. -/
noncomputable def transposeUnitalHom (h : UnitalHom A (pushforwardAlgebra f C)) :
    UnitalHom (pullbackGradedAlgebra f A) C where
  app := transposeApp f h
  map_mul i j U x y := by
    obtain ⟨U⟩ := U
    refine pullbackBilinear_ext f
      (bilinPostcomp ((pullbackGradedAlgebra f A).mul i j) (transposeApp f h (i + j)))
      ((((C.mul i j).compLeft (transposeApp f h i).val).compRight
        (transposeApp f h j).val)) (fun V a b ↦ ?_) U x y
    change (transposeApp f h (i + j)).val.app (op ((opensMap f).obj V))
        (((pullbackGradedAlgebra f A).mul i j).app (op ((opensMap f).obj V))
          (pullbackUnit f (A.piece i) (op V) a) (pullbackUnit f (A.piece j) (op V) b)) =
      (C.mul i j).app (op ((opensMap f).obj V))
        ((transposeApp f h i).val.app (op ((opensMap f).obj V))
          (pullbackUnit f (A.piece i) (op V) a))
        ((transposeApp f h j).val.app (op ((opensMap f).obj V))
          (pullbackUnit f (A.piece j) (op V) b))
    rw [pullbackGradedAlgebra_mul_pullbackUnit f A i j V a b, transposeApp_pullbackUnit,
      transposeApp_pullbackUnit, transposeApp_pullbackUnit]
    exact h.map_mul i j (op V) a b
  map_one U := by
    obtain ⟨U⟩ := U
    let i := (homOfLE (le_top : U ≤ ⊤)).op
    exact (congrArg ((transposeApp f h 0).val.app (op U))
      (PresheafOfModules.sections_property (pullbackGradedAlgebra f A).one i).symm).trans
      ((naturality_apply (transposeApp f h 0).val i _).trans
        ((congrArg _ (transposeApp_one_top f h)).trans
          (PresheafOfModules.sections_property C.one i)))

/-- The component of `f^*A ⟶ C` in degree `n` corresponds to that of `A ⟶ f_*C`. -/
@[simp] lemma transposeUnitalHom_app (h : UnitalHom A (pushforwardAlgebra f C)) (n : ℤ) :
    (transposeUnitalHom f h).app n = transposeApp f h n := rfl

end Transpose

end DCAG.RingedSpace
