/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/Transpose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SymmetricPullback.Commutes

/-!
# The adjoint transpose of a unital homomorphism out of a pulled-back graded algebra

Let `f : X ⟶ Y` be a morphism of ringed spaces, `A` a sheaf of graded `𝒪_Y`-algebras and `C` a
sheaf of graded `𝒪_X`-algebras. `DCAG.RingedSpace.pullbackGradedAlgebra` makes `f^*A` a sheaf
of graded `𝒪_X`-algebras, and this file establishes the bijection

`UnitalHom (f^*A) C ≃ UnitalHom A (f_*C)`

degreewise given by the adjoint transpose of `f^* ⊣ f_*`.

For `g : UnitalHom (f^*A) C`, the transpose evaluated on a section of `A` over `U` is `g` evaluated
on the pullback-unit image over `f⁻¹U` (`SheafOfModules.GradedAlgebra.homEquiv_val_app`), so its
multiplicativity and unitality are those of `g`. Conversely, for `h : UnitalHom A (f_*C)`, both
sides of the multiplicativity equation for the transpose are bilinear in the two local sections of
`f^*A`, so by `DCAG.RingedSpace.pullbackBilinear_ext`, which rests on the stalk formula
[Stacks, Tag 0098], it suffices that they agree on pullback-unit images, where it is the
multiplicativity of `h`.

## Main definitions

* `DCAG.RingedSpace.bilinPostcomp`: a bilinear map of sheaves of modules composed with a
  morphism out of its target.
* `DCAG.RingedSpace.transposeApp`: the degreewise adjoint transpose of a unital homomorphism
  `A ⟶ f_*C`.
* `DCAG.RingedSpace.transposeUnitalHom`: that transpose, as a unital homomorphism
  `f^*A ⟶ C`.

## Main results

* `DCAG.RingedSpace.transposeApp_pullbackUnit`: the transpose on a pullback-unit image.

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

/-- A bilinear map of sheaves of modules composed with a morphism out of its target. -/
def bilinPostcomp (β : SheafOfModules.BilinearMap M N P) (φ : P ⟶ P') :
    SheafOfModules.BilinearMap M N P' where
  app U := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => φ.val.app U (β.app U x y))
      (fun y y' => by
        change φ.val.app U (β.app U x (y + y')) =
          φ.val.app U (β.app U x y) + φ.val.app U (β.app U x y')
        rw [map_add (β.app U x) y y', map_add]))
    (fun x x' => by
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
      (congrArg (fun z => φ.val.app V z) (β.naturality g x y))

/-- `bilinPostcomp β φ` evaluated on local sections `x` and `y` is `φ` applied to `β x y`. -/
@[simp] lemma bilinPostcomp_app (β : SheafOfModules.BilinearMap M N P) (φ : P ⟶ P')
    (U : (Opens X.carrier)ᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (bilinPostcomp β φ).app U x y = φ.val.app U (β.app U x y) := rfl

end Postcomp

section Transpose

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)}
  {C : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}

/-- The pushforward `f_*C` of a sheaf of graded `𝒪_X`-algebras along `f`, as a sheaf of graded
algebras over `structureRingSheaf Y`. -/
noncomputable abbrev pushforwardAlgebra
    (C : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)) :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y) :=
  pushforwardRingedSpace f C

/-- The degreewise adjoint transpose of a unital homomorphism `A ⟶ f_*C`: a morphism
`f^*(A.piece n) ⟶ C.piece n` for each degree. -/
noncomputable def transposeApp (h : UnitalHom A (pushforwardAlgebra f C)) (n : ℤ) :
    (pullbackGradedAlgebra f A).piece n ⟶ C.piece n :=
  ((pullbackAdjunction f).homEquiv (A.piece n) (C.piece n)).symm (h.app n)

/-- The transpose, evaluated on the pullback-unit image of a local section of `A`, is the
original homomorphism evaluated on that section. -/
lemma transposeApp_pullbackUnit (h : UnitalHom A (pushforwardAlgebra f C)) (n : ℤ)
    (V : Opens Y.carrier) (a : (A.piece n).val.obj (op V)) :
    (transposeApp f h n).val.app (op ((opensMap f).obj V))
        (pullbackUnit f (A.piece n) (op V) a) =
      (h.app n).val.app (op V) a :=
  homEquiv_symm_val_app_unit f (M := A.piece n) (N := C.piece n) (h.app n) (op V) a

/-- The adjoint transpose of a unital homomorphism `A ⟶ f_*C`, as a unital homomorphism
`f^*A ⟶ C`. -/
noncomputable def transposeUnitalHom (h : UnitalHom A (pushforwardAlgebra f C)) :
    UnitalHom (pullbackGradedAlgebra f A) C where
  app := transposeApp f h
  map_mul i j U x y := by
    obtain ⟨U⟩ := U
    refine pullbackBilinear_ext f
      (bilinPostcomp ((pullbackGradedAlgebra f A).mul i j) (transposeApp f h (i + j)))
      ((((C.mul i j).compLeft (transposeApp f h i).val).compRight
        (transposeApp f h j).val)) (fun V a b => ?_) U x y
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
    have hres : (pullbackGradedAlgebra f A).one.eval (op U) =
        ((pullbackGradedAlgebra f A).piece 0).val.map (homOfLE (le_top : U ≤ ⊤)).op
          ((pullbackGradedAlgebra f A).one.eval (op ⊤)) :=
      (PresheafOfModules.sections_property (pullbackGradedAlgebra f A).one
        (homOfLE (le_top : U ≤ ⊤)).op).symm
    have htop : (transposeApp f h 0).val.app (op (⊤ : Opens X.carrier))
          ((pullbackGradedAlgebra f A).one.eval (op ⊤)) =
        C.one.eval (op (⊤ : Opens X.carrier)) := by
      have h1 : (pullbackGradedAlgebra f A).one.eval (op (⊤ : Opens X.carrier)) =
          pullbackUnit f (A.piece 0) (op (⊤ : Opens Y.carrier))
            (A.one.eval (op (⊤ : Opens Y.carrier))) :=
        pullbackSectionsUnit_eval f (A.piece 0) A.one ⊤
      have h2 : (transposeApp f h 0).val.app (op (⊤ : Opens X.carrier))
            (pullbackUnit f (A.piece 0) (op (⊤ : Opens Y.carrier))
              (A.one.eval (op (⊤ : Opens Y.carrier)))) =
          (h.app 0).val.app (op (⊤ : Opens Y.carrier))
            (A.one.eval (op (⊤ : Opens Y.carrier))) :=
        transposeApp_pullbackUnit f h 0 ⊤ _
      have h3 : (h.app 0).val.app (op (⊤ : Opens Y.carrier))
            (A.one.eval (op (⊤ : Opens Y.carrier))) =
          C.one.eval (op (⊤ : Opens X.carrier)) :=
        h.map_one (op (⊤ : Opens Y.carrier))
      rw [h1, h2, h3]
    rw [hres, naturality_apply (transposeApp f h 0).val (homOfLE (le_top : U ≤ ⊤)).op, htop]
    exact PresheafOfModules.sections_property C.one (homOfLE (le_top : U ≤ ⊤)).op

/-- The degree-`n` component of `transposeUnitalHom f h` is `transposeApp f h n`. -/
@[simp] lemma transposeUnitalHom_app (h : UnitalHom A (pushforwardAlgebra f C)) (n : ℤ) :
    (transposeUnitalHom f h).app n = transposeApp f h n := rfl

end Transpose

end DCAG.RingedSpace

end
