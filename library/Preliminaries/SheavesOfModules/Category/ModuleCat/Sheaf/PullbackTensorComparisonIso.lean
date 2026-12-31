/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction

/-!
# The inverse image commutes with the tensor product

## Main definitions

* `DCAG.RingedSpace.pullbackStalkEquiv`: the isomorphism `(f^* A)_x ≅ 𝒪_{X, x} ⊗ A_{f x}`.
* `DCAG.RingedSpace.stalkComparisonEquiv`: the isomorphism `(f^*(A ⊗ B))_x ≅ (f^* A)_x ⊗ (f^* B)_x`.
* `DCAG.RingedSpace.comparisonBifunctorIso`: the isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`, natural
  in `A` and `B`.

## Main results

* `DCAG.RingedSpace.comparison_isIso`: the morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is an isomorphism.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace DCAG.RingedSpace

open RingedSpaceModuleAdjunction _root_.PresheafOfModules CategoryTheory.Sheaf
open DCAG.SheafOfModules.TensorStalkRingedSpace

/-! ### Transporting a base-change equivalence across equal module structures -/

section Transport

variable {R S T N : Type u} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup T]
  [AddCommGroup N]

/-- The type of the isomorphisms `T ≅ S ⊗ N` for two given structures of module. -/
abbrev BaseChangeEquiv (iT : Module S T) (iN : Module R N) : Type u :=
  letI : Module S T := iT
  letI : Module R N := iN
  T ≃ₗ[S] S ⊗[R] N

/-- An isomorphism `T ≅ S ⊗ N` along equalities of the structures of module. -/
noncomputable def transportBaseChangeEquiv {iT jT : Module S T} {iN jN : Module R N}
    (hT : iT = jT) (hN : iN = jN) (e : BaseChangeEquiv iT iN) : BaseChangeEquiv jT jN := by
  cases hT; cases hN; exact e

/-- The isomorphism `transportBaseChangeEquiv` has the value `1 ⊗ n` where the given one has it. -/
lemma transportBaseChangeEquiv_eq_one_tmul {iT jT : Module S T} {iN jN : Module R N}
    (hT : iT = jT) (hN : iN = jN) (e : BaseChangeEquiv iT iN) (t : T) (n : N)
    (h : e t = (letI := iN; (1 : S) ⊗ₜ[R] n)) :
    transportBaseChangeEquiv hT hN e t = (letI := jN; (1 : S) ⊗ₜ[R] n) := by
  cases hT; cases hN; exact h

end Transport

/-! ### The comparison morphism on sections of a pullback -/

section Sections

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

variable (A B : SheafOfModules.{u} (structureRingSheaf Y))

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` sends `f^*(m ⊗ n)` to `f^* m ⊗ f^* n`. -/
lemma comparison_pullbackUnit_unit_tmul (U : (Opens Y.carrier)ᵒᵖ) (a : A.val.obj U)
    (b : B.val.obj U) :
    Hom.app (comparison f A B).val ((opensMap f).op.obj U)
        (pullbackUnit f (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B) U
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              ⟨Y.presheaf, Y.IsSheaf⟩).unit.app
              (_root_.PresheafOfModules.tensorObj A.val B.val)) U (a ⊗ₜ b))) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨X.presheaf, X.IsSheaf⟩).unit.app
          (_root_.PresheafOfModules.tensorObj ((pullbackFunctor f).obj A).val
            ((pullbackFunctor f).obj B).val))
        ((opensMap f).op.obj U) (pullbackUnit f A U a ⊗ₜ pullbackUnit f B U b) :=
  (homEquiv_val_app f _ _ (comparison f A B) U _).symm.trans
    (comparison_homEquiv_unit_tmul f A B U a b)

end Sections

/-! ### The stalk of a pullback, at the Tag 01CB module structure -/

section PullbackStalk

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The inverse image `f^* A`. -/
noncomputable abbrev pullbackSheaf (A : SheafOfModules.{u} (structureSheafRing Y)) :
    SheafOfModules.{u} (structureSheafRing X) :=
  (pullbackFunctor f).obj A

variable (A : SheafOfModules.{u} (structureSheafRing Y)) (x : X.carrier)

/-- The isomorphism `(f^* A)_x ≅ 𝒪_{X, x} ⊗ A_{f x}`. -/
noncomputable def pullbackStalkEquiv :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    ↑(grpStalk X (pullbackSheaf f A).val x) ≃ₗ[↑(ringStalk X x)]
      ↑(ringStalk X x) ⊗[↑(ringStalk Y (f.hom.base x))] ↑(grpStalk Y A.val (f.hom.base x)) :=
  letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  transportBaseChangeEquiv
    (DCAG.SheafOfModules.stalkModule_eq X (pullbackSheaf f A).val x).symm
    (DCAG.SheafOfModules.stalkModule_eq Y A.val (f.hom.base x)).symm
    (RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv f A x).choose

/-- The isomorphism `pullbackStalkEquiv` sends the germ of `f^* s` to `1 ⊗ s_{f x}`. -/
lemma pullbackStalkEquiv_germ (V : Opens Y.carrier) (hx : f.hom.base x ∈ V)
    (s : A.val.obj (op V)) :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    pullbackStalkEquiv f A x
        (grpGerm X (pullbackSheaf f A).val x ((opensMap f).obj V) hx
          (pullbackUnit f A (op V) s)) =
      (1 : ↑(ringStalk X x)) ⊗ₜ[↑(ringStalk Y (f.hom.base x))]
        grpGerm Y A.val (f.hom.base x) V hx s :=
  let : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  transportBaseChangeEquiv_eq_one_tmul _ _ _ _ _
    ((RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv f A x).choose_spec
      V hx s)

/-- The inverse of `pullbackStalkEquiv` sends `1 ⊗ s_{f x}` to the germ of `f^* s`. -/
lemma pullbackStalkEquiv_symm_one_tmul (V : Opens Y.carrier) (hx : f.hom.base x ∈ V)
    (s : A.val.obj (op V)) :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    (pullbackStalkEquiv f A x).symm
        ((1 : ↑(ringStalk X x)) ⊗ₜ[↑(ringStalk Y (f.hom.base x))]
          grpGerm Y A.val (f.hom.base x) V hx s) =
      grpGerm X (pullbackSheaf f A).val x ((opensMap f).obj V) hx
        (pullbackUnit f A (op V) s) :=
  let : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  (LinearEquiv.symm_apply_eq _).2 (pullbackStalkEquiv_germ f A x V hx s).symm

end PullbackStalk

/-! ### The two stalks of the comparison -/

section StalkComparison

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A B : SheafOfModules.{u} (structureSheafRing Y)) (x : X.carrier)

/-- The isomorphism `(f^*(A ⊗ B))_x ≅ (f^* A)_x ⊗ (f^* B)_x`. -/
noncomputable def stalkComparisonEquiv :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    letI := stalkModule X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
    ↑(grpStalk X (pullbackSheaf f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B)))).val x) ≃ₗ[↑(ringStalk X x)]
      ↑(grpStalk X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x) :=
  letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  letI := stalkModule X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
  letI := stalkModule Y ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))).val (f.hom.base x)
  (pullbackStalkEquiv f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))) x).trans
    (((TensorProduct.AlgebraTensorModule.congr
            (LinearEquiv.refl ↑(ringStalk X x) ↑(ringStalk X x))
            (tensorStalkIso Y (f.hom.base x) A B)).trans
          (TensorProduct.AlgebraTensorModule.distribBaseChange
            ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x)
            ↑(grpStalk Y A.val (f.hom.base x)) ↑(grpStalk Y B.val (f.hom.base x)))).trans
      ((TensorProduct.congr (pullbackStalkEquiv f A x).symm
            (pullbackStalkEquiv f B x).symm).trans
        (tensorStalkIso X x (pullbackSheaf f A) (pullbackSheaf f B)).symm))

/-- The isomorphism `stalkComparisonEquiv` as a composition. -/
lemma stalkComparisonEquiv_apply
    (t : ↑(grpStalk X (pullbackSheaf f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B)))).val x)) :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    letI := stalkModule X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
    letI := stalkModule Y ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))).val (f.hom.base x)
    stalkComparisonEquiv f A B x t =
      (tensorStalkIso X x (pullbackSheaf f A) (pullbackSheaf f B)).symm
        (TensorProduct.congr (pullbackStalkEquiv f A x).symm (pullbackStalkEquiv f B x).symm
          (TensorProduct.AlgebraTensorModule.distribBaseChange
            ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x)
            ↑(grpStalk Y A.val (f.hom.base x)) ↑(grpStalk Y B.val (f.hom.base x))
            (TensorProduct.AlgebraTensorModule.congr
              (LinearEquiv.refl ↑(ringStalk X x) ↑(ringStalk X x))
              (tensorStalkIso Y (f.hom.base x) A B)
              (pullbackStalkEquiv f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B)))
                x t)))) :=
  rfl

/-- The isomorphism `stalkComparisonEquiv` sends the germ of `f^*(m ⊗ n)` to `f^* m ⊗ f^* n` on
germs. -/
lemma stalkComparisonEquiv_germ (V : Opens Y.carrier) (hx : f.hom.base x ∈ V)
    (m : A.val.obj (op V)) (n : B.val.obj (op V)) :
    stalkComparisonEquiv f A B x
        (grpGerm X (pullbackSheaf f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B)))).val x
          ((opensMap f).obj V) hx
          (pullbackUnit f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))) (op V)
            (toTensorSheafSection Y A B (op V) (m ⊗ₜ n)))) =
      grpGerm X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
        ((opensMap f).obj V) hx
        (toTensorSheafSection X (pullbackSheaf f A) (pullbackSheaf f B)
          (op ((opensMap f).obj V))
          (pullbackUnit f A (op V) m ⊗ₜ pullbackUnit f B (op V) n)) := by
  let _ : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  let := stalkModule Y ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))).val (f.hom.base x)
  rw [stalkComparisonEquiv_apply,
    pullbackStalkEquiv_germ f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))) x V hx
      (toTensorSheafSection Y A B (op V) (m ⊗ₜ n)),
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    tensorStalkIso_germ, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.congr_tmul, pullbackStalkEquiv_symm_one_tmul,
    pullbackStalkEquiv_symm_one_tmul]
  exact (LinearEquiv.symm_apply_eq _).2
    (tensorStalkIso_germ X x (pullbackSheaf f A) (pullbackSheaf f B) ((opensMap f).obj V) hx
      (pullbackUnit f A (op V) m) (pullbackUnit f B (op V) n)).symm

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B`. -/
noncomputable abbrev comparisonAt :
    pullbackSheaf f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))) ⟶
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf
        f B))) :=
  comparison f A B

/-- The homomorphism of stalks of `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B`. -/
noncomputable abbrev comparisonStalkMap :
    letI := stalkModule X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
    ↑(grpStalk X (pullbackSheaf f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B)))).val x) →ₗ[↑(ringStalk X x)]
      ↑(grpStalk X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x) :=
  stalkMapL X (pullbackSheaf f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B)))).val
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f
      B)))).val
    (comparisonAt f A B).val x

/-- The homomorphism `comparisonStalkMap` on the germ of `f^*(m ⊗ n)`. -/
lemma comparisonStalkMap_germ (V : Opens Y.carrier) (hx : f.hom.base x ∈ V)
    (m : A.val.obj (op V)) (n : B.val.obj (op V)) :
    comparisonStalkMap f A B x
        (grpGerm X (pullbackSheaf f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B)))).val x
          ((opensMap f).obj V) hx
          (pullbackUnit f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))) (op V)
            (toTensorSheafSection Y A B (op V) (m ⊗ₜ n)))) =
      grpGerm X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
        ((opensMap f).obj V) hx
        (toTensorSheafSection X (pullbackSheaf f A) (pullbackSheaf f B)
          (op ((opensMap f).obj V))
          (pullbackUnit f A (op V) m ⊗ₜ pullbackUnit f B (op V) n)) :=
  (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL_germ X
      (comparisonAt f A B).val x ((opensMap f).obj V) hx
      _).trans
    (congrArg
      (fun t ↦ grpGerm X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf
        f A))).obj ((pullbackSheaf f B)))).val x ((opensMap f).obj V) hx t)
      (comparison_pullbackUnit_unit_tmul f A B (op V) m n))

end StalkComparison

/-! ### Two extensionality principles -/

section Ext

/-- Two linear maps out of an extension of scalars are equal if they agree on the elements `1 ⊗ m`.
-/
lemma linearMap_ext_of_baseChange_generators {R S M N P : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] (e : N ≃ₗ[S] S ⊗[R] M) (l r : N →ₗ[S] P)
    (h : ∀ m : M, l (e.symm ((1 : S) ⊗ₜ[R] m)) = r (e.symm ((1 : S) ⊗ₜ[R] m))) : l = r := by
  have hc := (TensorProduct.isBaseChange R M S).algHom_ext (l ∘ₗ e.symm.toLinearMap)
    (r ∘ₗ e.symm.toLinearMap) h
  exact LinearMap.ext fun z ↦ by simpa using LinearMap.congr_fun hc (e z)

end Ext

/-! ### Invertibility -/

section Main

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A B : SheafOfModules.{u} (structureSheafRing Y))

/-- The map `(A ⊗ B)_{f x} ⟶ (f^*(A ⊗ B))_x`. -/
private noncomputable def tensorStalkToPullback (x : X.carrier) :
    ↑(grpStalk Y (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B).val (f.hom.base x)) →+
      ↑(grpStalk X (pullbackSheaf f (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B)).val x) :=
  letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  { toFun := fun w ↦ (pullbackStalkEquiv f (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u,
        u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B) x).symm
          ((1 : ↑(ringStalk X x)) ⊗ₜ[↑(ringStalk Y (f.hom.base x))] w)
    map_zero' := by simp
    map_add' := fun a b ↦ by simp only [TensorProduct.tmul_add, map_add] }

/-- The homomorphism of stalks of `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is `stalkComparisonEquiv`. -/
lemma comparisonStalkMap_eq (x : X.carrier) :
    letI := stalkModule X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
    comparisonStalkMap f A B x = (stalkComparisonEquiv f A B x).toLinearMap := by
  let _ : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  let := stalkModule X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
  let g := tensorStalkToPullback f A B x
  let l := (comparisonStalkMap f A B x).toAddMonoidHom.comp g
  let r := (stalkComparisonEquiv f A B x).toLinearMap.toAddMonoidHom.comp g
  have hlr : l = r := by
    refine addHom_ext_of_tensor_germ _ A B (f.hom.base x) l r fun U hz m n ↦ ?_
    have key := pullbackStalkEquiv_symm_one_tmul f
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))) x U hz
      (toTensorSheafSection Y A B (op U) (m ⊗ₜ n))
    exact (congrArg (comparisonStalkMap f A B x) key).trans
      (((comparisonStalkMap_germ f A B x U hz m n).trans
        (stalkComparisonEquiv_germ f A B x U hz m n).symm).trans
        (congrArg (stalkComparisonEquiv f A B x) key.symm))
  exact linearMap_ext_of_baseChange_generators
    (pullbackStalkEquiv f ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩).obj (A)).obj (B))) x) _ _
    fun w ↦ DFunLike.congr_fun hlr w

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is an isomorphism. -/
theorem comparison_isIso : IsIso (comparison f A B) := by
  refine ExtensionByZeroModules.isIso_of_stalk_isIso (structureRingSheaf X)
    (comparison f A B) fun x ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  let := stalkModule X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackSheaf f A))).obj ((pullbackSheaf f B)))).val x
  change Function.Bijective (comparisonStalkMap f A B x)
  rw [comparisonStalkMap_eq]
  exact (stalkComparisonEquiv f A B x).bijective

end Main

section Consequences

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The components of `DCAG.RingedSpace.comparisonNatTrans` are isomorphisms. -/
instance comparisonNatTrans_app_isIso
    (P : SheafOfModules.{u} (structureRingSheaf Y) ×
      SheafOfModules.{u} (structureRingSheaf Y)) :
    IsIso ((comparisonNatTrans f).app P) :=
  comparison_isIso f P.1 P.2

/-- The natural transformation `DCAG.RingedSpace.comparisonNatTrans` is an isomorphism. -/
instance comparisonNatTrans_isIso : IsIso (comparisonNatTrans f) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (comparisonNatTrans f)
    (fun pair ↦ comparison_isIso f pair.1 pair.2)

/-- The isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`, natural in `A` and `B`. -/
@[stacks 01CD]
noncomputable def comparisonBifunctorIso :
    Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨Y.presheaf, Y.IsSheaf⟩) ⋙ pullbackFunctor f ≅
      Functor.prod (pullbackFunctor f) (pullbackFunctor f) ⋙
        Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X.presheaf, X.IsSheaf⟩) :=
  comparisonIso f

end Consequences

end DCAG.RingedSpace
