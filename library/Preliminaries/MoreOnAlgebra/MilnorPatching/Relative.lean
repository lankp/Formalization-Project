/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MilnorPatching/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.ExtendScalarsComp

/-!
# Base change of modules along a pushout square of rings

For a pushout square of commutative rings `R → S`, `R → T`, `S → U`, `T → U` and an `S`-module `M`
the `T`-modules `U ⊗[S] M` and `T ⊗[R] M` are isomorphic.  The square is given by ring
homomorphisms, not by algebra structures, so that it applies to morphisms of `CommRingCat`.

## Main definitions

* `MilnorPatching.IsPushoutSquare`: a commutative square of ring homomorphisms is a pushout.
* `MilnorPatching.pushoutBaseChange`: extension of scalars along `S → U` and then restriction along
  `T → U` is restriction along `R → S` and then extension along `R → T`.

## Main results

* `MilnorPatching.tensorPushout`: the square of a tensor product is a pushout.
-/

@[expose] public section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe uR uS uT uU w

namespace MilnorPatching

section

variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  (f : R →+* S) (g : R →+* T) (h : S →+* U) (i : T →+* U)
  (comm : h.comp f = i.comp g)

/-- A commutative square of ring homomorphisms is a pushout, in the sense of
`Algebra.IsPushout`. -/
def IsPushoutSquare (_comm : h.comp f = i.comp g) : Prop :=
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R T := g.toAlgebra
  letI : Algebra S U := h.toAlgebra
  letI : Algebra T U := i.toAlgebra
  letI : Algebra R U := (h.comp f).toAlgebra
  ∃ (_hs : IsScalarTower R S U) (_ht : IsScalarTower R T U), Algebra.IsPushout R T S U

/-- For a pushout square the `T`-modules `U ⊗[S] M` and `T ⊗[R] M` are isomorphic. -/
noncomputable def pushoutBaseChangeIso (hp : IsPushoutSquare f g h i comm)
    (M : ModuleCat.{max w uR uS uT uU} S) :
    (ModuleCat.restrictScalars i).obj ((ModuleCat.extendScalars h).obj M) ≅
      (ModuleCat.extendScalars g).obj ((ModuleCat.restrictScalars f).obj M) := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R T := g.toAlgebra
  letI : Algebra S U := h.toAlgebra
  letI : Algebra T U := i.toAlgebra
  letI : Algebra R U := (h.comp f).toAlgebra
  haveI : IsScalarTower R S U := hp.1
  haveI : IsScalarTower R T U := hp.2.1
  haveI : Algebra.IsPushout R T S U := hp.2.2
  letI : Module R M := Module.compHom M f
  haveI : IsScalarTower R S M := .of_algebraMap_smul fun _ _ ↦ rfl
  exact (Algebra.IsPushout.cancelBaseChange R T S U M).toModuleIso

/-- The inverse of `pushoutBaseChangeIso` sends `t ⊗ m` to `i t ⊗ m`. -/
lemma pushoutBaseChangeIso_inv_tmul (hp : IsPushoutSquare f g h i comm)
    (M : ModuleCat.{max w uR uS uT uU} S) (t : T) (m : M) :
    (pushoutBaseChangeIso f g h i comm hp M).inv (t ⊗ₜ[R,g] m) = i t ⊗ₜ[S,h] m := by
  let : Algebra R S := f.toAlgebra
  let : Algebra R T := g.toAlgebra
  let : Algebra S U := h.toAlgebra
  let : Algebra T U := i.toAlgebra
  let : Algebra R U := (h.comp f).toAlgebra
  have : IsScalarTower R S U := hp.1
  have : IsScalarTower R T U := hp.2.1
  have : Algebra.IsPushout R T S U := hp.2.2
  let : Module R M := Module.compHom M f
  have : IsScalarTower R S M := .of_algebraMap_smul fun _ _ ↦ rfl
  exact Algebra.IsPushout.cancelBaseChange_symm_tmul R T S U M t m

/-- For a pushout square, extension of scalars along `S → U` and then restriction along `T → U` is
isomorphic to restriction along `R → S` and then extension along `R → T`. -/
noncomputable def pushoutBaseChange (hp : IsPushoutSquare f g h i comm) :
    ModuleCat.extendScalars.{_, _, max w uR uS uT uU} h ⋙ ModuleCat.restrictScalars i ≅
      ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars g :=
  (NatIso.ofComponents (fun M ↦ (pushoutBaseChangeIso f g h i comm hp M).symm) fun {M N} φ ↦ by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ _ hx hy).trans (map_add _ x y).symm)
    | tmul t m =>
      refine (pushoutBaseChangeIso_inv_tmul f g h i comm hp N t (φ m)).trans ?_
      exact (congrArg ((ModuleCat.extendScalars h).map φ)
        (pushoutBaseChangeIso_inv_tmul f g h i comm hp M t m)).symm).symm

end

/-- A pushout square of algebras is a pushout square of ring homomorphisms. -/
lemma algebraMap_isPushoutSquare {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [Algebra R S] [Algebra R T] [Algebra R U]
    [Algebra S U] [Algebra T U] [IsScalarTower R S U] [IsScalarTower R T U]
    [Algebra.IsPushout R T S U] :
    IsPushoutSquare (algebraMap R S) (algebraMap R T) (algebraMap S U) (algebraMap T U)
      ((IsScalarTower.algebraMap_eq R S U).symm.trans (IsScalarTower.algebraMap_eq R T U)) := by
  unfold IsPushoutSquare
  rw [← IsScalarTower.algebraMap_eq R S U, toAlgebra_algebraMap, toAlgebra_algebraMap,
    toAlgebra_algebraMap, toAlgebra_algebraMap, toAlgebra_algebraMap]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The square of `R → S`, `R → T` and the tensor product `S ⊗[R] T` is a pushout. -/
lemma tensorPushout {R : Type uR} {S : Type uS} {T : Type uT} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] :
    IsPushoutSquare (algebraMap R S) (algebraMap R T)
      (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T)
      Algebra.TensorProduct.includeRight.toRingHom
      (RingHom.ext fun r ↦ Algebra.TensorProduct.tmul_one_eq_one_tmul r) := by
  let : Algebra T (S ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  exact algebraMap_isPushoutSquare (R := R) (S := S) (T := T) (U := S ⊗[R] T)

end MilnorPatching
