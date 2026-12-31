/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/ExtendScalarsBijectiveOfModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Bijectivity of an extended map over isomorphic rings

Let `φ : A →+* A'` be a ring map, `M` an `A`-module, `P` an `A'`-module and `u : M ⟶ P` an
`A`-linear map. It extends to `A' ⊗_A M ⟶ P`, `b ⊗ m ↦ b • u m`. This map is bijective if the
corresponding map is for isomorphic rings `R ⟶ R'` and semilinearly isomorphic modules.

## Main results

* `DCAG.ModuleCat.bijective_extendScalars_homEquiv_symm_of_model`: this statement.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace DCAG.ModuleCat

universe v

variable {A A' : Type v} [CommRing A] [CommRing A'] (φ : A →+* A')
    {M : _root_.ModuleCat.{v} A} {P : _root_.ModuleCat.{v} A'}
    (u : M ⟶ (_root_.ModuleCat.restrictScalars φ).obj P)
    {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    {Mc Pc : Type*} [AddCommGroup Mc] [Module R Mc] [AddCommGroup Pc] [Module R' Pc]
    (eR : R ≃+* A) (eR' : R' ≃+* A')
    (hcomp : ∀ r : R, φ (eR r) = eR' (algebraMap R R' r))
    (eM : Mc ≃+ M) (heM : ∀ (r : R) (x : Mc), eM (r • x) = eR r • eM x)

/-- The additive map `m ↦ 1 ⊗ m`. -/
abbrev extendScalarsUnit : M →+ (_root_.ModuleCat.extendScalars φ).obj M :=
  (((_root_.ModuleCat.extendRestrictScalarsAdj φ).unit.app M).hom : _ →ₗ[A] _).toAddMonoidHom

/-- We have `1 ⊗ (t • m) = φ t • (1 ⊗ m)`. -/
theorem extendScalarsUnit_smul (t : A) (m : M) :
    extendScalarsUnit φ (t • m) = φ t • extendScalarsUnit φ m :=
  ((_root_.ModuleCat.extendRestrictScalarsAdj φ).unit.app M).hom.map_smul t m

/-- We have `b • (1 ⊗ m) = b ⊗ m`. -/
theorem smul_extendScalarsUnit (b : A') (m : M) :
    b • extendScalarsUnit φ m = (b ⊗ₜ[A, φ] m : (_root_.ModuleCat.extendScalars φ).obj M) :=
  (_root_.ModuleCat.ExtendScalars.smul_tmul φ b 1 m).trans
    (congrArg (fun t ↦ (t ⊗ₜ[A, φ] m : (_root_.ModuleCat.extendScalars φ).obj M)) (mul_one b))

/-- The additive map `R' ⊗_R Mc ⟶ A' ⊗_A M` induced by `eR'` and `eM`. -/
def modelTensorToExtendScalars :
    R' ⊗[R] Mc →+ (_root_.ModuleCat.extendScalars φ).obj M :=
  TensorProduct.liftAddHom
    { toFun := fun a ↦
        { toFun := fun x ↦ eR' a • extendScalarsUnit φ (eM x)
          map_zero' := by rw [map_zero, map_zero, smul_zero]
          map_add' := fun x y ↦ by rw [map_add, map_add, smul_add] }
      map_zero' := AddMonoidHom.ext fun x ↦ by
        change eR' 0 • extendScalarsUnit φ (eM x) = 0
        rw [map_zero, zero_smul]
      map_add' := fun a b ↦ AddMonoidHom.ext fun x ↦ by
        change eR' (a + b) • extendScalarsUnit φ (eM x) =
          eR' a • extendScalarsUnit φ (eM x) + eR' b • extendScalarsUnit φ (eM x)
        rw [map_add, add_smul] }
    fun r a x ↦ by
      change eR' (r • a) • extendScalarsUnit φ (eM x) = eR' a • extendScalarsUnit φ (eM (r • x))
      rw [heM, extendScalarsUnit_smul, smul_smul, Algebra.smul_def, map_mul, ← hcomp, mul_comm]

/-- The map `modelTensorToExtendScalars` is surjective. -/
theorem surjective_modelTensorToExtendScalars :
    Function.Surjective (modelTensorToExtendScalars φ eR eR' hcomp eM heM) := by
  intro w
  refine TensorProduct.inductionOn
    (motive := fun w ↦ ∃ z, modelTensorToExtendScalars φ eR eR' hcomp eM heM z = w) w
    (fun b m ↦ ⟨eR'.symm (show A' from b) ⊗ₜ[R] eM.symm m, ?_⟩) ?_
  · exact (congrArg₂ (fun (t : A') (y : M) ↦ t • extendScalarsUnit φ y)
      (eR'.apply_symm_apply _) (eM.apply_symm_apply m)).trans (smul_extendScalarsUnit φ b m)
  · rintro w₁ w₂ ⟨z₁, e₁⟩ ⟨z₂, e₂⟩
    exact ⟨z₁ + z₂, (map_add _ _ _).trans (congrArg₂ (· + ·) e₁ e₂)⟩

/-- The extension of `u` sends `1 ⊗ m` to `u m`. -/
theorem extendScalars_homEquiv_symm_extendScalarsUnit (m : M) :
    (((_root_.ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm u).hom
        (extendScalarsUnit φ m) = u m :=
  congrArg (fun f : M ⟶ (_root_.ModuleCat.restrictScalars φ).obj P ↦ f m)
    (((_root_.ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).apply_symm_apply u)

include hcomp heM in
/-- The map `A' ⊗_A M ⟶ P`, `b ⊗ m ↦ b • u m`, is bijective if the corresponding map `c : R' ⊗_R Mc
⟶ Pc` is, for compatible isomorphisms of `R`, `R'`, `Mc` and `Pc` with `A`, `A'`, `M` and `P`. -/
theorem bijective_extendScalars_homEquiv_symm_of_model
    (eP : P ≃+ Pc) (heP : ∀ (a : R') (p : P), eP (eR' a • p) = a • eP p)
    (c : R' ⊗[R] Mc → Pc) (hcadd : ∀ z w, c (z + w) = c z + c w)
    (hc : ∀ (a : R') (x : Mc), c (a ⊗ₜ[R] x) = a • eP (u (eM x)))
    (hcb : Function.Bijective c) :
    Function.Bijective
      (((_root_.ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm u).hom := by
  set U := (((_root_.ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm u).hom
  set T := modelTensorToExtendScalars φ eR eR' hcomp eM heM
  have hstep : ∀ z, eP (U (T z)) = c z := by
    intro z
    refine TensorProduct.inductionOn (motive := fun z ↦ eP (U (T z)) = c z) z ?_ ?_
    · intro a x
      refine Eq.trans ?_ ((heP a _).trans (hc a x).symm)
      refine congrArg eP ((map_smul U (eR' a) (extendScalarsUnit φ (eM x))).trans ?_)
      exact congrArg (eR' a • ·) (extendScalars_homEquiv_symm_extendScalarsUnit φ u (eM x))
    · intro z w hz hw
      rw [map_add, map_add, map_add, hz, hw, hcadd]
  have hsurj := surjective_modelTensorToExtendScalars φ eR eR' hcomp eM heM
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨zx, rfl⟩ := hsurj x
    obtain ⟨zy, rfl⟩ := hsurj y
    exact congrArg T (hcb.injective ((hstep zx).symm.trans ((congrArg eP hxy).trans (hstep zy))))
  · obtain ⟨z, hz⟩ := hcb.surjective (eP y)
    exact ⟨T z, eP.injective ((hstep z).trans hz)⟩

end DCAG.ModuleCat

end
