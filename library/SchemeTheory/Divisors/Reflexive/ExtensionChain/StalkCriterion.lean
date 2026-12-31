/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Reflexive/ExtensionChain/StalkCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import SchemeTheory.Divisors.Reflexive.Basic

/-!
# The stalks of the dual of a module of finite presentation

Let `F` be an `𝒪_X`-module of finite presentation on a scheme `X`. The stalk of `F^∨` at `x` is the
dual of the `𝒪_{X,x}`-module `F_x` ([Stacks, Tag 01CP]).

## Main definitions

* `unitModuleStalkLinearEquiv`: the stalk of the unit module of `R` at `y` is `R_y`, as an
  `R_y`-module
* `dualStalkEquiv`: for `F` of finite presentation the stalk of `F^∨` at `x` is the `𝒪_{X,x}`-linear
  dual of the stalk of `F`

## Main results

* `dualStalkEquiv_germ`: the dual stalk comparison on germs: the germ of a local functional,
  evaluated at the germ of a local section, is the germ of the value

## References

* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.SheafOfModules.SheafHomStalk

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

/-! ### The stalk of the structure sheaf as a module over itself -/

/-- The unit module of a presheaf of commutative rings, as a presheaf of modules. -/
public abbrev unitModulePresheaf {Y : TopCat.{u}} (R : Y.Presheaf CommRingCat.{u}) :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.unit (R ⋙ forget₂ CommRingCat RingCat)

/-- The stalk of the unit module of `R` is the stalk of `R`, as abelian groups. -/
public def unitModuleStalkAddEquiv {Y : TopCat.{u}} (R : Y.Presheaf CommRingCat.{u}) (y : Y) :
    TopCat.Presheaf.stalk (C := Ab.{u}) (unitModulePresheaf R).presheaf y ≃+ R.stalk y :=
  (preservesColimitIso
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((TopologicalSpace.OpenNhds.inclusion y).op ⋙ R)).symm.addCommGroupIsoToAddEquiv

/-- The comparison of stalks of the unit module sends a germ to the corresponding germ. -/
public lemma unitModuleStalkAddEquiv_germ {Y : TopCat.{u}} (R : Y.Presheaf CommRingCat.{u}) (y : Y)
    (U : Opens Y) (hy : y ∈ U) (r : R.obj (.op U)) :
    unitModuleStalkAddEquiv R y (TopCat.Presheaf.germ (unitModulePresheaf R).presheaf U y hy r)
      = R.germ U y hy r :=
  congrArg (fun f : AddCommGrpCat.of (R.obj (.op U)) ⟶ AddCommGrpCat.of (R.stalk y) ↦ f r)
    (ι_preservesColimitIso_inv
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((TopologicalSpace.OpenNhds.inclusion y).op ⋙ R) (.op ⟨U, hy⟩))

/-- The comparison of stalks of the unit module is linear on germs. -/
public lemma unitModuleStalkAddEquiv_germ_smul {Y : TopCat.{u}} (R : Y.Presheaf CommRingCat.{u})
    (y : Y) (U : Opens Y) (hy : y ∈ U) (r s : R.obj (.op U)) :
    unitModuleStalkAddEquiv R y
        (TopCat.Presheaf.germ (unitModulePresheaf R).presheaf U y hy
          (r • (s : ((unitModulePresheaf R).obj (.op U)))))
      = R.germ U y hy r • unitModuleStalkAddEquiv R y
          (TopCat.Presheaf.germ (unitModulePresheaf R).presheaf U y hy s) := by
  rw [unitModuleStalkAddEquiv_germ,
    show (r • (s : ((unitModulePresheaf R).obj (.op U))) : ((unitModulePresheaf R).obj (.op U)))
      = ((r * s : R.obj (.op U)) : ((unitModulePresheaf R).obj (.op U))) from rfl,
    unitModuleStalkAddEquiv_germ]
  exact map_mul (R.germ U y hy).hom r s

/-- The stalk of the unit module of `R` at `y` is `R_y`, as an `R_y`-module. -/
public def unitModuleStalkLinearEquiv {Y : TopCat.{u}} (R : Y.Presheaf CommRingCat.{u}) (y : Y) :
    TopCat.Presheaf.stalk (C := Ab.{u}) (unitModulePresheaf R).presheaf y ≃ₗ[R.stalk y]
      R.stalk y := by
  refine { unitModuleStalkAddEquiv R y with map_smul' := ?_ }
  intro r m
  change unitModuleStalkAddEquiv R y (r • m) = r • unitModuleStalkAddEquiv R y m
  obtain ⟨U, hyU, a, rfl⟩ := R.exists_germ_eq r
  obtain ⟨V, hyV, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq (unitModulePresheaf R).presheaf m
  have hyUV : y ∈ U ⊓ V := ⟨hyU, hyV⟩
  have h1 : U ⊓ V ≤ U := inf_le_left
  have h2 : U ⊓ V ≤ V := inf_le_right
  rw [← R.germ_res_apply (homOfLE h1) y hyUV a,
    ← TopCat.Presheaf.germ_res_apply (unitModulePresheaf R).presheaf (homOfLE h2) y hyUV b,
    ← PresheafOfModules.germ_smul (unitModulePresheaf R) y (U ⊓ V) hyUV
      (R.map (homOfLE h1).op a) ((unitModulePresheaf R).presheaf.map (homOfLE h2).op b)]
  exact unitModuleStalkAddEquiv_germ_smul R y (U ⊓ V) hyUV (R.map (homOfLE h1).op a)
    ((unitModulePresheaf R).presheaf.map (homOfLE h2).op b)

/-- On germs, the identification of the stalk of the unit module with the stalk of `R` is the
identity on germs of sections. -/
public lemma unitModuleStalkLinearEquiv_germ {Y : TopCat.{u}}
    (R : Y.Presheaf CommRingCat.{u}) (y : Y)
    (U : Opens Y) (hy : y ∈ U) (r : R.obj (.op U)) :
    unitModuleStalkLinearEquiv R y (TopCat.Presheaf.germ (unitModulePresheaf R).presheaf U y hy r)
      = R.germ U y hy r :=
  unitModuleStalkAddEquiv_germ R y U hy r

/-! ### The dual sheaf as an internal hom, and its stalks -/

variable {X : Scheme.{u}}

/-- The dual `F^∨ = SheafHom(F, 𝒪_X)`, as a `SheafHom`. -/
@[sga "3 III 0.6"]
public def dualSheafHom (F : X.Modules) :
    SheafHom X.sheaf F (SheafOfModules.unit (structureSheaf X.sheaf)) where
  obj := dualSheaf F
  sectionsEquiv U := by
    change ((restrFun X.sheaf.obj U).obj F.val ⟶
      (restrFun X.sheaf.obj U).obj (SheafOfModules.unit (structureSheaf X.sheaf)).val) ≃+
        (F.over U ⟶ (SheafOfModules.unit (structureSheaf X.sheaf)).over U)
    let e : (F.over U ⟶ (SheafOfModules.unit (structureSheaf X.sheaf)).over U) ≃
        ((restrFun X.sheaf.obj U).obj F.val ⟶
          (restrFun X.sheaf.obj U).obj (SheafOfModules.unit (structureSheaf X.sheaf)).val) :=
      (SheafOfModules.fullyFaithfulForget ((structureSheaf X.sheaf).over U)).homEquiv
        (X := F.over U) (Y := (SheafOfModules.unit (structureSheaf X.sheaf)).over U)
    exact
      { toFun := e.symm
        invFun := e
        left_inv := e.apply_symm_apply
        right_inv := e.symm_apply_apply
        map_add' := fun f g => e.injective ((e.apply_symm_apply _).trans
          (congrArg₂ (· + ·) (e.apply_symm_apply f) (e.apply_symm_apply g)).symm) }
  restrict_natural := by
    intro U V hVU s W hWV m
    change ((homRestr X.sheaf.obj F.val
      (SheafOfModules.unit (structureSheaf X.sheaf)).val (homOfLE hVU) s).app
        (op (Over.mk (homOfLE hWV)))) m = _
    rfl
  smul_natural := by
    intro U r s W hWU m
    change ((smulHom X.sheaf.obj F.val
      (SheafOfModules.unit (structureSheaf X.sheaf)).val U r s).app
        (op (Over.mk (homOfLE hWU)))) m = _
    rfl

/-- Postcomposition with a linear equivalence, as a linear equivalence of modules of linear
maps. -/
public def postcompLinearEquiv {R M N P : Type*} [CommSemiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (e : N ≃ₗ[R] P) :
    (M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] P) where
  toFun f := e.toLinearMap.comp f
  invFun f := e.symm.toLinearMap.comp f
  left_inv f := by ext m; simp
  right_inv f := by ext m; simp
  map_add' f g := by ext m; simp
  map_smul' r f := by ext m; simp

/-- The stalk of the structure sheaf of a scheme, read as the stalk of the unit module. -/
public abbrev structStalk (X : Scheme.{u}) (x : X) : Ab.{u} :=
  TopCat.Presheaf.stalk (C := Ab.{u}) (unitModulePresheaf X.presheaf).presheaf x

/-- The stalk of the structure sheaf, as a module over itself. -/
public def structStalkLinearEquiv (X : Scheme.{u}) (x : X) :
    structStalk X x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
  unitModuleStalkLinearEquiv X.presheaf x

/-- The identification of the stalk of the structure sheaf with itself is the identity on
germs. -/
public lemma structStalkLinearEquiv_germ (X : Scheme.{u}) (x : X) (U : X.Opens) (hx : x ∈ U)
    (r : Γ(X, U)) :
    structStalkLinearEquiv X x
        (TopCat.Presheaf.germ (unitModulePresheaf X.presheaf).presheaf U x hx r)
      = X.presheaf.germ U x hx r :=
  unitModuleStalkLinearEquiv_germ X.presheaf x U hx r

/-- For `F` of finite presentation the stalk of `F^∨` at `x` is the `𝒪_{X,x}`-linear dual of the
stalk of `F` ([Stacks, Tag 01CP]). -/
public def dualStalkEquiv (F : X.Modules) [F.IsFinitePresentation] (x : X) :
    (dualSheaf F).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      Module.Dual (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  letI e₀ : (dualSheaf F).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (F.presheaf.stalk x →ₗ[X.presheaf.stalk x] structStalk X x) :=
    (sheafHomStalkLinearEquivOfFinitePresentation (dualSheafHom F) x).equiv
  e₀.trans (postcompLinearEquiv (structStalkLinearEquiv X x))

/-- The value of `dualStalkEquiv` in terms of the comparison of the stalk of a sheaf-hom with the
homomorphisms of stalks. -/
public lemma dualStalkEquiv_apply (F : X.Modules) [F.IsFinitePresentation] (x : X)
    (sigma : (dualSheaf F).presheaf.stalk x) (m : F.presheaf.stalk x) :
    dualStalkEquiv F x sigma m =
      structStalkLinearEquiv X x
        ((sheafHomStalkLinearEquivOfFinitePresentation (dualSheafHom F) x).equiv sigma m) :=
  rfl

/-- The dual stalk comparison on germs: the germ of a local functional, evaluated at the germ
of a local section, is the germ of the value. -/
public lemma dualStalkEquiv_germ (F : X.Modules) [F.IsFinitePresentation] (x : X)
    (U : X.Opens) (hx : x ∈ U) (t : Γ(dualSheaf F, U)) (m : Γ(F, U)) :
    dualStalkEquiv F x
        (TopCat.Presheaf.germ (C := Ab.{u}) (dualSheaf F).val.presheaf U x hx t)
        (TopCat.Presheaf.germ (C := Ab.{u}) F.val.presheaf U x hx m)
      = X.presheaf.germ U x hx (dualPairing F t (Over.mk (𝟙 U)) m) :=
  (dualStalkEquiv_apply F x _ _).trans
    ((congrArg (structStalkLinearEquiv X x)
        ((sheafHomStalkLinearEquivOfFinitePresentation (dualSheafHom F) x).germ_apply
          U hx t m)).trans
      (structStalkLinearEquiv_germ X x U hx (dualPairing F t (Over.mk (𝟙 U)) m)))

end DCAG.AlgebraicGeometry.ReflexiveModules
