/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/ModuleMapSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits

public import Preliminaries.CommutativeAlgebra.SpreadingOut.ColimitSystem

/-!
# Maps of finitely presented modules at a finite stage

Let `S` be the colimit of a directed system of rings `B_λ`.

## Main results

* `SpreadingOut.exists_module_map_system_of_isColimit`: a map `M → N` of finitely presented
  `S`-modules is the colimit of maps `M_λ → N_λ` of finite `B_λ`-modules, with
  `M_μ = M_λ ⊗_{B_λ} B_μ` and `N_μ = N_λ ⊗_{B_λ} B_μ`.
* `SpreadingOut.injective_of_forall_exists_ge_injective`: a colimit of maps of modules is injective
  if they are injective at cofinally many stages.
* `RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module_map`: for a local
  homomorphism `R → S` of local rings, essentially of finite presentation, a map of finitely
  presented `S`-modules is the colimit of maps of finite modules over a directed system of local
  homomorphisms `A_λ → B_λ` of local rings essentially of finite type over `ℤ`.
-/

@[expose] public section

universe u

open CategoryTheory Limits DCAG.SpreadingOut.LocalModuleSystem
open scoped TensorProduct

namespace SpreadingOut

open DCAG.FinitePresentation.ColimitDescent

attribute [local instance] algebraStage

section

variable {Λ : Type u} [Preorder Λ] (B : Λ ⥤ CommRingCat.{u}) (l : Λ) {P Q : Type u}
  [AddCommGroup P] [Module (B.obj l) P] [AddCommGroup Q] [Module (B.obj l) Q]

/-- The maps `B_i ⊗ P → B_i ⊗ Q` induced by a map `P → Q` over the stage `l`. -/
noncomputable def tensorSystemMap (w : P →ₗ[B.obj l] Q) :
    tensorSystem B l P ⟶ tensorSystem B l Q where
  app i := AddCommGrpCat.ofHom (w.baseChange (B.obj i.1)).toAddMonoidHom
  naturality _ _ h := by
    ext x
    exact (transMod_baseChange (stageMap B l) w (leOfHom h) x).symm

end

private theorem cancelBaseChange_one_tmul {A C S X : Type*} [CommRing A] [CommRing C]
    [CommRing S] [Algebra A C] [Algebra A S] [Algebra C S] [IsScalarTower A C S] [AddCommGroup X]
    [Module A X] (x : C ⊗[A] X) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange A C S S X (1 ⊗ₜ x) =
      (IsScalarTower.toAlgHom A C S).toLinearMap.rTensor X x := by
  induction x using TensorProduct.inductionOn with
  | tmul c p => simp [Algebra.smul_def]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Let `P` and `Q` be `A`-modules and `C` an `A`-algebra. If a map `S ⊗ P → S ⊗ Q` comes from
`w : C ⊗ P → C ⊗ Q`, it is the base change of `w` along `C → S`. -/
private theorem exists_equiv_of_canonical_lift {A C S P Q M N : Type*} [CommRing A] [CommRing C]
    [CommRing S] [Algebra A C] [Algebra A S] [Algebra C S] [IsScalarTower A C S] [AddCommGroup P]
    [Module A P] [AddCommGroup Q] [Module A Q] [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] (e : S ⊗[A] P ≃ₗ[S] M) (e' : S ⊗[A] Q ≃ₗ[S] N) (u : M →ₗ[S] N)
    (w : C ⊗[A] P →ₗ[C] C ⊗[A] Q)
    (hw : ∀ x, u (e ((IsScalarTower.toAlgHom A C S).toLinearMap.rTensor P x)) =
      e' ((IsScalarTower.toAlgHom A C S).toLinearMap.rTensor Q (w x))) :
    ∃ (f : S ⊗[C] (C ⊗[A] P) ≃ₗ[S] M) (f' : S ⊗[C] (C ⊗[A] Q) ≃ₗ[S] N),
      ∀ y, u (f y) = f' (w.baseChange S y) := by
  refine ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange A C S S P ≪≫ₗ e,
    TensorProduct.AlgebraTensorModule.cancelBaseChange A C S S Q ≪≫ₗ e', fun y ↦ ?_⟩
  induction y using TensorProduct.inductionOn with
  | tmul s x =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
      map_smul, LinearMap.baseChange_tmul]
    exact congrArg (s • ·) ((congrArg (fun z ↦ u (e z)) (cancelBaseChange_one_tmul x)).trans
      ((hw x).trans (congrArg e' (cancelBaseChange_one_tmul (w x)).symm)))
  | add y z hy hz => simp only [map_add, hy, hz]

variable {S M N : Type u} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N]
  [Module S N] {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
  {B : Λ ⥤ CommRingCat.{u}} (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))

/-- Two finitely presented `S`-modules are base changes of finitely presented modules over a common
stage. -/
private theorem exists_stage_tensorProduct_equiv₂ (hσ : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (M N : Type u) [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [Module.FinitePresentation S M] [Module.FinitePresentation S N] :
    ∃ (l : Λ) (P Q : Type u) (_ : AddCommGroup P) (_ : Module (B.obj l) P) (_ : AddCommGroup Q)
      (_ : Module (B.obj l) Q) (_ : Module.FinitePresentation (B.obj l) P)
      (_ : Module.FinitePresentation (B.obj l) Q),
        letI := algebraColimit l σ
        Nonempty (S ⊗[B.obj l] P ≃ₗ[S] M) ∧ Nonempty (S ⊗[B.obj l] Q ≃ₗ[S] N) := by
  obtain ⟨l, P, _, _, _, ⟨e⟩⟩ := exists_stage_tensorProduct_equiv σ hσ M
  obtain ⟨l', Q, _, _, _, ⟨e'⟩⟩ := exists_stage_tensorProduct_equiv σ hσ N
  obtain ⟨m, h, h'⟩ := directed_of (· ≤ ·) l l'
  let := algebraColimit l σ
  let := algebraColimit l' σ
  let := algebraColimit m σ
  let := algebraStage B l ⟨m, h⟩
  let := algebraStage B l' ⟨m, h'⟩
  have : IsScalarTower (B.obj l) (B.obj m) S :=
    .of_algebraMap_eq fun x ↦ ((stageLeg l σ ⟨m, h⟩).commutes x).symm
  have : IsScalarTower (B.obj l') (B.obj m) S :=
    .of_algebraMap_eq fun x ↦ ((stageLeg l' σ ⟨m, h'⟩).commutes x).symm
  exact ⟨m, B.obj m ⊗[B.obj l] P, B.obj m ⊗[B.obj l'] Q, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange (B.obj l) (B.obj m) S S P ≪≫ₗ e⟩,
    ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange (B.obj l') (B.obj m) S S Q ≪≫ₗ e'⟩⟩

/-- A map of finitely presented `S`-modules is the base change of a map of finite modules over some
stage. -/
theorem exists_stage_linearMap [Module.FinitePresentation S M]
    [Module.FinitePresentation S N] (hσ : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (u : M →ₗ[S] N) :
    ∃ (l : Λ) (P Q : Type u) (_ : AddCommGroup P) (_ : Module (B.obj l) P) (_ : AddCommGroup Q)
      (_ : Module (B.obj l) Q) (_ : Module.Finite (B.obj l) P) (_ : Module.Finite (B.obj l) Q),
        letI := algebraColimit l σ
        ∃ (e : S ⊗[B.obj l] P ≃ₗ[S] M) (e' : S ⊗[B.obj l] Q ≃ₗ[S] N) (w : P →ₗ[B.obj l] Q),
          ∀ x, u (e x) = e' (w.baseChange S x) := by
  obtain ⟨l, P, Q, _, _, _, _, _, _, ⟨e⟩, ⟨e'⟩⟩ := exists_stage_tensorProduct_equiv₂ σ hσ M N
  let := algebraColimit l σ
  have : Nonempty {x : Λ // l ≤ x} := ⟨⟨l, le_rfl⟩⟩
  have : IsDirected {x : Λ // l ≤ x} (· ≤ ·) := isDirected_tail l
  obtain ⟨i, w, hw⟩ := exists_baseChange_lift (stageMap B l) (stageLeg l σ)
    ⟨stageMap_self B l, fun _ _ _ h h' x ↦ stageMap_stageMap B l h h' x⟩ (stageLeg_stageMap l σ)
    (isModuleColimit_stage l Q σ hσ) ‹Module.FinitePresentation (B.obj l) P›
    (e'.symm.toLinearMap ∘ₗ u ∘ₗ e.toLinearMap)
  let := algebraColimit i.1 σ
  have : IsScalarTower (B.obj l) (B.obj i.1) S :=
    .of_algebraMap_eq fun x ↦ ((stageLeg l σ i).commutes x).symm
  obtain ⟨f, f', hf⟩ := exists_equiv_of_canonical_lift (C := B.obj i.1) e e' u w
    fun x ↦ (e'.symm_apply_eq.1 (LinearMap.congr_fun hw x) :)
  exact ⟨i.1, B.obj i.1 ⊗[B.obj l] P, B.obj i.1 ⊗[B.obj l] Q, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, f, f', w, hf⟩

/-- Let `S` be the colimit of a directed system of rings `B_λ` and let `u : M → N` be a map of
finitely presented `S`-modules. Then there is a stage `l` such that for `λ ≥ l` there are finite
`B_λ`-modules `M_λ`, `N_λ` and `B_λ`-linear maps `u_λ : M_λ → N_λ` with `colim M_λ = M`,
`colim N_λ = N` and `colim u_λ = u`, both module systems being cartesian: `M_μ = M_λ ⊗_{B_λ} B_μ`
and `N_μ = N_λ ⊗_{B_λ} B_μ`. -/
theorem exists_module_map_system_of_isColimit [Module.FinitePresentation S M]
    [Module.FinitePresentation S N]
    {Λ₀ : Type u} [Preorder Λ₀] [Nonempty Λ₀] [IsDirected Λ₀ (· ≤ ·)]
    (B₀ : Λ₀ ⥤ CommRingCat.{u}) (σ₀ : B₀ ⟶ (Functor.const Λ₀).obj (CommRingCat.of S))
    (hσ₀ : IsColimit (Cocone.mk (CommRingCat.of S) σ₀)) (u : M →ₗ[S] N) :
    ∃ (l : Λ₀) (MF NF : {x : Λ₀ // l ≤ x} ⥤ AddCommGrpCat.{u})
      (_ : ∀ i, Module ((tailFunctor l ⋙ B₀).obj i) (MF.obj i))
      (_ : ∀ i, Module ((tailFunctor l ⋙ B₀).obj i) (NF.obj i))
      (hsmulM : ∀ ⦃i j : {x : Λ₀ // l ≤ x}⦄ (h : i ⟶ j)
          (b : (tailFunctor l ⋙ B₀).obj i) (m : MF.obj i),
        MF.map h (b • m) = (tailFunctor l ⋙ B₀).map h b • MF.map h m)
      (hsmulN : ∀ ⦃i j : {x : Λ₀ // l ≤ x}⦄ (h : i ⟶ j)
          (b : (tailFunctor l ⋙ B₀).obj i) (m : NF.obj i),
        NF.map h (b • m) = (tailFunctor l ⋙ B₀).map h b • NF.map h m)
      (μ : MF ⟶ (Functor.const {x : Λ₀ // l ≤ x}).obj (AddCommGrpCat.of M))
      (ν : NF ⟶ (Functor.const {x : Λ₀ // l ≤ x}).obj (AddCommGrpCat.of N))
      (_ : IsColimit (Cocone.mk (AddCommGrpCat.of M) μ))
      (_ : IsColimit (Cocone.mk (AddCommGrpCat.of N) ν))
      (us : MF ⟶ NF),
      (∀ (i : {x : Λ₀ // l ≤ x}) (b : (tailFunctor l ⋙ B₀).obj i) (m : MF.obj i),
        (μ.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M)
          ((Functor.whiskerLeft (tailFunctor l) σ₀).app i b) (μ.app i m)) ∧
      (∀ (i : {x : Λ₀ // l ≤ x}) (b : (tailFunctor l ⋙ B₀).obj i) (m : NF.obj i),
        (ν.app i (b • m) : N) = HSMul.hSMul (α := S) (β := N)
          ((Functor.whiskerLeft (tailFunctor l) σ₀).app i b) (ν.app i m)) ∧
      (∀ i, Module.Finite ((tailFunctor l ⋙ B₀).obj i) (MF.obj i)) ∧
      (∀ i, Module.Finite ((tailFunctor l ⋙ B₀).obj i) (NF.obj i)) ∧
      (∀ ⦃i j : {x : Λ₀ // l ≤ x}⦄ (h : i ⟶ j),
        letI : Algebra ↑((tailFunctor l ⋙ B₀).obj i) ↑((tailFunctor l ⋙ B₀).obj j) :=
          ((tailFunctor l ⋙ B₀).map h).hom.toAlgebra
        letI : Module ↑((tailFunctor l ⋙ B₀).obj i) ↑(MF.obj j) :=
          Module.compHom _ ((tailFunctor l ⋙ B₀).map h).hom
        letI : IsScalarTower ↑((tailFunctor l ⋙ B₀).obj i) ↑((tailFunctor l ⋙ B₀).obj j)
            ↑(MF.obj j) := .of_algebraMap_smul fun _ _ ↦ rfl
        IsBaseChange ↑((tailFunctor l ⋙ B₀).obj j)
          (⟨(MF.map h).hom.toAddHom, hsmulM h⟩ :
            ↑(MF.obj i) →ₗ[↑((tailFunctor l ⋙ B₀).obj i)] ↑(MF.obj j))) ∧
      (∀ ⦃i j : {x : Λ₀ // l ≤ x}⦄ (h : i ⟶ j),
        letI : Algebra ↑((tailFunctor l ⋙ B₀).obj i) ↑((tailFunctor l ⋙ B₀).obj j) :=
          ((tailFunctor l ⋙ B₀).map h).hom.toAlgebra
        letI : Module ↑((tailFunctor l ⋙ B₀).obj i) ↑(NF.obj j) :=
          Module.compHom _ ((tailFunctor l ⋙ B₀).map h).hom
        letI : IsScalarTower ↑((tailFunctor l ⋙ B₀).obj i) ↑((tailFunctor l ⋙ B₀).obj j)
            ↑(NF.obj j) := .of_algebraMap_smul fun _ _ ↦ rfl
        IsBaseChange ↑((tailFunctor l ⋙ B₀).obj j)
          (⟨(NF.map h).hom.toAddHom, hsmulN h⟩ :
            ↑(NF.obj i) →ₗ[↑((tailFunctor l ⋙ B₀).obj i)] ↑(NF.obj j))) ∧
      (∀ (i : {x : Λ₀ // l ≤ x}) (b : (tailFunctor l ⋙ B₀).obj i) (m : MF.obj i),
        us.app i (b • m) = b • us.app i m) ∧
      (∀ (i : {x : Λ₀ // l ≤ x}) (m : MF.obj i), u (μ.app i m) = ν.app i (us.app i m)) := by
  obtain ⟨l, P, Q, _, _, _, _, _, _, e, e', w, hw⟩ := exists_stage_linearMap σ₀ hσ₀ u
  let := algebraColimit l σ₀
  refine ⟨l, tensorSystem B₀ l P, tensorSystem B₀ l Q, inferInstance, inferInstance,
    tensorSystem_map_smul B₀ l P, tensorSystem_map_smul B₀ l Q, tensorCocone l σ₀ e,
    tensorCocone l σ₀ e', isColimitTensorCocone l σ₀ hσ₀ e, isColimitTensorCocone l σ₀ hσ₀ e',
    tensorSystemMap B₀ l w, tensorCocone_app_smul l σ₀ e, tensorCocone_app_smul l σ₀ e',
    inferInstance, inferInstance, isBaseChange_tensorSystem B₀ l P,
    isBaseChange_tensorSystem B₀ l Q, fun i ↦ (w.baseChange (B₀.obj i.1)).map_smul, fun i m ↦ ?_⟩
  exact (hw _).trans (congrArg e' (canonMod_baseChange (stageLeg l σ₀) w i m).symm)

/-- Let `u : M → N` be the colimit of a map `us` of directed systems of modules. If for every `i`
there is `j ≥ i` with `us.app j` injective, then `u` is injective. -/
theorem injective_of_forall_exists_ge_injective
    {S M N : Type u} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {MF NF : Λ ⥤ AddCommGrpCat.{u}} (u : M →ₗ[S] N)
    {μ : MF ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    {ν : NF ⟶ (Functor.const Λ).obj (AddCommGrpCat.of N)}
    (hμ : IsColimit (Cocone.mk (AddCommGrpCat.of M) μ))
    (hν : IsColimit (Cocone.mk (AddCommGrpCat.of N) ν)) (us : MF ⟶ NF)
    (hus : ∀ (i : Λ) (m : MF.obj i), u (μ.app i m) = ν.app i (us.app i m))
    (hcof : ∀ i : Λ, ∃ j, i ≤ j ∧ Function.Injective (us.app j)) :
    Function.Injective u := by
  have : IsFiltered Λ := inferInstance
  refine (injective_iff_map_eq_zero u).mpr fun x hx ↦ ?_
  obtain ⟨i, m, rfl⟩ := Concrete.isColimit_exists_rep MF hμ x
  obtain ⟨k, f, g, hfg⟩ := (IsColimit.eq_iff NF hν (xi := us.app i m) (xj := (0 : NF.obj i))).1
    (((hus i m).symm.trans hx).trans (map_zero (ν.app i).hom).symm)
  obtain ⟨j, hkj, hinj⟩ := hcof k
  have hm : MF.map (f ≫ homOfLE hkj) m = 0 := hinj <| by
    have h : us.app j (MF.map (f ≫ homOfLE hkj) m) =
        NF.map (homOfLE hkj) (NF.map f (us.app i m)) := by simp
    rw [h, hfg, map_zero, map_zero, map_zero]
  have hw : μ.app j (MF.map (f ≫ homOfLE hkj) m) = μ.app i m := by simp
  rw [← hw, hm, map_zero]

end SpreadingOut

open CategoryTheory Limits DCAG.SpreadingOut.LocalModuleSystem SpreadingOut in
/-- Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and
`u : M → N` a map of finitely presented `S`-modules. There are a directed system of local
homomorphisms `A_λ → B_λ` of local rings essentially of finite type over `ℤ` with colimit `R → S`
([Stacks, Tag 00QX]) and maps `u_λ : M_λ → N_λ` of finite `B_λ`-modules with colimit
`u`, where `M_μ = M_λ ⊗_{B_λ} B_μ` and `N_μ = N_λ ⊗_{B_λ} B_μ`. -/
theorem RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module_map
    {R S M N : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [AddCommGroup M] [Module S M] [Module.FinitePresentation S M]
    [AddCommGroup N] [Module S N] [Module.FinitePresentation S N]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (u : M →ₗ[S] N) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirected Λ (· ≤ ·))
      (A B : Λ ⥤ CommRingCat.{u}) (φ : A ⟶ B) (MF NF : Λ ⥤ AddCommGrpCat.{u})
      (_ : ∀ i, Module (B.obj i) (MF.obj i))
      (_ : ∀ i, Module (B.obj i) (NF.obj i))
      (hsmulM : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : B.obj i) (m : MF.obj i),
        MF.map h (b • m) = B.map h b • MF.map h m)
      (hsmulN : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : B.obj i) (m : NF.obj i),
        NF.map h (b • m) = B.map h b • NF.map h m)
      (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
      (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
      (μ : MF ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M))
      (ν : NF ⟶ (Functor.const Λ).obj (AddCommGrpCat.of N))
      (_ : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
      (_ : IsColimit (Cocone.mk (CommRingCat.of S) σ))
      (_ : IsColimit (Cocone.mk (AddCommGrpCat.of M) μ))
      (_ : IsColimit (Cocone.mk (AddCommGrpCat.of N) ν))
      (us : MF ⟶ NF),
      (∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S)) ∧
      (∀ (i : Λ) (b : B.obj i) (m : MF.obj i),
        (μ.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (μ.app i m)) ∧
      (∀ (i : Λ) (b : B.obj i) (m : NF.obj i),
        (ν.app i (b • m) : N) = HSMul.hSMul (α := S) (β := N) (σ.app i b) (ν.app i m)) ∧
      (∀ i, IsLocalRing (A.obj i)) ∧ (∀ i, IsLocalRing (B.obj i)) ∧
      (∀ i, IsLocalHom (φ.app i).hom) ∧
      (∀ i, IsLocalHom (ρ.app i).hom) ∧
      (∀ i, IsLocalHom (σ.app i).hom) ∧
      (∀ i, Algebra.EssFiniteType ℤ (A.obj i)) ∧
      (∀ i, (φ.app i).hom.EssFiniteType) ∧
      (∀ i, Module.Finite (B.obj i) (MF.obj i)) ∧
      (∀ i, Module.Finite (B.obj i) (NF.obj i)) ∧
      (∀ ⦃i j : Λ⦄ (h : i ⟶ j),
        letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
        ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
          IsLocalization q.primeCompl ↑(B.obj j)) ∧
      (∀ ⦃i j : Λ⦄ (h : i ⟶ j),
        letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
        letI : Module ↑(B.obj i) ↑(MF.obj j) := Module.compHom _ (B.map h).hom
        letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(MF.obj j) :=
          .of_algebraMap_smul fun _ _ ↦ rfl
        IsBaseChange ↑(B.obj j)
          (⟨(MF.map h).hom.toAddHom, hsmulM h⟩ :
            ↑(MF.obj i) →ₗ[↑(B.obj i)] ↑(MF.obj j))) ∧
      (∀ ⦃i j : Λ⦄ (h : i ⟶ j),
        letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
        letI : Module ↑(B.obj i) ↑(NF.obj j) := Module.compHom _ (B.map h).hom
        letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(NF.obj j) :=
          .of_algebraMap_smul fun _ _ ↦ rfl
        IsBaseChange ↑(B.obj j)
          (⟨(NF.map h).hom.toAddHom, hsmulN h⟩ :
            ↑(NF.obj i) →ₗ[↑(B.obj i)] ↑(NF.obj j))) ∧
      (∀ (i : Λ) (b : B.obj i) (m : MF.obj i), us.app i (b • m) = b • us.app i m) ∧
      (∀ (i : Λ) (m : MF.obj i), u (μ.app i m) = ν.app i (us.app i m)) := by
  obtain ⟨Λ₀, instP, instNe, instDir, A₀, B₀, φ₀, ρ₀, σ₀, hρ₀, hσ₀, hcomm₀, hAloc, hBloc,
    hφloc, hρloc, hσloc, hAess, hφess, hcart₀⟩ :=
    exists_ringSystem_of_essentiallyOfFinitePresentation hS
  let _ : Preorder Λ₀ := instP
  let _ : Nonempty Λ₀ := instNe
  let _ : IsDirected Λ₀ (· ≤ ·) := instDir
  obtain ⟨l, MF, NF, instM, instN, hsmulM, hsmulN, μ, ν, hμ, hν, us, hμsemi, hνsemi,
    hMfin, hNfin, hMbc, hNbc, husmul, huscolim⟩ :=
    exists_module_map_system_of_isColimit B₀ σ₀ hσ₀ u
  have := tailFunctor_final l
  exact ⟨{x : Λ₀ // l ≤ x}, inferInstance, ⟨⟨l, le_refl l⟩⟩, isDirected_tail l,
    tailFunctor l ⋙ A₀, tailFunctor l ⋙ B₀, Functor.whiskerLeft (tailFunctor l) φ₀,
    MF, NF, instM, instN, hsmulM, hsmulN,
    Functor.whiskerLeft (tailFunctor l) ρ₀, Functor.whiskerLeft (tailFunctor l) σ₀, μ, ν,
    (Functor.Final.isColimitWhiskerEquiv (tailFunctor l) _).symm hρ₀,
    (Functor.Final.isColimitWhiskerEquiv (tailFunctor l) _).symm hσ₀, hμ, hν, us,
    fun i ↦ hcomm₀ i.1, hμsemi, hνsemi,
    fun i ↦ hAloc i.1, fun i ↦ hBloc i.1, fun i ↦ hφloc i.1, fun i ↦ hρloc i.1,
    fun i ↦ hσloc i.1, fun i ↦ hAess i.1, fun i ↦ hφess i.1, hMfin, hNfin,
    fun {_ _} h ↦ hcart₀ ((tailFunctor l).map h), hMbc, hNbc, husmul, huscolim⟩
