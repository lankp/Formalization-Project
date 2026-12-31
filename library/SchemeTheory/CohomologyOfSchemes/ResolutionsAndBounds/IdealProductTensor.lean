/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/IdealProductTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkEpiMono
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.ExternalTensor.Basic
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Schemes.ResolutionsAndBounds.SubmoduleFactorAffine
import Preliminaries.Categories.Functor.Bifunctor
import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations

/-!
# Products of ideals and tensor products

For quasi-coherent sheaves of ideals `K` and `K'` on a scheme the multiplication
`Kⁿ ⊗ K'ⁿ ⟶ (K K')ⁿ` is an epimorphism.

## Main definitions

* `mulToStructure`: the homomorphism `A ⊗ B ⟶ 𝒪_X` of homomorphisms `A ⟶ 𝒪_X` and `B ⟶ 𝒪_X`.
* `idealPowMul`: the multiplication `Kⁿ ⊗ K'ⁿ ⟶ (K K')ⁿ`.

## Main results

* `epi_idealPowMul`: it is an epimorphism.
* `epi_idealPowMulOfHom`: the case of quotients `A ⟶ Kⁿ` and `B ⟶ K'ⁿ`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CA, 01CC, 0FZ0
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealPowerColimit
open DCAG.SheafOfModules.TensorUnit
open AlgebraicGeometry.SheafOfModules
  (tensorSheafUnitLeftIso tensorSheafUnitLeftIso_hom_toTensorSheafSection)

universe u

noncomputable section

/-- An element of a product of ideals is a finite sum of products. -/
theorem Ideal.exists_sum_mul_of_mem_mul {R : Type*} [CommRing R] {I J : Ideal R} {x : R}
    (hx : x ∈ I * J) :
    ∃ (m : ℕ) (a b : Fin m → R), (∀ j, a j ∈ I) ∧ (∀ j, b j ∈ J) ∧ x = ∑ j, a j * b j := by
  refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ⟨1, fun _ ↦ u, fun _ ↦ v,
    fun _ ↦ hu, fun _ ↦ hv, by simp⟩) ?_
  rintro u v ⟨m₁, a₁, b₁, ha₁, hb₁, hu⟩ ⟨m₂, a₂, b₂, ha₂, hb₂, hv⟩
  refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · exact Fin.addCases (fun i ↦ by simpa using ha₁ i) (fun i ↦ by simpa using ha₂ i) j
  · exact Fin.addCases (fun i ↦ by simpa using hb₁ i) (fun i ↦ by simpa using hb₂ i) j
  · rw [Fin.sum_univ_add]
    simp [hu, hv]

namespace DCAG.AlgebraicGeometry.IdealProduct

variable {X : Scheme.{u}}

/-- The tensor product of two modules on a scheme. -/
abbrev tensorModules (A B : X.Modules) : X.Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj A).obj B

/-- The homomorphism `A ⊗ B ⟶ 𝒪_X`, `a ⊗ b ↦ φ(a) ψ(b)`, of homomorphisms `φ : A ⟶ 𝒪_X` and
`ψ : B ⟶ 𝒪_X`. -/
def mulToStructure {A B : X.Modules} (φ : A ⟶ structureModule X)
    (ψ : B ⟶ structureModule X) : tensorModules A B ⟶ structureModule X :=
  ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    X.sheaf)).map (X := (A, B)) (Y := (structureModule X, structureModule X)) (φ, ψ)) ≫
    (tensorSheafUnitLeftIso X.toRingedSpace (structureModule X)).hom

/-- The homomorphism of `φ` and `ψ` sends the section `a ⊗ b` to `φ(a) ψ(b)`. -/
theorem mulToStructure_app_toTensorSheafSection {A B : X.Modules} (φ : A ⟶ structureModule X)
    (ψ : B ⟶ structureModule X) (U : X.Opens) (a : Γ(A, U)) (b : Γ(B, U))
    (r s : Γ(X, U)) (hr : φ.app U a = r) (hs : ψ.app U b = s) :
    (mulToStructure φ ψ).app U
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A B (op
        U)
          (a ⊗ₜ[X.presheaf.obj (op U)] b)) = r * s := by
  subst hr; subst hs
  exact (congrArg (ConcreteCategory.hom
        ((tensorSheafUnitLeftIso X.toRingedSpace (structureModule X)).hom.val.app (op U)))
      (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_app_toTensorSheafSection
      X.toRingedSpace A B
        (structureModule X) (structureModule X) φ ψ U a b)).trans
    (tensorSheafUnitLeftIso_hom_toTensorSheafSection X.toRingedSpace (structureModule X)
      (op U) (φ.app U a) (ψ.app U b))

/-- Every section of a tensor product is a finite sum of sections `a ⊗ b` on an affine neighbourhood
of each point. -/
theorem exists_affineOpen_sum_toTensorSheafSection (A B : X.Modules) (W : X.Opens)
    (t : Γ(tensorModules A B, W)) (p : X) (hp : p ∈ W) :
    ∃ (V : X.affineOpens) (hV : V.1 ≤ W), p ∈ V.1 ∧
      ∃ (m : ℕ) (a : Fin m → Γ(A, V.1)) (b : Fin m → Γ(B, V.1)),
        (tensorModules A B).presheaf.map (homOfLE hV).op t =
          ∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A B
          (op V.1)
            (a j ⊗ₜ[X.presheaf.obj (op V.1)] b j) := by
  obtain ⟨S, hS, hsum⟩ := exists_sieve_sum_toTensorSheafSection X.toRingedSpace A B W t
  obtain ⟨V₀, k₀, hk₀, hpV₀⟩ := (Opens.mem_grothendieckTopology _).1 hS p hp
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hpV, hVV₀⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show p ∈ (V₀ : Set X) from hpV₀) V₀.isOpen
  have hVW : V ≤ W := hVV₀.trans (leOfHom k₀)
  obtain ⟨m, a, b, heq⟩ := hsum (homOfLE hVW) (S.downward_closed hk₀ (homOfLE hVV₀))
  exact ⟨⟨V, hVaff⟩, hVW, hpV, m, a, b, heq⟩

/-- A homomorphism is an epimorphism of modules on the scheme if and only if it is one of modules
over the sheaf of rings. -/
private theorem epi_modules_iff {M N : X.Modules} (f : M ⟶ N) :
    Epi f ↔ @Epi (SheafOfModules X.ringCatSheaf) _ _ _ f :=
  ⟨fun h ↦ ⟨fun g₁ g₂ hg ↦ h.left_cancellation g₁ g₂ hg⟩,
    fun h ↦ ⟨fun g₁ g₂ hg ↦ h.left_cancellation g₁ g₂ hg⟩⟩

/-! ### Powers of a product of ideals -/

/-- On an affine open `V` the sections of `(K K')ⁿ` are `K(V)ⁿ K'(V)ⁿ`. -/
theorem obj_idealPow_mul_affineOpen (K K' : X.IdealSheafData) (n : ℕ) (V : X.affineOpens) :
    (idealPowerMultiple (K * K') n (structureModule X)).toSubmodule.obj (op V.1) =
      K.ideal V ^ n * K'.ideal V ^ n := by
  refine (obj_idealPow_affineOpen (K * K') n V).trans ?_
  change (K.ideal V * K'.ideal V) ^ n = _
  exact mul_pow _ _ n

/-! ### The multiplication -/

variable (K K' : X.IdealSheafData) (n : ℕ)

/-- The multiplication `Kⁿ ⊗ K'ⁿ ⟶ 𝒪_X`. -/
abbrev idealPowMulToStructure :
    tensorModules (idealPow K n) (idealPow K' n) ⟶ structureModule X :=
  mulToStructure (idealPowerMultiple K n (structureModule X)).ι
    (idealPowerMultiple K' n (structureModule X)).ι

/-- Locally the multiplication `Kⁿ ⊗ K'ⁿ ⟶ 𝒪_X` takes values in `(K K')ⁿ`. -/
theorem exists_mem_idealPow_mul (W : X.Opens)
    (t : Γ(tensorModules (idealPow K n) (idealPow K' n), W)) (p : X) (hp : p ∈ W) :
    ∃ (V : X.Opens) (hV : V ≤ W), p ∈ V ∧
      (idealPowMulToStructure K K' n).app V
          ((tensorModules (idealPow K n) (idealPow K' n)).presheaf.map (homOfLE hV).op t) ∈
        (idealPowerMultiple (K * K') n (structureModule X)).toSubmodule.obj (op V) := by
  obtain ⟨V, hV, hpV, m, a, b, heq⟩ :=
    exists_affineOpen_sum_toTensorSheafSection (idealPow K n) (idealPow K' n) W t p hp
  refine ⟨V.1, hV, hpV, ?_⟩
  have hterm : ∀ j : Fin m, (idealPowMulToStructure K K' n).app V.1
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace (idealPow
        K n)
          (idealPow K' n) (op V.1) (a j ⊗ₜ[X.presheaf.obj (op V.1)] b j)) ∈
      (idealPowerMultiple (K * K') n (structureModule X)).toSubmodule.obj (op V.1) := by
    intro j
    refine (obj_idealPow_mul_affineOpen K K' n V).ge <|
      Eq.subst (motive := fun z ↦ z ∈ K.ideal V ^ n * K'.ideal V ^ n)
        (mulToStructure_app_toTensorSheafSection _ _ V.1 (a j) (b j)
          ((a j).1 : Γ(X, V.1)) ((b j).1 : Γ(X, V.1)) rfl rfl).symm ?_
    exact Ideal.mul_mem_mul ((obj_idealPow_affineOpen K n V).le (a j).2)
      ((obj_idealPow_affineOpen K' n V).le (b j).2)
  refine Eq.subst (motive := fun z ↦ z ∈
      (idealPowerMultiple (K * K') n (structureModule X)).toSubmodule.obj (op V.1))
    (Eq.trans (congrArg (ConcreteCategory.hom
        ((idealPowMulToStructure K K' n).app V.1)) heq) (map_sum _ _ _)).symm ?_
  exact Submodule.sum_mem _ fun j _ ↦ hterm j

/-- The multiplication `Kⁿ ⊗ K'ⁿ ⟶ (K K')ⁿ`. -/
def idealPowMul :
    tensorModules (idealPow K n) (idealPow K' n) ⟶ idealPow (K * K') n :=
  factorThruOfLocalMem (idealPowerMultiple (K * K') n (structureModule X))
    (idealPowMulToStructure K K' n) (exists_mem_idealPow_mul K K' n)

/-- The values of `Kⁿ ⊗ K'ⁿ ⟶ (K K')ⁿ` as functions are those of the multiplication. -/
theorem val_idealPowMul_app (V : X.Opens)
    (z : Γ(tensorModules (idealPow K n) (idealPow K' n), V)) :
    (((idealPowMul K K' n).app V z).1 : Γ(X, V)) =
      (idealPowMulToStructure K K' n).app V z := rfl

/-- The multiplication `Kⁿ ⊗ K'ⁿ ⟶ (K K')ⁿ` is an epimorphism. -/
theorem epi_idealPowMul : Epi (idealPowMul K K' n) := by
  refine (epi_modules_iff _).2 ?_
  refine DCAG.SheafOfModules.StalkEpiMono.epi_of_exists_sections _ fun W t p hp ↦ ?_
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hpV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show p ∈ (W : Set X) from hp) W.isOpen
  obtain ⟨m, a, b, ha, hb, hsum⟩ :=
    Ideal.exists_sum_mul_of_mem_mul (I := K.ideal ⟨V, hVaff⟩ ^ n)
      (J := K'.ideal ⟨V, hVaff⟩ ^ n)
      ((obj_idealPow_mul_affineOpen K K' n ⟨V, hVaff⟩).le
        ((idealPow (K * K') n).val.map (homOfLE hVW).op t).2)
  refine ⟨V, hVW, hpV, ∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection
  X.toRingedSpace
    (idealPow K n) (idealPow K' n) (op V)
    (⟨a j, (obj_idealPow_affineOpen K n ⟨V, hVaff⟩).ge (ha j)⟩ ⊗ₜ[X.presheaf.obj (op V)]
      ⟨b j, (obj_idealPow_affineOpen K' n ⟨V, hVaff⟩).ge (hb j)⟩), Subtype.ext ?_⟩
  refine (val_idealPowMul_app K K' n V _).trans (Eq.trans (Eq.trans (map_sum _ _ _) ?_)
    hsum.symm)
  exact Finset.sum_congr rfl fun j _ ↦
    mulToStructure_app_toTensorSheafSection _ _ V _ _ (a j) (b j) rfl rfl

/-! ### Quotients of the factors -/

/-- The homomorphism `A ⊗ B ⟶ (K K')ⁿ` of homomorphisms `A ⟶ Kⁿ` and `B ⟶ K'ⁿ`. -/
def idealPowMulOfHom {A B : X.Modules} (e : A ⟶ idealPow K n) (e' : B ⟶ idealPow K' n) :
    tensorModules A B ⟶ idealPow (K * K') n :=
  ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    X.sheaf)).map (X := (A, B)) (Y := (idealPow K n, idealPow K' n)) (e, e')) ≫
    idealPowMul K K' n

/-- If `A ⟶ Kⁿ` and `B ⟶ K'ⁿ` are epimorphisms, then so is `A ⊗ B ⟶ (K K')ⁿ`. -/
theorem epi_idealPowMulOfHom {A B : X.Modules} (e : A ⟶ idealPow K n) (e' : B ⟶ idealPow K' n)
    (he : Epi e) (he' : Epi e') : Epi (idealPowMulOfHom K K' n e e') := by
  have h : @Epi (SheafOfModules (structureSheafRing X.toRingedSpace)) _ _ _
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        X.sheaf)).map ((e, e') : (A, B) ⟶ (idealPow K n, idealPow K' n))) :=
    @DCAG.SheafOfModules.TensorPresentations.tensorSheafMap_epi_of_epi_of_epi
      X.toRingedSpace _ _ _ _ e e'
      ((epi_modules_iff _).1 he) ((epi_modules_iff _).1 he')
  have := epi_idealPowMul K K' n
  exact @epi_comp X.Modules _ _ _ _ _ ((epi_modules_iff _).2 h) _ this

end DCAG.AlgebraicGeometry.IdealProduct

end
