/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.SymmetricPower.BaseChange
public import Preliminaries.SheavesOfModules.SheafSymmetricAlgebra.Site
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

/-!
# Base change of the symmetric powers of the sections of a quasi-coherent module

For affine opens `U ≤ U'` of a scheme `X` and a quasi-coherent module `N`, restriction of sections
gives `Sym^n(Γ(N, U)) = Γ(X, U) ⊗ Sym^n(Γ(N, U'))`, the tensor product being over `Γ(X, U')`.

## Main definitions

* `DCAG.SymGraded.restrictSemilinear`: restriction of sections, as a semilinear map.
* `DCAG.SymGraded.gradedModuleOfLE`: the `Γ(X, U')`-module `Sym^n(Γ(N, U))`.
* `DCAG.SymGraded.gradedRestrictₗ`: restriction in degree `n`, as a `Γ(X, U')`-linear map.

## Main results

* `DCAG.SymGraded.isBaseChange_gradedRestrictₗ_int`: restriction in each degree `n : ℤ` is a base
  change.
* `SymPow.symAlgBaseChangeHom_one_tmul_prod_ι`: the base change homomorphism of symmetric algebras
  on products of generators.

## Implementation notes

For `U ≤ U'` the ring `Γ(X, U)` is an algebra over `Γ(X, U')` only by
`DCAG.AlgebraicGeometry.QuasicoherentBaseChange.algebraOfLE`, so the statements introduce the
structures with `letI`.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open scoped TensorProduct

universe u

namespace SymPow

variable {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]
  (M : Type u) [AddCommGroup M] [Module A M]

/-- The base change homomorphism of symmetric algebras carries `1 ⊗ ι(m)` to `ι(1 ⊗ m)`. -/
theorem symAlgBaseChangeHom_one_tmul_ι (m : M) :
    symAlgBaseChangeHom B M ((1 : B) ⊗ₜ[A] SymmetricAlgebra.ι A M m) =
      SymmetricAlgebra.ι B (B ⊗[A] M) ((1 : B) ⊗ₜ[A] m) := by
  rw [symAlgBaseChangeHom_tmul, map_one, one_mul, SymmetricAlgebra.lift_ι_apply,
    toSymBaseChange_apply]

/-- The base change homomorphism of symmetric algebras on a product of generators. -/
theorem symAlgBaseChangeHom_one_tmul_prod_ι {n : ℕ} (s : Fin n → M) :
    symAlgBaseChangeHom B M
        ((1 : B) ⊗ₜ[A] ∏ i : Fin n, SymmetricAlgebra.ι A M (s i)) =
      ∏ i : Fin n, SymmetricAlgebra.ι B (B ⊗[A] M) ((1 : B) ⊗ₜ[A] s i) := by
  have hprod : (1 : B) ⊗ₜ[A] ∏ i : Fin n, SymmetricAlgebra.ι A M (s i) =
      ∏ i : Fin n, (1 : B) ⊗ₜ[A] SymmetricAlgebra.ι A M (s i) :=
    map_prod (Algebra.TensorProduct.includeRight :
      SymmetricAlgebra A M →ₐ[A] B ⊗[A] SymmetricAlgebra A M)
      (fun i : Fin n ↦ SymmetricAlgebra.ι A M (s i)) Finset.univ
  rw [hprod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ symAlgBaseChangeHom_one_tmul_ι B M (s i)

end SymPow

namespace DCAG.SymGraded

variable {X : Scheme.{u}}

/-! ### Restriction of sections as a semilinear map -/

/-- Restriction of sections of a module, semilinear along the restriction map of the structure
sheaf. -/
def restrictSemilinear (N : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Γ(N, V) →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] Γ(N, U) where
  toFun := N.presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' r x := N.map_smul (homOfLE h) r x

/-- The value of `restrictSemilinear`. -/
@[simp]
theorem restrictSemilinear_apply (N : X.Modules) {U V : X.Opens} (h : U ≤ V) (x : Γ(N, V)) :
    restrictSemilinear N h x = N.presheaf.map (homOfLE h).op x := rfl

/-! ### The graded pieces, with their restricted scalars -/

/-- The `Γ(X, V)`-module structure on the degree-`n` part of the symmetric algebra of `Γ(N, U)`, for
`U ≤ V`. -/
@[instance_reducible]
def gradedModuleOfLE (N : X.Modules) {U V : X.Opens} (h : U ≤ V) (n : ℤ) :
    Module Γ(X, V) (gradedPiece (R := Γ(X, U)) Γ(N, U) n) :=
  Module.compHom _ (X.presheaf.map (homOfLE h).op).hom

/-- The scalar tower `Γ(X, V) → Γ(X, U) → Sym^n_{Γ(X, U)}(Γ(N, U))` for `U ≤ V`. -/
theorem gradedIsScalarTowerOfLE (N : X.Modules) {U V : X.Opens} (h : U ≤ V) (n : ℤ) :
    letI := algebraOfLE X h
    letI := gradedModuleOfLE N h n
    IsScalarTower Γ(X, V) Γ(X, U) (gradedPiece (R := Γ(X, U)) Γ(N, U) n) :=
  let := algebraOfLE X h
  let := gradedModuleOfLE N h n
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Restriction on the degree-`n` parts of the symmetric algebras, as a `Γ(X, V)`-linear map. -/
def gradedRestrictₗ (N : X.Modules) {U V : X.Opens} (h : U ≤ V) (n : ℤ) :
    letI := gradedModuleOfLE N h n
    gradedPiece (R := Γ(X, V)) Γ(N, V) n →ₗ[Γ(X, V)]
      gradedPiece (R := Γ(X, U)) Γ(N, U) n :=
  letI := gradedModuleOfLE N h n
  { toFun := gradedMapₛₗ n (X.presheaf.map (homOfLE h).op).hom (restrictSemilinear N h)
    map_add' := map_add
      (gradedMapₛₗ n (X.presheaf.map (homOfLE h).op).hom (restrictSemilinear N h))
    map_smul' r x :=
      (gradedMapₛₗ n (X.presheaf.map (homOfLE h).op).hom
        (restrictSemilinear N h)).map_smul' r x }

/-- The value of `gradedRestrictₗ` in the symmetric algebra. -/
@[simp]
theorem gradedRestrictₗ_coe (N : X.Modules) {U V : X.Opens} (h : U ≤ V) (n : ℤ)
    (x : gradedPiece (R := Γ(X, V)) Γ(N, V) n) :
    letI := gradedModuleOfLE N h n
    ((gradedRestrictₗ N h n x : gradedPiece (R := Γ(X, U)) Γ(N, U) n) :
        SymmetricAlgebra Γ(X, U) Γ(N, U)) =
      SymmetricAlgebra.mapₛₗ (X.presheaf.map (homOfLE h).op).hom (restrictSemilinear N h)
        (x : SymmetricAlgebra Γ(X, V) Γ(N, V)) := rfl

/-! ### The base change property -/

/-- On a product of degree one elements, the base change of a symmetric algebra followed by the map
of a linear map `e` is the semilinear map which `e` induces. -/
private theorem mapₛₗ_symAlgBaseChangeHom_prod_ι {A B M M' : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module B M']
    (e : B ⊗[A] M →ₗ[B] M') (r : M →ₛₗ[algebraMap A B] M') (he : ∀ m, e (1 ⊗ₜ[A] m) = r m) {n : ℕ}
    (s : Fin n → M) :
    SymmetricAlgebra.mapₛₗ (RingHom.id B) e (SymPow.symAlgBaseChangeHom B M
        ((1 : B) ⊗ₜ[A] ∏ i : Fin n, SymmetricAlgebra.ι A M (s i))) =
      SymmetricAlgebra.mapₛₗ (algebraMap A B) r (∏ i : Fin n, SymmetricAlgebra.ι A M (s i)) := by
  rw [SymPow.symAlgBaseChangeHom_one_tmul_prod_ι, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [SymmetricAlgebra.mapₛₗ_ι, SymmetricAlgebra.mapₛₗ_ι]
  exact congrArg (SymmetricAlgebra.ι B M') (he (s i))

/-- For affine opens `U ≤ U'` and a quasi-coherent module `N`, restriction makes `Sym^n(Γ(N, U))`
the base change of `Sym^n(Γ(N, U'))`. -/
theorem isBaseChange_gradedRestrictₗ (N : X.Modules) [N.IsQuasicoherent] {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') (n : ℕ) :
    letI := algebraOfLE X h
    letI := gradedModuleOfLE N h (n : ℤ)
    letI := gradedIsScalarTowerOfLE N h (n : ℤ)
    IsBaseChange Γ(X, U) (gradedRestrictₗ N h (n : ℤ)) := by
  let := algebraOfLE X h
  let := moduleOfLE N h
  let := isScalarTowerOfLE N h
  let := gradedModuleOfLE N h (n : ℤ)
  let := gradedIsScalarTowerOfLE N h (n : ℤ)
  have hbc := isBaseChange_restrictₗ N hU hU' h
  have he : ∀ m : Γ(N, U'),
      hbc.equiv ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U')] m) = restrictSemilinear N h m := fun m ↦
    (hbc.equiv_tmul 1 m).trans (one_smul _ _)
  let E : Γ(X, U) ⊗[Γ(X, U')] SymPow.symmetricPower n Γ(X, U') Γ(N, U') ≃ₗ[Γ(X, U)]
      gradedPiece (R := Γ(X, U)) Γ(N, U) (n : ℤ) :=
    (SymPow.baseChangeEquiv Γ(X, U) Γ(N, U') n).trans (gradedCongr (n : ℤ) hbc.equiv)
  have hE : ∀ y : SymPow.symmetricPower n Γ(X, U') Γ(N, U'),
      (E ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U')] y) : SymmetricAlgebra Γ(X, U) Γ(N, U)) =
        SymmetricAlgebra.mapₛₗ (RingHom.id Γ(X, U)) hbc.equiv.toLinearMap
          (SymPow.symAlgBaseChangeHom Γ(X, U) Γ(N, U')
            ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U')] (y : SymmetricAlgebra Γ(X, U') Γ(N, U')))) :=
    fun _ ↦ rfl
  let g : SymPow.symmetricPower n Γ(X, U') Γ(N, U') →ₛₗ[(X.presheaf.map (homOfLE h).op).hom]
      gradedPiece (R := Γ(X, U)) Γ(N, U) (n : ℤ) := {
    toFun := fun x ↦ E ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U')] x)
    map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add E]
    map_smul' := fun a x ↦ (congrArg E ((TensorProduct.tmul_smul a _ x).trans
      (algebraMap_smul Γ(X, U) a _).symm)).trans (map_smul E (algebraMap Γ(X, U') Γ(X, U) a) _) }
  have key : g = gradedMapₛₗ (n : ℤ) (X.presheaf.map (homOfLE h).op).hom
      (restrictSemilinear N h) := by
    refine SymPow.ext_of_prod_ι fun s ↦ Subtype.ext ?_
    exact (hE ⟨_, SymmetricAlgebra.prod_ι_mem _ s⟩).trans
      (mapₛₗ_symAlgBaseChangeHom_prod_ι _ _ he s)
  exact IsBaseChange.of_equiv E fun x ↦ DFunLike.congr_fun key x

/-- In a negative degree both parts are zero, and restriction is a base change. -/
theorem isBaseChange_gradedRestrictₗ_of_neg (N : X.Modules) {U U' : X.Opens} (h : U ≤ U')
    {n : ℤ} (hn : n < 0) :
    letI := algebraOfLE X h
    letI := gradedModuleOfLE N h n
    letI := gradedIsScalarTowerOfLE N h n
    IsBaseChange Γ(X, U) (gradedRestrictₗ N h n) := by
  let := algebraOfLE X h
  let := gradedModuleOfLE N h n
  let := gradedIsScalarTowerOfLE N h n
  have hbot : ∀ {W : X.Opens} (y : gradedPiece (R := Γ(X, W)) Γ(N, W) n), y = 0 := by
    intro W y
    match n, hn with
    | .negSucc _, _ =>
        have hmem : (y : SymmetricAlgebra Γ(X, W) Γ(N, W)) ∈
          (⊥ : Submodule Γ(X, W) (SymmetricAlgebra Γ(X, W) Γ(N, W))) := y.2
        rw [Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
  have hsub : ∀ z : Γ(X, U) ⊗[Γ(X, U')] gradedPiece (R := Γ(X, U')) Γ(N, U') n, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b y => rw [hbot y, TensorProduct.tmul_zero]
    | add p q hp hq => rw [hp, hq, add_zero]
  exact IsBaseChange.of_equiv
    (LinearEquiv.ofBijective
      (0 : Γ(X, U) ⊗[Γ(X, U')] gradedPiece (R := Γ(X, U')) Γ(N, U') n →ₗ[Γ(X, U)]
        gradedPiece (R := Γ(X, U)) Γ(N, U) n)
      ⟨fun z w _ ↦ (hsub z).trans (hsub w).symm, fun y ↦ ⟨0, (hbot y).symm⟩⟩)
    fun _ ↦ (hbot _).trans (hbot _).symm

/-- Restriction on the parts of each degree `n : ℤ` is a base change, for affine opens and a
quasi-coherent module. -/
theorem isBaseChange_gradedRestrictₗ_int (N : X.Modules) [N.IsQuasicoherent] {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') (n : ℤ) :
    letI := algebraOfLE X h
    letI := gradedModuleOfLE N h n
    letI := gradedIsScalarTowerOfLE N h n
    IsBaseChange Γ(X, U) (gradedRestrictₗ N h n) := by
  match n with
  | .ofNat k => exact isBaseChange_gradedRestrictₗ N hU hU' h k
  | .negSucc k => exact isBaseChange_gradedRestrictₗ_of_neg N h (Int.negSucc_lt_zero k)

end DCAG.SymGraded
