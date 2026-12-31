/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineCechSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Preliminaries.CommutativeAlgebra.Descent.AmitsurComplex
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur

/-!
# Base change of sections and the Amitsur complex of a finite family

Let `N` be a presheaf of modules and `{Y i ⟶ T}` a finite family such that the sections of `N` over
`Y i` are the base change of those over `T` along a ring map `A → B i`.

## Main results

* `PresheafOfModules.restrictₛₗ_baseChange_tmul`: base change of sections is compatible with
  restriction.
* `PresheafOfModules.exists_pairBaseChange`: the sections over an object over `Y i` and `Y j` whose
  ring is a pushout receive the base change along `A → B i ⊗[A] B j`.
* `PresheafOfModules.exists_amitsurDiff₀_data`: the first differential of the Amitsur complex of
  `A → ∏ i, B i` is the difference of the two restrictions.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe y z v w u t

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{z}}

/-- Let the sections over `U` and `W` be the base change of those over `T` along `A → BU` and
`A → BW`. If restriction along `h : W ⟶ U` is semilinear over `φ : BU → BW`, then it sends the
section of `b ⊗ n` to that of `φ b ⊗ n`. -/
theorem restrictₛₗ_baseChange_tmul {N : PresheafOfModules.{y} R} {T U W : C} (gU : U ⟶ T)
    (h : W ⟶ U) (A BU BW : Type*) [CommRing A] [CommRing BU] [CommRing BW]
    [Module A (N.obj (op T))] [Module BU (N.obj (op U))] [Module BW (N.obj (op W))]
    [Algebra A BU] [Algebra A BW]
    (eU : BU ⊗[A] N.obj (op T) ≃ₗ[BU] N.obj (op U))
    (heU : ∀ n, eU ((1 : BU) ⊗ₜ[A] n) = N.restrictₛₗ gU.op n)
    (eW : BW ⊗[A] N.obj (op T) ≃ₗ[BW] N.obj (op W))
    (heW : ∀ n, eW ((1 : BW) ⊗ₜ[A] n) = N.restrictₛₗ (h ≫ gU).op n)
    (φ : BU → BW)
    (hφ : ∀ (b : BU) (x : N.obj (op U)),
      N.restrictₛₗ h.op (b • x) = φ b • N.restrictₛₗ h.op x)
    (b : BU) (n : N.obj (op T)) :
    N.restrictₛₗ h.op (eU (b ⊗ₜ[A] n)) = eW (φ b ⊗ₜ[A] n) := by
  have h1 : eU (b ⊗ₜ[A] n) = b • N.restrictₛₗ gU.op n := by
    rw [← heU n, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, hφ, N.restrictₛₗ_restrictₛₗ_op, ← heW n, ← map_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- Let `Pb` be an object over `Y₁` and `Y₂` with equal morphisms to `T`, and let the ring `D` of
`Pb` be a pushout of `B₁` and `B₂` over `A`. If the sections over `Y₁`, `Y₂` and `Pb` are the base
changes of those over `T`, then there is an injective map from `(B₁ ⊗[A] B₂) ⊗[A] N(T)` to `N(Pb)`
that is compatible with the restrictions from `Y₁` and `Y₂`. -/
theorem exists_pairBaseChange {N : PresheafOfModules.{y} R} {T Y₁ Y₂ Pb : C} (g₁ : Y₁ ⟶ T)
    (g₂ : Y₂ ⟶ T) (q₁ : Pb ⟶ Y₁) (q₂ : Pb ⟶ Y₂) (hq : q₁ ≫ g₁ = q₂ ≫ g₂)
    (A B₁ B₂ D : Type*) [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing D]
    [Algebra A B₁] [Algebra A B₂] [Algebra A D] [Algebra B₁ D] [Algebra B₂ D]
    [IsScalarTower A B₁ D] [IsScalarTower A B₂ D] [Algebra.IsPushout A B₁ B₂ D]
    [Module A (N.obj (op T))] [Module B₁ (N.obj (op Y₁))] [Module B₂ (N.obj (op Y₂))]
    [Module D (N.obj (op Pb))]
    (e₁ : B₁ ⊗[A] N.obj (op T) ≃ₗ[B₁] N.obj (op Y₁))
    (he₁ : ∀ n, e₁ ((1 : B₁) ⊗ₜ[A] n) = N.restrictₛₗ g₁.op n)
    (e₂ : B₂ ⊗[A] N.obj (op T) ≃ₗ[B₂] N.obj (op Y₂))
    (he₂ : ∀ n, e₂ ((1 : B₂) ⊗ₜ[A] n) = N.restrictₛₗ g₂.op n)
    (eP : D ⊗[A] N.obj (op T) ≃ₗ[D] N.obj (op Pb))
    (heP : ∀ n, eP ((1 : D) ⊗ₜ[A] n) = N.restrictₛₗ (q₁ ≫ g₁).op n)
    (hsm₁ : ∀ (b : B₁) (u : N.obj (op Y₁)),
      N.restrictₛₗ q₁.op (b • u) = algebraMap B₁ D b • N.restrictₛₗ q₁.op u)
    (hsm₂ : ∀ (b : B₂) (u : N.obj (op Y₂)),
      N.restrictₛₗ q₂.op (b • u) = algebraMap B₂ D b • N.restrictₛₗ q₂.op u) :
    ∃ f : (B₁ ⊗[A] B₂) ⊗[A] N.obj (op T) →+ N.obj (op Pb),
      Function.Injective f ∧
        (∀ (b : B₁) (n), N.restrictₛₗ q₁.op (e₁ (b ⊗ₜ[A] n)) = f ((b ⊗ₜ[A] (1 : B₂)) ⊗ₜ[A] n)) ∧
          ∀ (b : B₂) (n), N.restrictₛₗ q₂.op (e₂ (b ⊗ₜ[A] n)) = f (((1 : B₁) ⊗ₜ[A] b) ⊗ₜ[A] n) := by
  let ψ : B₁ ⊗[A] B₂ ≃ₗ[A] D :=
    ((Algebra.IsPushout.equiv A B₁ B₂ D).restrictScalars A).toLinearEquiv
  have hψ : ∀ (b : B₁) (c : B₂), ψ (b ⊗ₜ[A] c) = algebraMap B₁ D b * algebraMap B₂ D c :=
    fun b c ↦ Algebra.IsPushout.equiv_tmul A B₁ B₂ D b c
  let F : (B₁ ⊗[A] B₂) ⊗[A] N.obj (op T) ≃+ N.obj (op Pb) :=
    (TensorProduct.congr ψ (LinearEquiv.refl A (N.obj (op T)))).toAddEquiv.trans eP.toAddEquiv
  have hF : ∀ (x : B₁ ⊗[A] B₂) (n : N.obj (op T)), F (x ⊗ₜ[A] n) = eP (ψ x ⊗ₜ[A] n) :=
    fun _ _ ↦ rfl
  refine ⟨F.toAddMonoidHom, F.bijective.1, fun b n ↦ ?_, fun b n ↦ ?_⟩
  · rw [restrictₛₗ_baseChange_tmul g₁ q₁ A B₁ D e₁ he₁ eP heP (algebraMap B₁ D) hsm₁ b n]
    change _ = F ((b ⊗ₜ[A] (1 : B₂)) ⊗ₜ[A] n)
    rw [hF, hψ, map_one, mul_one]
  · rw [restrictₛₗ_baseChange_tmul g₂ q₂ A B₂ D e₂ he₂ eP
      (fun n ↦ (heP n).trans (by rw [hq])) (algebraMap B₂ D) hsm₂ b n]
    change _ = F (((1 : B₁) ⊗ₜ[A] b) ⊗ₜ[A] n)
    rw [hF, hψ, map_one, one_mul]

/-- The tensor product of a finite product of rings with a module is the product of the tensor
products. -/
private noncomputable def piTensorEquiv (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Bi : ι → Type*) [∀ i, CommRing (Bi i)]
    [∀ i, Algebra A (Bi i)] : (∀ i, Bi i) ⊗[A] M ≃ₗ[A] ∀ i, Bi i ⊗[A] M :=
  (TensorProduct.comm A (∀ i, Bi i) M).trans
    ((TensorProduct.piRight A A M Bi).trans
      (LinearEquiv.piCongrRight fun i ↦ TensorProduct.comm A M (Bi i)))

/-- The tensor product of two copies of a finite product of rings with a module is the product over
the pairs of factors. -/
private noncomputable def pairTensorEquiv (A M : Type*) [CommRing A] [AddCommGroup M]
    [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι] (Bi : ι → Type*)
    [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)] :
    (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] M) ≃ₗ[A] ∀ i j, (Bi i ⊗[A] Bi j) ⊗[A] M :=
  (piTensorEquiv A _ Bi).trans (LinearEquiv.piCongrRight fun i ↦
    (TensorProduct.congr (LinearEquiv.refl A (Bi i)) (piTensorEquiv A M Bi)).trans
      ((TensorProduct.piRight A A (Bi i) fun j ↦ Bi j ⊗[A] M).trans
        (LinearEquiv.piCongrRight fun j ↦ (TensorProduct.assoc A (Bi i) (Bi j) M).symm)))

/-- If `eW` and `eV` have the components `e i` and `f i j` and these are compatible with
restriction, then the first differential of the Amitsur complex is the difference of the two
restrictions. -/
private theorem amitsurDiff₀_eq_sub_restrictₛₗ {N : PresheafOfModules.{y} R} {T : C}
    {ιi : Type*} {Y : ιi → C} {Pb : ιi → ιi → C} (pr₁ : ∀ i j, Pb i j ⟶ Y i)
    (pr₂ : ∀ i j, Pb i j ⟶ Y j) (A : Type*) [CommRing A] [Module A (N.obj (op T))]
    (Bi : ιi → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    (e : ∀ i, Bi i ⊗[A] N.obj (op T) → N.obj (op (Y i)))
    (f : ∀ i j, (Bi i ⊗[A] Bi j) ⊗[A] N.obj (op T) → N.obj (op (Pb i j)))
    (eW : (∀ i, Bi i) ⊗[A] N.obj (op T) →+ (∀ i, N.obj (op (Y i))))
    (eV : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T)) →+ (∀ i j, N.obj (op (Pb i j))))
    (heW : ∀ (u : ∀ i, Bi i) (m : N.obj (op T)) (i), eW (u ⊗ₜ[A] m) i = e i (u i ⊗ₜ[A] m))
    (heV : ∀ (u v : ∀ i, Bi i) (m : N.obj (op T)) (i j),
      eV (u ⊗ₜ[A] (v ⊗ₜ[A] m)) i j = f i j ((u i ⊗ₜ[A] v j) ⊗ₜ[A] m))
    (hnat₁ : ∀ (i j) (b : Bi i) (n : N.obj (op T)),
      N.restrictₛₗ (pr₁ i j).op (e i (b ⊗ₜ[A] n)) = f i j ((b ⊗ₜ[A] (1 : Bi j)) ⊗ₜ[A] n))
    (hnat₂ : ∀ (i j) (b : Bi j) (n : N.obj (op T)),
      N.restrictₛₗ (pr₂ i j).op (e j (b ⊗ₜ[A] n)) = f i j (((1 : Bi i) ⊗ₜ[A] b) ⊗ₜ[A] n))
    (c : (∀ i, Bi i) ⊗[A] N.obj (op T)) (i j : ιi) :
    eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c) i j =
      N.restrictₛₗ (pr₁ i j).op (eW c i) - N.restrictₛₗ (pr₂ i j).op (eW c j) := by
  induction c with
  | add c c' hc hc' =>
    rw [map_add, map_add]
    change eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c) i j +
        eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c') i j = _
    rw [hc, hc', show eW (c + c') i = eW c i + eW c' i from congrFun (map_add eW c c') i,
      show eW (c + c') j = eW c j + eW c' j from congrFun (map_add eW c c') j, map_add, map_add]
    abel
  | tmul u m =>
    rw [Module.Descent.amitsurDiff₀_tmul, map_sub]
    change eV (u ⊗ₜ[A] ((1 : ∀ i, Bi i) ⊗ₜ[A] m)) i j -
        eV ((1 : ∀ i, Bi i) ⊗ₜ[A] (u ⊗ₜ[A] m)) i j = _
    rw [heV, heV, heW, heW]
    change f i j ((u i ⊗ₜ[A] (1 : Bi j)) ⊗ₜ[A] m) - f i j (((1 : Bi i) ⊗ₜ[A] u j) ⊗ₜ[A] m) =
      N.restrictₛₗ (pr₁ i j).op (e i (u i ⊗ₜ[A] m)) -
        N.restrictₛₗ (pr₂ i j).op (e j (u j ⊗ₜ[A] m))
    rw [hnat₁ i j (u i) m, hnat₂ i j (u j) m]

/-- Let the sections over the members `Y i` of a finite family be the base changes of those over
`T`, and let `(B i ⊗[A] B j) ⊗[A] N(T)` inject into the sections over `Pb i j` compatibly with the
restrictions. Then the terms of the Amitsur complex of `A → ∏ i, B i` in degrees `0` and `1` map to
the products of the sections over the `Y i` and the `Pb i j`, bijectively and injectively, and the
first differential is the difference of the two restrictions. -/
theorem exists_amitsurDiff₀_data {N : PresheafOfModules.{y} R} {T : C} {ιi : Type*} [Finite ιi]
    {Y : ιi → C} (g : ∀ i, Y i ⟶ T) {Pb : ιi → ιi → C} (pr₁ : ∀ i j, Pb i j ⟶ Y i)
    (pr₂ : ∀ i j, Pb i j ⟶ Y j) (A : Type*) [CommRing A] [Module A (N.obj (op T))]
    (Bi : ιi → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    (e : ∀ i, Bi i ⊗[A] N.obj (op T) ≃+ N.obj (op (Y i)))
    (he : ∀ (i) (n : N.obj (op T)), e i ((1 : Bi i) ⊗ₜ[A] n) = N.map (g i).op n)
    (f : ∀ i j, (Bi i ⊗[A] Bi j) ⊗[A] N.obj (op T) →+ N.obj (op (Pb i j)))
    (hf : ∀ i j, Function.Injective (f i j))
    (hnat₁ : ∀ (i j) (b : Bi i) (n : N.obj (op T)),
      N.restrictₛₗ (pr₁ i j).op (e i (b ⊗ₜ[A] n)) = f i j ((b ⊗ₜ[A] (1 : Bi j)) ⊗ₜ[A] n))
    (hnat₂ : ∀ (i j) (b : Bi j) (n : N.obj (op T)),
      N.restrictₛₗ (pr₂ i j).op (e j (b ⊗ₜ[A] n)) = f i j (((1 : Bi i) ⊗ₜ[A] b) ⊗ₜ[A] n)) :
    ∃ (eW : (∀ i, Bi i) ⊗[A] N.obj (op T) →+ (∀ i, N.obj (op (Y i))))
      (eV : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T)) →+ (∀ i j, N.obj (op (Pb i j)))),
      Function.Bijective eW ∧
        (∀ (n : N.obj (op T)) (i), eW ((1 : ∀ i, Bi i) ⊗ₜ[A] n) i = N.map (g i).op n) ∧
        Function.Injective eV ∧
          ∀ (c : (∀ i, Bi i) ⊗[A] N.obj (op T)) (i j),
            eV (Module.Descent.amitsurDiff₀ A (∀ i, Bi i) (N.obj (op T)) c) i j =
              N.restrictₛₗ (pr₁ i j).op (eW c i) - N.restrictₛₗ (pr₂ i j).op (eW c j) := by
  classical
  have _ := Fintype.ofFinite ιi
  let Xi := pairTensorEquiv A (N.obj (op T)) Bi
  let eW : (∀ i, Bi i) ⊗[A] N.obj (op T) ≃+ ∀ i, N.obj (op (Y i)) :=
    (piTensorEquiv A (N.obj (op T)) Bi).toAddEquiv.trans (AddEquiv.piCongrRight e)
  have hXi : ∀ (s t : ∀ i, Bi i) (m : N.obj (op T)) (i j : ιi),
      Xi (s ⊗ₜ[A] (t ⊗ₜ[A] m)) i j = (s i ⊗ₜ[A] t j) ⊗ₜ[A] m := fun _ _ _ _ _ ↦ rfl
  have heW : ∀ (s : ∀ i, Bi i) (m : N.obj (op T)) (i : ιi),
      eW (s ⊗ₜ[A] m) i = e i (s i ⊗ₜ[A] m) := fun _ _ _ ↦ rfl
  let eV : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T)) →+
      ∀ i j, N.obj (op (Pb i j)) :=
    AddMonoidHom.mk' (fun d i j ↦ f i j (Xi d i j)) fun d d' ↦
      funext fun i ↦ funext fun j ↦ by simp only [map_add, Pi.add_apply]
  have heV : ∀ (d : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] N.obj (op T))) (i j : ιi),
      eV d i j = f i j (Xi d i j) := fun _ _ _ ↦ rfl
  refine ⟨eW.toAddMonoidHom, eV, eW.bijective, fun n i ↦ (heW 1 n i).trans (he i n),
    fun d d' hdd' ↦ ?_,
    fun c i j ↦ amitsurDiff₀_eq_sub_restrictₛₗ pr₁ pr₂ A Bi (fun i ↦ (e i : _ → _))
      (fun i j ↦ (f i j : _ → _)) eW.toAddMonoidHom eV heW
      (fun u v m i j ↦ (heV _ i j).trans (congrArg (f i j) (hXi u v m i j))) hnat₁ hnat₂ c i j⟩
  refine Xi.injective (funext fun i ↦ funext fun j ↦ hf i j ?_)
  rw [← heV, ← heV, hdd']

end PresheafOfModules
