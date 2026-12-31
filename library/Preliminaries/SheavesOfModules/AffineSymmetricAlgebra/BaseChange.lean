/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineSymmetricAlgebra/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The presheaf `U ↦ 𝒪(U) ⊗_R N` on an affine scheme

## Main definitions

* `DCAG.AffineBaseChange.presheaf`: the presheaf of modules `U ↦ 𝒪(U) ⊗_R N` on `Spec R`.
* `DCAG.AffineBaseChange.toTilde`: the morphism from the presheaf `U ↦ 𝒪(U) ⊗_R N` to `Ñ`.

## Main results

* `DCAG.AffineBaseChange.bijective_toTildeₗ_basicOpen`: over `D(f)`, the homomorphism `toTildeₗ` is
  bijective.
* `DCAG.AffineBaseChange.isLocallySurjective_toTilde`: the morphism `toTilde N` is locally
  surjective.
* `DCAG.AffineBaseChange.isLocallyInjective_toTilde`: the morphism `toTilde N` is locally injective.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace DCAG.AffineBaseChange

variable {R : CommRingCat.{u}} (N : ModuleCat.{u} R)

/-- The open set `D(f)` of `Spec R`. -/
abbrev specBasicOpen (f : R) : (Spec R).Opens := PrimeSpectrum.basicOpen f

/-! ### The structure sheaf of an affine scheme as a presheaf of `R`-algebras -/

/-- Restriction of functions on `Spec R` is compatible with the homomorphisms `R → 𝒪(U)`. -/
theorem algebraMap_restrict {U V : (Spec R).Opens} (i : V ⟶ U) (r : R) :
    (Spec R).presheaf.map i.op (algebraMap R Γ(Spec R, U) r) =
      algebraMap R Γ(Spec R, V) r := by
  rw [IsAffineOpen.algebraMap_Spec_obj, IsAffineOpen.algebraMap_Spec_obj]
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op ≫
    (Spec R).presheaf.map i.op).hom r = _
  exact congrArg (fun q ↦ ((Scheme.ΓSpecIso R).inv ≫ q).hom r)
    ((Spec R).presheaf.map_comp (homOfLE le_top).op i.op).symm

/-- Restriction of functions on `Spec R` as an `R`-linear map. -/
def specRestrictₗ {U V : (Spec R).Opens} (i : V ⟶ U) : Γ(Spec R, U) →ₗ[R] Γ(Spec R, V) where
  toFun a := (Spec R).presheaf.map i.op a
  map_add' a b := map_add ((Spec R).presheaf.map i.op).hom a b
  map_smul' r a := by
    change (Spec R).presheaf.map i.op (r • a) = r • (Spec R).presheaf.map i.op a
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, algebraMap_restrict i r]

/-- The map `specRestrictₗ` is restriction. -/
@[simp]
theorem specRestrictₗ_apply {U V : (Spec R).Opens} (i : V ⟶ U) (a : Γ(Spec R, U)) :
    specRestrictₗ (R := R) i a = (Spec R).presheaf.map i.op a := rfl

/-- The map `specRestrictₗ` is multiplicative. -/
theorem specRestrictₗ_mul {U V : (Spec R).Opens} (i : V ⟶ U) (a b : Γ(Spec R, U)) :
    specRestrictₗ (R := R) i (a * b) = specRestrictₗ i a * specRestrictₗ i b :=
  map_mul ((Spec R).presheaf.map i.op).hom a b

/-- Restriction from `U` to `U` is the identity. -/
theorem specRestrictₗ_id (U : (Spec R).Opens) (a : Γ(Spec R, U)) :
    specRestrictₗ (R := R) (𝟙 U) a = a := by
  simpa only [specRestrictₗ_apply, op_id] using
    CategoryTheory.Functor.map_id_apply (Spec R).presheaf (op U) a

/-- Two restrictions compose to a restriction. -/
theorem specRestrictₗ_comp {U V W : (Spec R).Opens} (i : V ⟶ U) (j : W ⟶ V) (a : Γ(Spec R, U)) :
    specRestrictₗ (R := R) (j ≫ i) a = specRestrictₗ j (specRestrictₗ i a) := by
  simpa only [specRestrictₗ_apply, op_comp] using
    CategoryTheory.Functor.map_comp_apply (Spec R).presheaf i.op j.op a

/-! ### The base-change presheaf -/

/-- The presheaf of groups `U ↦ 𝒪(U) ⊗_R N` on `Spec R`. -/
def presheafAb : ((Spec R).Opens)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (Γ(Spec R, U.unop) ⊗[R] N)
  map {_ _} i := AddCommGrpCat.ofHom
    (LinearMap.rTensor N (specRestrictₗ (R := R) i.unop)).toAddMonoidHom
  map_id U := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul a n => exact congrArg (fun b ↦ b ⊗ₜ[R] n) (specRestrictₗ_id (R := R) U.unop a)
    | add x y hx hy => simp only [map_add, hx, hy]
  map_comp {_ _ _} i j := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul a n => exact congrArg (fun b ↦ b ⊗ₜ[R] n) (specRestrictₗ_comp i.unop j.unop a)
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The group `𝒪(U) ⊗_R N` as a module over `𝒪(U)`. -/
instance presheafAbModule (U : ((Spec R).Opens)ᵒᵖ) :
    Module ((Spec R).ringCatSheaf.obj.obj U) ((presheafAb N).obj U) :=
  inferInstanceAs (Module Γ(Spec R, U.unop) (Γ(Spec R, U.unop) ⊗[R] N))

/-- The restrictions of `U ↦ 𝒪(U) ⊗_R N` are semilinear. -/
theorem rTensor_smul {U V : (Spec R).Opens} (i : V ⟶ U) (a : Γ(Spec R, U))
    (y : Γ(Spec R, U) ⊗[R] N) :
    LinearMap.rTensor (N : Type u) (specRestrictₗ (R := R) i) (a • y) =
      specRestrictₗ (R := R) i a •
        LinearMap.rTensor (N : Type u) (specRestrictₗ (R := R) i) y := by
  induction y using TensorProduct.inductionOn with
  | tmul b n =>
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.smul_tmul']
      exact congrArg (fun c ↦ c ⊗ₜ[R] (n : N)) (specRestrictₗ_mul i a b)
  | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]

/-- The presheaf of modules `U ↦ 𝒪(U) ⊗_R N` on `Spec R`. -/
def presheaf : PresheafOfModules.{u} (Spec R).ringCatSheaf.obj :=
  PresheafOfModules.ofPresheaf (presheafAb N) fun {_ _} i a x ↦ rTensor_smul N i.unop a x

/-- The sections of `presheaf N` over `U` are `𝒪(U) ⊗_R N`. -/
@[simp]
theorem presheaf_obj (U : ((Spec R).Opens)ᵒᵖ) :
    ((presheaf N).obj U : Type u) = (Γ(Spec R, U.unop) ⊗[R] N) := rfl

/-! ### The comparison with the associated sheaf -/

/-- The homomorphism from `N` to the sections of `Ñ` over `U`. -/
def toOpenₗ (U : (Spec R).Opens) : N →ₗ[R] Γ(tilde N, U) := (tilde.toOpen N U).hom

/-- The homomorphism from `𝒪(U) ⊗_R N` to the sections of `Ñ` over `U`. -/
def toTildeₗ (U : (Spec R).Opens) :
    Γ(Spec R, U) ⊗[R] N →ₗ[Γ(Spec R, U)] Γ(tilde N, U) :=
  (toOpenₗ N U).liftBaseChange Γ(Spec R, U)

/-- The homomorphism `toTildeₗ` sends `a ⊗ n` to `a • n`. -/
@[simp]
theorem toTildeₗ_tmul (U : (Spec R).Opens) (a : Γ(Spec R, U)) (n : N) :
    toTildeₗ N U (a ⊗ₜ[R] n) = a • toOpenₗ N U n := rfl

/-- Restriction of sections of `Ñ` as a homomorphism of groups. -/
def tildeRestrict {U V : (Spec R).Opens} (i : V ⟶ U) : Γ(tilde N, U) →+ Γ(tilde N, V) :=
  AddMonoidHom.mk' (fun x ↦ (tilde N).val.map i.op x)
    fun x y ↦ map_add ((tilde N).val.map i.op).hom x y

/-- The homomorphisms `toTildeₗ` commute with restriction. -/
theorem toTildeₗ_naturality {U V : (Spec R).Opens} (i : V ⟶ U) (x : Γ(Spec R, U) ⊗[R] N) :
    tildeRestrict N i (toTildeₗ N U x) =
      toTildeₗ N V (LinearMap.rTensor (N : Type u) (specRestrictₗ (R := R) i) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a n =>
      rw [toTildeₗ_tmul, LinearMap.rTensor_tmul, toTildeₗ_tmul]
      exact ((tilde N).val.map_smul i.op a (toOpenₗ N U n)).trans rfl
  | add x y hx hy =>
      rw [map_add (toTildeₗ N U), map_add (tildeRestrict N i), hx, hy,
        map_add (LinearMap.rTensor (N : Type u) (specRestrictₗ (R := R) i)),
        map_add (toTildeₗ N V)]

/-- The statement of `toTildeₗ_naturality` for the restrictions of `presheaf N`. -/
theorem toTildeₗ_naturality' {U V : (Spec R).Opens} (i : V ⟶ U) (x : (presheaf N).obj (op U)) :
    toTildeₗ N V ((presheaf N).map i.op x) = tildeRestrict N i (toTildeₗ N U x) :=
  (toTildeₗ_naturality N i x).symm

/-- The morphism from the presheaf `U ↦ 𝒪(U) ⊗_R N` to `Ñ`. -/
def toTilde : presheaf N ⟶ (tilde N).val :=
  PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (toTildeₗ N U.unop).toAddMonoidHom
      naturality := fun {_ _} i ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
        (toTildeₗ_naturality N i.unop x).symm) }
    fun U a x ↦ (toTildeₗ N U.unop).map_smul a x

/-! ### Local bijectivity -/

/-- Over `D(f)`, the homomorphism `toTildeₗ` is bijective. -/
theorem bijective_toTildeₗ_basicOpen (f : R) :
    Function.Bijective (toTildeₗ N (specBasicOpen f)) := by
  have hloc : IsLocalizedModule (Submonoid.powers f)
      (toOpenₗ N (specBasicOpen f)) :=
    inferInstanceAs (IsLocalizedModule (Submonoid.powers f)
      (tilde.toOpen N (specBasicOpen f)).hom)
  have hbc : IsBaseChange Γ(Spec R, specBasicOpen f)
      (toOpenₗ N (specBasicOpen f)) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) _ _).1 hloc
  have heq : (hbc.equiv : Γ(Spec R, specBasicOpen f) ⊗[R] N →ₗ[_] _) =
      toTildeₗ N (specBasicOpen f) := by
    refine TensorProduct.AlgebraTensorModule.curry_injective ?_
    refine LinearMap.ext fun a ↦ LinearMap.ext fun n ↦ ?_
    exact hbc.equiv_tmul a n
  exact heq ▸ hbc.equiv.bijective

/-- Over `D(f)`, the homomorphism `toTildeₗ` is surjective. -/
theorem surjective_toTildeₗ_basicOpen (f : R) :
    Function.Surjective (toTildeₗ N (specBasicOpen f)) :=
  (bijective_toTildeₗ_basicOpen N f).2

/-- Over `D(f)`, the homomorphism `toTildeₗ` is injective. -/
theorem injective_toTildeₗ_basicOpen (f : R) :
    Function.Injective (toTildeₗ N (specBasicOpen f)) :=
  (bijective_toTildeₗ_basicOpen N f).1

/-- Every point of an open set `U` of `Spec R` lies in some `D(f) ⊆ U`. -/
theorem exists_basicOpen_le {U : (Spec R).Opens} {x : ↥(Spec R)} (hx : x ∈ U) :
    ∃ f : R, x ∈ specBasicOpen f ∧
      specBasicOpen f ≤ U := by
  obtain ⟨V, ⟨g, rfl⟩, hxV, hVU⟩ :=
    (Opens.isBasis_iff_nbhd.1 PrimeSpectrum.isBasis_basic_opens) hx
  exact ⟨g, hxV, hVU⟩

/-- The morphism `toTilde N` is locally surjective. -/
instance isLocallySurjective_toTilde :
    PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology ↥(Spec R)) (toTilde N) := by
  constructor
  intro U s
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨f, hxf, hfU⟩ := exists_basicOpen_le (U := U) hx
  exact ⟨specBasicOpen f, homOfLE hfU, surjective_toTildeₗ_basicOpen N f _, hxf⟩

/-- The morphism `toTilde N` is locally injective. -/
instance isLocallyInjective_toTilde :
    PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology ↥(Spec R)) (toTilde N) := by
  constructor
  intro U a b hab
  have hab' : toTildeₗ N U.unop a = toTildeₗ N U.unop b := hab
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨f, hxf, hfU⟩ := exists_basicOpen_le (U := U.unop) hx
  refine ⟨specBasicOpen f, homOfLE hfU, ?_, hxf⟩
  have key : toTildeₗ N (specBasicOpen f) ((presheaf N).map (homOfLE hfU).op a) =
      toTildeₗ N (specBasicOpen f) ((presheaf N).map (homOfLE hfU).op b) := by
    rw [toTildeₗ_naturality' N (homOfLE hfU) a, toTildeₗ_naturality' N (homOfLE hfU) b, hab']
  exact injective_toTildeₗ_basicOpen N f key

end DCAG.AffineBaseChange
