/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerConstraints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# The commutativity constraint on the tensor powers of an invertible sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso`: tensoring a sheaf of modules on the right by
  the structure sheaf gives it back: the right unit constraint of the presheaf tensor product,
  followed by the counit of sheafification.

## Main results

* `DCAG.SheafOfModules.eq_zero_of_mul_sq_eq_zero`: if an element `δ` of a commutative ring
  annihilates the square of every member of a finite family of elements which sum to `1`, then `δ =
  0`.
* `DCAG.SheafOfModules.eq_zero_of_dualBasis_smul_tmul_self`: Let `ψ : M ⊗ N → R` be a pairing
  admitting a dual basis `x`, `y`, i.e. one with `∑ ψ (x k ⊗ y k) = 1`.
* `DCAG.SheafOfModules.eq_one_of_dualBasis_smul_tmul_self`: a scalar fixing the symmetric square `x
  k ⊗ x k` of every member of a dual basis `x`, `y` for a pairing `ψ : M ⊗ N → R` is `1`.
* `DCAG.SheafOfModules.exists_sieve_forall`: a finite family of covering sieves is refined by a
  single covering sieve.
* `DCAG.SheafOfModules.commRingTensorSheafificationStructureSheafObj`: the sections of
  `DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO'` form a commutative ring.
* `DCAG.SheafOfModules.sheafify_map_toSheafify_app`: sheafifying a morphism of presheaves of modules
  acts on the sections in the image of the sheafification unit by acting on their preimages.
* `DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso_hom_app`: the value of
  `tensorLeftFunctorObjUnitIso` on the image of a pure tensor `s ⊗ r` under the sheafification unit
  is the scalar multiple `r • s`.
* `DCAG.SheafOfModules.exists_smul_of_isInvertible`: an endomorphism of an invertible sheaf of
  modules is multiplication by a compatible family of sections of the structure sheaf.
* `DCAG.SheafOfModules.exists_braiding_smul`: the braiding of an invertible sheaf of modules with
  itself is multiplication by a compatible family of sections of the structure sheaf.
* `DCAG.SheafOfModules.exists_dualBasis_cover`: on a covering of any object, a locally surjective
  pairing of presheaves of modules admits a dual basis: finitely many sections of each factor whose
  pairings sum to `1`.
* `DCAG.SheafOfModules.tensorSheafBraiding_self_eq_refl`: the braiding of an invertible sheaf of
  modules with itself is the identity.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf

/-- If an element `δ` of a commutative ring annihilates the square of every member of a finite
family of elements which sum to `1`, then `δ = 0`. -/
theorem eq_zero_of_mul_sq_eq_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R)
    (hc : ∑ i, c i = 1) {δ : R} (h : ∀ i, δ * c i ^ 2 = 0) : δ = 0 := by
  classical
  set A : Ideal R := Ideal.span (Set.range fun i ↦ c i ^ 2) with hA
  have hnil : ∀ i, IsNilpotent (Ideal.Quotient.mk A (c i)) := fun i ↦
    ⟨2, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)⟩
  have hone : (1 : R ⧸ A) = ∑ i, Ideal.Quotient.mk A (c i) := by
    rw [← map_sum, hc, map_one]
  have h2 : (1 : R ⧸ A) = 0 := by
    obtain ⟨k, hk⟩ := hone ▸ isNilpotent_sum (s := Finset.univ)
      (f := fun i ↦ Ideal.Quotient.mk A (c i)) fun i _ ↦ hnil i
    rwa [one_pow] at hk
  have h3 : (1 : R) ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one, h2])
  have hle : A ≤ LinearMap.ker (LinearMap.mulLeft R δ) := by
    rw [hA, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  simpa using hle h3

/-- Let `ψ : M ⊗ N → R` be a pairing admitting a dual basis `x`, `y`, i.e. one with `∑ ψ (x k ⊗ y k)
= 1`. -/
theorem eq_zero_of_dualBasis_smul_tmul_self {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : M ⊗[R] N →ₗ[R] R) {n : ℕ} (x : Fin n → M) (y : Fin n → N)
    (hsum : ∑ j, ψ (x j ⊗ₜ y j) = 1) {δ : R}
    (hz : ∀ k, δ • (x k ⊗ₜ[R] x k) = 0) : δ = 0 := by
  refine eq_zero_of_mul_sq_eq_zero (fun k ↦ ψ (x k ⊗ₜ y k)) hsum fun k ↦ ?_
  set φ : M →ₗ[R] R := ψ ∘ₗ (TensorProduct.mk R M N).flip (y k) with hφ
  set g : M ⊗[R] M →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map φ φ with hg
  have h0 : δ • g (x k ⊗ₜ[R] x k) = 0 := by rw [← map_smul, hz k, map_zero]
  have h1 : g (x k ⊗ₜ[R] x k) = ψ (x k ⊗ₜ y k) * ψ (x k ⊗ₜ y k) := by
    simp [hg, hφ, TensorProduct.lid_tmul, smul_eq_mul]
  rwa [h1, smul_eq_mul, ← pow_two] at h0

/-- A scalar fixing the symmetric square `x k ⊗ x k` of every member of a dual basis `x`, `y` for a
pairing `ψ : M ⊗ N → R` is `1`. -/
theorem eq_one_of_dualBasis_smul_tmul_self {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : M ⊗[R] N →ₗ[R] R) {n : ℕ} (x : Fin n → M) (y : Fin n → N)
    (hsum : ∑ j, ψ (x j ⊗ₜ y j) = 1) {γ : R}
    (hz : ∀ k, γ • (x k ⊗ₜ[R] x k) = x k ⊗ₜ[R] x k) : γ = 1 :=
  sub_eq_zero.mp (eq_zero_of_dualBasis_smul_tmul_self ψ x y hsum (δ := γ - 1) fun k ↦ by
    rw [sub_smul, one_smul, hz k, sub_self])

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A finite family of covering sieves is refined by a single covering sieve. -/
theorem exists_sieve_forall {U : C} {n : ℕ} (G : Fin n → Sieve U) (hG : ∀ k, G k ∈ J U) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g → ∀ k, G k g := by
  induction n with
  | zero => exact ⟨⊤, J.top_mem _, fun _ _ _ k ↦ k.elim0⟩
  | succ m ih =>
      obtain ⟨S, hS, hSf⟩ := ih (fun k ↦ G k.succ) fun k ↦ hG k.succ
      exact ⟨G 0 ⊓ S, J.intersection_covering (hG 0) hS,
        fun V g hg ↦ Fin.cases hg.1 (fun i ↦ hSf g hg.2 i)⟩

variable (O : Cᵒᵖ ⥤ CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

section CommRingInstance

variable (hO' : Presheaf.IsSheaf J (ringPresheaf O))

/-- The sections of `DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO'` form a
commutative ring. -/
instance commRingTensorSheafificationStructureSheafObj (X : Cᵒᵖ) :
    CommRing ((TensorSheafification.structureSheaf O hO').obj.obj X) :=
  inferInstanceAs (CommRing (O.obj X))

end CommRingInstance

variable (hO : Presheaf.IsSheaf J (ringPresheaf O))

/-- Sheafifying a morphism of presheaves of modules acts on the sections in the image of the
sheafification unit by acting on their preimages. -/
theorem sheafify_map_toSheafify_app
    {A B : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj} (f : A ⟶ B)
    (X : Cᵒᵖ) (a : A.obj X) :
    ((TensorSheafification.sheafify O hO).map f).val.app X
        ((TensorSheafification.toSheafify O hO A).app X a) =
      (TensorSheafification.toSheafify O hO B).app X (f.app X a) :=
  congrArg (fun φ ↦ φ.app X a)
    ((TensorSheafification.sheafifyAdjunction O hO).unit.naturality f).symm

/-- Tensoring a sheaf of modules on the right by the structure sheaf gives it back: the right unit
constraint of the presheaf tensor product, followed by the counit of sheafification. -/
noncomputable def tensorLeftFunctorObjUnitIso
    (P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj P).obj
      (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)) ≅ P :=
  (Tensor.sheafification
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).mapIso
      (ρ_ P.val :
        P.val ⊗ 𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj) ≅
          P.val) ≪≫
    (asIso (Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).counit).app P

/-- The value of `tensorLeftFunctorObjUnitIso` on the image of a pure tensor `s ⊗ r` under the
sheafification unit is the scalar multiple `r • s`. -/
theorem tensorLeftFunctorObjUnitIso_hom_app
    (P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) (X : Cᵒᵖ) (s : P.val.obj X)
    (r : (TensorSheafification.structureSheaf O hO).obj.obj X) :
    (tensorLeftFunctorObjUnitIso O hO P).hom.val.app X
        (((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).unit.app
          (P.val ⊗ 𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj))).app X
            (s ⊗ₜ r)) = r • s :=
  (congrArg (fun z ↦ ((Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).counit.app
        P).val.app X z)
      (Tensor.unit_naturality_apply
        (R := ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩)
        (ρ_ P.val).hom X (s ⊗ₜ r))).trans
    ((congrArg (fun φ ↦ φ.app X ((ρ_ P.val).hom.app X (s ⊗ₜ r)))
      (Adjunction.right_triangle_components
        (Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩) P)).trans
      (ModuleCat.MonoidalCategory.rightUnitor_hom_apply s r))

/-- The structure sheaf as a sheaf of rings. -/
local notation "𝒮" => TensorSheafification.structureSheaf O hO

/-- The structure sheaf as a sheaf of commutative rings. -/
local notation "𝓡" =>
  (ObjectProperty.FullSubcategory.mk O
    (Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO) : Sheaf J CommRingCat)

/-- An endomorphism of an invertible sheaf of modules is multiplication by a compatible family of
sections of the structure sheaf. -/
theorem exists_smul_of_isInvertible (P : SheafOfModules.{w} 𝒮) [IsInvertible O hO P] (φ : P ⟶ P) :
    ∃ c : ∀ X : Cᵒᵖ, (𝒮).obj.obj X,
      (∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), (𝒮).obj.map f (c X) = c Y) ∧
        ∀ (X : Cᵒᵖ) (s : P.val.obj X), φ.val.app X s = c X • s := by
  set F := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} 𝓡).obj P
  set κ := tensorLeftFunctorObjUnitIso O hO P
  set e := F.preimage (κ.hom ≫ φ ≫ κ.inv)
  have key : F.map e ≫ κ.hom = κ.hom ≫ φ :=
    (Iso.eq_comp_inv κ).1 ((F.map_preimage _).trans (Category.assoc _ _ _).symm)
  refine ⟨fun X ↦ e.val.app X (1 : (𝒮).obj.obj X), fun {X Y} f ↦ ?_, fun X s ↦ ?_⟩
  · exact (PresheafOfModules.naturality_apply e.val f (1 : (𝒮).obj.obj X)).symm.trans
      (congrArg (e.val.app Y) (PresheafOfModules.unit_map_one _ f))
  · have hs : (κ.hom ≫ φ).val.app X (((Tensor.sheafificationAdjunction 𝓡).unit.app
        (P.val ⊗ 𝟙_ (PresheafOfModules.{w} (𝒮).obj))).app X (s ⊗ₜ (1 : (𝒮).obj.obj X))) =
        φ.val.app X s :=
      congrArg (fun z ↦ φ.val.app X z)
        ((tensorLeftFunctorObjUnitIso_hom_app O hO P X s 1).trans
          ((P.val.obj X).isModule.one_smul s))
    refine hs.symm.trans ((congrArg (fun f ↦ f.val.app X (((Tensor.sheafificationAdjunction
      𝓡).unit.app (P.val ⊗ 𝟙_ (PresheafOfModules.{w} (𝒮).obj))).app X
        (s ⊗ₜ (1 : (𝒮).obj.obj X)))) key).symm.trans ?_)
    exact (congrArg (fun z ↦ κ.hom.val.app X z) (Tensor.unit_naturality_apply (R := 𝓡)
      (P.val ◁ e.val) X (s ⊗ₜ (1 : (𝒮).obj.obj X)))).trans
      (tensorLeftFunctorObjUnitIso_hom_app O hO P X s _)

/-- The braiding of an invertible sheaf of modules with itself is multiplication by a compatible
family of sections of the structure sheaf. -/
theorem exists_braiding_smul (M : SheafOfModules.{w} 𝒮) [IsInvertible O hO M] :
    ∃ c : ∀ X : Cᵒᵖ, (𝒮).obj.obj X,
      (∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), (𝒮).obj.map f (c X) = c Y) ∧
        ∀ (X : Cᵒᵖ) (s : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} 𝓡).obj
          M).obj M).val.obj X), (tensorSheafBraiding O hO M M).hom.val.app X s =
            @HSMul.hSMul ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} 𝓡).obj.obj X)
              _ _ _ (c X) s :=
  have := tensorProduct_isInvertible O hO M M
  exists_smul_of_isInvertible O hO _ (tensorSheafBraiding O hO M M).hom

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- On a covering of any object, a locally surjective pairing of presheaves of modules admits a dual
basis: finitely many sections of each factor whose pairings sum to `1`. -/
theorem exists_dualBasis_cover
    {Lp Np : PresheafOfModules.{w} (ringPresheaf O)}
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    [PresheafOfModules.IsLocallySurjective J ψ] (U : C) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ (n : ℕ) (x : Fin n → Lp.obj (op V)) (y : Fin n → Np.obj (op V)),
        ∑ j, ψ.app (op V) (x j ⊗ₜ y j) = (1 : O.obj (op V)) := by
  classical
  refine ⟨Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map ψ) (1 : O.obj (op U)),
    Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map ψ) _, ?_⟩
  rintro V g ⟨t, ht⟩
  obtain ⟨n, x, y, hxy⟩ := exists_fin_tmul_eq t
  refine ⟨n, x, y, ?_⟩
  exact (map_sum _ _ _).symm.trans ((congrArg (fun z ↦ ψ.app (op V) z) hxy).trans
    (ht.trans (PresheafOfModules.unit_map_one _ _)))

/-- If the braiding of `M` with itself is multiplication by `c` over `X`, then `c • (a ⊗ a)` and `a
⊗ a` have the same image in the tensor product sheaf. -/
private theorem unit_app_smul_tmul_self {Mp : PresheafOfModules.{w} (𝒮).obj}
    (hMp : Presheaf.IsSheaf J Mp.presheaf) {X : Cᵒᵖ} {c : (𝒮).obj.obj X}
    (hc : ∀ s : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} 𝓡).obj
      (⟨Mp, hMp⟩ : SheafOfModules.{w} 𝒮)).obj (⟨Mp, hMp⟩ : SheafOfModules.{w} 𝒮)).val.obj X,
        (tensorSheafBraiding O hO (⟨Mp, hMp⟩ : SheafOfModules.{w} 𝒮) ⟨Mp, hMp⟩).hom.val.app X s =
          @HSMul.hSMul ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} 𝓡).obj.obj X) _ _ _ c s)
    (a : Mp.obj X) :
    ((Tensor.sheafificationAdjunction 𝓡).unit.app (Mp ⊗ Mp)).app X
        (c • (a ⊗ₜ[(𝒮).obj.obj X] a)) =
      ((Tensor.sheafificationAdjunction 𝓡).unit.app (Mp ⊗ Mp)).app X (a ⊗ₜ[(𝒮).obj.obj X] a) :=
  ((((Tensor.sheafificationAdjunction 𝓡).unit.app (Mp ⊗ Mp)).app X).hom.map_smul c
    (a ⊗ₜ[(𝒮).obj.obj X] a)).trans
    ((hc (((Tensor.sheafificationAdjunction 𝓡).unit.app (Mp ⊗ Mp)).app X (a ⊗ₜ a))).symm.trans
      (Tensor.unit_naturality_apply (R := 𝓡) (β_ Mp Mp).hom X (a ⊗ₜ a)))

/-- Let `c` be a compatible family of sections of the structure sheaf such that `c • (a ⊗ a)` and `a
⊗ a` have the same image in the tensor product sheaf for every section `a`. -/
private theorem exists_cover_eq_one {Mp Np : PresheafOfModules.{w} (𝒮).obj}
    (ψ : Mp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (𝒮).obj)) {c : ∀ X : Cᵒᵖ, (𝒮).obj.obj X}
    (hcnat : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), (𝒮).obj.map f (c X) = c Y)
    (hfix : ∀ (X : Cᵒᵖ) (a : Mp.obj X),
      ((Tensor.sheafificationAdjunction 𝓡).unit.app (Mp ⊗ Mp)).app X
          (c X • (a ⊗ₜ[(𝒮).obj.obj X] a)) =
        ((Tensor.sheafificationAdjunction 𝓡).unit.app (Mp ⊗ Mp)).app X (a ⊗ₜ[(𝒮).obj.obj X] a))
    {V : C} {n : ℕ} {x : Fin n → Mp.obj (op V)} {y : Fin n → Np.obj (op V)}
    (hxy : ∑ j, ψ.app (op V) (x j ⊗ₜ y j) = (1 : O.obj (op V))) :
    ∃ S ∈ J V, ∀ ⦃W : C⦄ (g : W ⟶ V), S g → c (op W) = 1 := by
  obtain ⟨S, hS, hSx⟩ := exists_sieve_forall
    (fun k ↦ Presheaf.equalizerSieve (F := (Mp ⊗ Mp).presheaf) (X := op V)
      (c (op V) • (x k ⊗ₜ[(𝒮).obj.obj (op V)] x k)) (x k ⊗ₜ[(𝒮).obj.obj (op V)] x k))
    (fun k ↦ Presheaf.equalizerSieve_mem J ((PresheafOfModules.toPresheaf _).map
      ((Tensor.sheafificationAdjunction 𝓡).unit.app (Mp ⊗ Mp))) _ _ (hfix (op V) (x k)))
  refine ⟨S, hS, fun W g hg ↦ eq_one_of_dualBasis_smul_tmul_self (ψ.app (op W)).hom
    (fun k ↦ Mp.map g.op (x k)) (fun k ↦ Np.map g.op (y k)) ?_ fun k ↦ ?_⟩
  · refine (Finset.sum_congr rfl fun k _ ↦
      PresheafOfModules.naturality_apply ψ g.op (x k ⊗ₜ y k)).trans ?_
    refine ((map_sum _ _ _).symm.trans (congrArg _ hxy)).trans ?_
    exact PresheafOfModules.unit_map_one _ g.op
  · have h : (Mp ⊗ Mp).map g.op (c (op V) • (x k ⊗ₜ[(𝒮).obj.obj (op V)] x k)) =
        (Mp ⊗ Mp).map g.op (x k ⊗ₜ[(𝒮).obj.obj (op V)] x k) := hSx g hg k
    exact (congrArg (fun z ↦ z • (Mp ⊗ Mp).map g.op (x k ⊗ₜ[(𝒮).obj.obj (op V)] x k))
      (hcnat g.op)).symm.trans
      (((Mp ⊗ Mp).map_smul g.op (c (op V)) (x k ⊗ₜ[(𝒮).obj.obj (op V)] x k)).symm.trans h)

/-- The braiding of an invertible sheaf of modules with itself is the identity. -/
theorem tensorSheafBraiding_self_eq_refl (M : SheafOfModules.{w} 𝒮) [IsInvertible O hO M] :
    tensorSheafBraiding O hO M M = Iso.refl _ := by
  obtain ⟨Mp, hMp, rfl⟩ : ∃ (Mp : PresheafOfModules.{w} (𝒮).obj)
      (hMp : Presheaf.IsSheaf J Mp.presheaf), M = (⟨Mp, hMp⟩ : SheafOfModules.{w} 𝒮) :=
    ⟨M.val, M.isSheaf, rfl⟩
  obtain ⟨Np, ψ, hsurj, hinj⟩ := exists_locallyBijective_pairing (hO := hO) hMp inferInstance
  obtain ⟨c, hcnat, hc⟩ := exists_braiding_smul O hO (⟨Mp, hMp⟩ : SheafOfModules.{w} 𝒮)
  have hdown : ∀ {Y Z : C} (g : Z ⟶ Y), c (op Y) = 1 → c (op Z) = 1 := fun {Y Z} g h ↦ by
    rw [← hcnat g.op, h]
    exact PresheafOfModules.unit_map_one _ g.op
  set T : (U : C) → Sieve U := fun U ↦
    { arrows := fun V _ ↦ c (op V) = 1
      downward_closed := fun hf g ↦ hdown g hf }
  have hT : ∀ U : C, T U ∈ J U := fun U ↦ by
    obtain ⟨S₁, hS₁, hS₁x⟩ := exists_dualBasis_cover (J := J) O ψ U
    refine J.transitive hS₁ (T U) fun {V} {g} hg ↦ ?_
    obtain ⟨n, x, y, hxy⟩ := hS₁x g hg
    obtain ⟨S₂, hS₂, h⟩ := exists_cover_eq_one O hO ψ hcnat
      (fun X a ↦ unit_app_smul_tmul_self O hO hMp (hc X) a) hxy
    exact J.superset_covering (fun W g' hg' ↦ h g' hg') hS₂
  have hone : ∀ X : Cᵒᵖ, c X = 1 := fun X ↦
    (SheafOfModules.unit 𝒮).isSheaf.isSeparated X.unop (T X.unop) (hT X.unop) (c X)
      (1 : (𝒮).obj.obj (op X.unop)) fun Y f hf ↦
        (hcnat f.op).trans (hf.trans (PresheafOfModules.unit_map_one _ f.op).symm)
  refine Iso.ext (SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun X ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
  rw [hc X s, hone X]
  exact (ModuleCat.isModule _).one_smul s

end DCAG.SheafOfModules

end
