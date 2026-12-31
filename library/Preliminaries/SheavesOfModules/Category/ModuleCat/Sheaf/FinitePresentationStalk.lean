/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# The locus where a section of an invertible module does not vanish

## Main definitions

* `DCAG.SheafOfModules.nonvanishingLocus`: the set `X_s` of the points `x` with `s_x ∉ 𝔪_x L_x`, for
  a global section `s` of `L`.
* `DCAG.SheafOfModules.tensorPairing`: the pairing `L(W) × N(W) → 𝒪_X(W)` of an isomorphism `L ⊗ N ≅
  𝒪_X`.
* `DCAG.SheafOfModules.stalkPairing`: the isomorphism `L_x ⊗ N_x ≅ 𝒪_{X, x}` of an isomorphism `L ⊗
  N ≅ 𝒪_X`.
* `DCAG.SheafOfModules.nonvanishingOpen`: the open set where a section of an invertible module does
  not vanish.

## Main results

* `DCAG.SheafOfModules.exists_tmul_eq_one`: Let `M ⊗ P ≅ R` for a local ring `R`. If `s ∉ 𝔪 M`, then
  `s` has pairing `1` with an element of `P`.
* `DCAG.SheafOfModules.mem_nonvanishingLocus_iff`: a section `s` does not vanish at `x` if and only
  if it has pairing `1` with a section of `N` near `x`.
* `DCAG.SheafOfModules.isOpen_nonvanishingLocus`: the locus where a section of an invertible module
  does not vanish is open.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

open CategoryTheory TensorProduct Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

section LocalAlgebra

variable {R : Type u} [CommRing R] {M P : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- The isomorphism `a ⊗ (b ⊗ c) ↦ Θ (a ⊗ c) • b` for `Θ : M ⊗ P ≅ R`. -/
noncomputable def tensorContract (Θ : M ⊗[R] P ≃ₗ[R] R) : M ⊗[R] (M ⊗[R] P) ≃ₗ[R] M :=
  (TensorProduct.assoc R M M P).symm.trans <|
    (TensorProduct.congr (TensorProduct.comm R M M) (LinearEquiv.refl R P)).trans <|
      (TensorProduct.assoc R M M P).trans <|
        (TensorProduct.congr (LinearEquiv.refl R M) Θ).trans (TensorProduct.rid R M)

/-- The isomorphism `tensorContract` on a tensor. -/
lemma tensorContract_apply (Θ : M ⊗[R] P ≃ₗ[R] R) (a b : M) (c : P) :
    tensorContract Θ (a ⊗ₜ (b ⊗ₜ c)) = Θ (a ⊗ₜ c) • b := by
  simp [tensorContract]

/-- The automorphism `m ↦ ∑ Θ (m ⊗ cᵢ) • bᵢ` of `M`, where `Θ⁻¹ 1 = ∑ bᵢ ⊗ cᵢ`. -/
noncomputable def pairingAut (Θ : M ⊗[R] P ≃ₗ[R] R) : M ≃ₗ[R] M :=
  (TensorProduct.rid R M).symm.trans <|
    (TensorProduct.congr (LinearEquiv.refl R M) Θ.symm).trans (tensorContract Θ)

/-- The automorphism `pairingAut` as a contraction. -/
lemma pairingAut_apply (Θ : M ⊗[R] P ≃ₗ[R] R) (m : M) :
    pairingAut Θ m = tensorContract Θ (m ⊗ₜ Θ.symm 1) := by
  simp [pairingAut]

/-- The contraction of `s ⊗ ξ` lies in `I M` if all values `Θ (s ⊗ c)` lie in `I`. -/
lemma contract_mem_smul (Θ : M ⊗[R] P ≃ₗ[R] R) (I : Ideal R) (s : M)
    (hs : ∀ n : P, Θ (s ⊗ₜ n) ∈ I) (ξ : M ⊗[R] P) :
    tensorContract Θ (s ⊗ₜ ξ) ∈ I • (⊤ : Submodule R M) := by
  induction ξ with
  | tmul b c => rw [tensorContract_apply]; exact Submodule.smul_mem_smul (hs c) Submodule.mem_top
  | add y z hy hz =>
      rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ hy hz

/-- Equal structures of module give the same submodule `I M`. -/
lemma mem_smul_top_congr {S : Type u} [CommRing S] {Q : Type u} [AddCommGroup Q]
    {inst₁ inst₂ : Module S Q} (h : inst₁ = inst₂) (I : Ideal S) (m : Q) :
    (m ∈ letI := inst₁; I • (⊤ : Submodule S Q)) ↔
      (m ∈ letI := inst₂; I • (⊤ : Submodule S Q)) := by
  subst h
  exact Iff.rfl

variable [IsLocalRing R]

/-- Let `M ⊗ P ≅ R` for a local ring `R`.  If `s ∉ 𝔪 M`, then `s` has pairing `1` with an element of
`P`. -/
theorem exists_tmul_eq_one (Θ : M ⊗[R] P ≃ₗ[R] R) (s : M)
    (hs : s ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) :
    ∃ n : P, Θ (s ⊗ₜ n) = 1 := by
  set J : Ideal R := Submodule.map (Θ.toLinearMap ∘ₗ TensorProduct.mk R M P s)
    (⊤ : Submodule R P) with hJ
  by_cases hJtop : J = ⊤
  · have h : (1 : R) ∈ J := hJtop ▸ Submodule.mem_top
    obtain ⟨n, -, hn⟩ := h
    exact ⟨n, hn⟩
  · exfalso
    have hJm : ∀ n : P, Θ (s ⊗ₜ n) ∈ IsLocalRing.maximalIdeal R := fun n ↦
      IsLocalRing.le_maximalIdeal hJtop ⟨n, Submodule.mem_top, rfl⟩
    have h1 : pairingAut Θ s ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
      rw [pairingAut_apply]
      exact contract_mem_smul Θ _ s hJm _
    refine hs ?_
    have h2 : Submodule.map (pairingAut Θ : M →ₗ[R] M)
        (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M))
        = IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'']
      congr 1
      exact Submodule.eq_top_iff'.2 fun y ↦
        ⟨(pairingAut Θ).symm y, Submodule.mem_top, by simp⟩
    rw [← h2] at h1
    obtain ⟨y, hy, hy2⟩ := h1
    rwa [← (pairingAut Θ).injective hy2]

/-- An element with pairing `1` does not lie in `𝔪 M`. -/
theorem notMem_smul_of_tmul_eq_one (Θ : M ⊗[R] P ≃ₗ[R] R) (s : M) (n : P)
    (h : Θ (s ⊗ₜ n) = 1) :
    s ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  intro hs
  have h1 : s ⊗ₜ[R] n ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (M ⊗[R] P)) := by
    refine Submodule.smul_induction_on hs ?_ ?_
    · intro a ha y _
      rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ hy hz
  have h2 : Θ (s ⊗ₜ[R] n) ∈ IsLocalRing.maximalIdeal R := by
    refine Submodule.smul_induction_on h1 ?_ ?_
    · intro a ha y _
      rw [map_smul]
      exact Ideal.mul_mem_right _ _ ha
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  rw [h] at h2
  exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal R).ne_top h2

end LocalAlgebra

section Stalks

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : RingedSpace.{u, u})

/-- Every element of a stalk is a germ. -/
lemma exists_grpGerm_eq (F : PresheafOfModules.{u} (O X)) (x : X.carrier)
    (m : grpStalk X F x) :
    ∃ (U : Opens X.carrier) (hxU : x ∈ U) (t : F.obj (op U)), grpGerm X F x U hxU t = m := by
  obtain ⟨U, hxU, t, ht⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) F.presheaf m
  exact ⟨U, hxU, t, ht⟩

/-- The germ of the restriction of a global section is that of the section. -/
private lemma grpGerm_map_top (F : PresheafOfModules.{u} (O X)) (x : X.carrier)
    (W : Opens X.carrier) (hxW : x ∈ W) (t : F.obj (op ⊤)) :
    grpGerm X F x W hxW (F.map (homOfLE (le_top (a := W))).op t)
      = grpGerm X F x ⊤ trivial t :=
  TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) F.presheaf
    (homOfLE (le_top (a := W))) x hxW t

/-- On stalks, the inverse of an isomorphism after it is the identity. -/
lemma stalkMapL_hom_inv {F G : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ G)
    (x : X.carrier) (m : grpStalk X F.val x) :
    stalkMapL X G.val F.val e.inv.val x (stalkMapL X F.val G.val e.hom.val x m) = m := by
  obtain ⟨U, hxU, t, rfl⟩ := exists_grpGerm_eq X F.val x m
  rw [stalkMapL_germ, stalkMapL_germ]
  congr 1
  have h : ((e.hom ≫ e.inv).val.app (op U)).hom t = t := by rw [e.hom_inv_id]; rfl
  exact h

/-- The isomorphism of stalks of an isomorphism of modules. -/
noncomputable def stalkLinearEquiv {F G : SheafOfModules.{u} (structureSheafRing X)}
    (e : F ≅ G) (x : X.carrier) :
    grpStalk X F.val x ≃ₗ[ringStalk X x] grpStalk X G.val x :=
  LinearEquiv.ofLinearMap (stalkMapL X F.val G.val e.hom.val x)
    (stalkMapL X G.val F.val e.inv.val x)
    (LinearMap.ext fun m ↦ stalkMapL_hom_inv X e.symm x m)
    (LinearMap.ext fun m ↦ stalkMapL_hom_inv X e x m)

/-- The isomorphism `stalkLinearEquiv` on germs. -/
lemma stalkLinearEquiv_germ {F G : SheafOfModules.{u} (structureSheafRing X)}
    (e : F ≅ G) (x : X.carrier) (U : Opens X.carrier) (hxU : x ∈ U) (t : F.val.obj (op U)) :
    stalkLinearEquiv X e x (grpGerm X F.val x U hxU t)
      = grpGerm X G.val x U hxU ((e.hom.val.app (op U)).hom t) :=
  stalkMapL_germ X e.hom.val x U hxU t

/-- The structure of `𝒪_{X, x}`-module on a stalk is that of Mathlib. -/
lemma stalkModule_eq (F : PresheafOfModules.{u} (O X)) (x : X.carrier) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X F x
      = PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F x :=
  rfl

/-! ### The stalk of the structure sheaf as a module over itself -/

/-- The section `1` of the structure sheaf over `W`. -/
noncomputable def unitSection (W : Opens X.carrier) :
    (SheafOfModules.unit (structureSheafRing X)).val.obj (op W) :=
  (1 : ToType ((structureSheafRing X).obj.obj (op W)))

/-- The germ of `1` at `x`. -/
noncomputable def unitGerm (x : X.carrier) :
    grpStalk X (SheafOfModules.unit (structureSheafRing X)).val x :=
  grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x ⊤ trivial (unitSection X ⊤)

/-- The germ of the section `1` is the germ `1`. -/
lemma grpGerm_unitSection (x : X.carrier) (W : Opens X.carrier) (hxW : x ∈ W) :
    grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x W hxW (unitSection X W)
      = unitGerm X x := by
  have h : ((SheafOfModules.unit (structureSheafRing X)).val.map
      (homOfLE (le_top (a := W))).op).hom (unitSection X ⊤) = unitSection X W :=
    map_one ((structureSheafRing X).obj.map (homOfLE (le_top (a := W))).op).hom
  rw [unitGerm, ← h]
  exact grpGerm_map_top X _ x W hxW _

/-- The product of the germ of `α` with the germ `1` is the germ of `α`. -/
lemma ringGerm_smul_unitGerm (x : X.carrier) (W : Opens X.carrier) (hxW : x ∈ W)
    (α : (SheafOfModules.unit (structureSheafRing X)).val.obj (op W)) :
    ringGerm X x W hxW α • unitGerm X x
      = grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x W hxW α := by
  rw [← grpGerm_unitSection X x W hxW,
    ← stalkModule_germ_smul X (SheafOfModules.unit (structureSheafRing X)).val x W hxW α
      (unitSection X W)]
  congr 1
  exact mul_one (show X.presheaf.obj (op W) from α)

/-- The stalk of the structure sheaf as a module is `𝒪_{X, x}`. -/
noncomputable def unitStalkLinearEquiv (x : X.carrier) :
    ringStalk X x ≃ₗ[ringStalk X x]
      grpStalk X (SheafOfModules.unit (structureSheafRing X)).val x :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ringStalk X x) _ (unitGerm X x)) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
    · intro a ha
      obtain ⟨W, hxW, α, rfl⟩ := X.presheaf.exists_germ_eq a
      have h0 : grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x W hxW α = 0 := by
        rw [← ringGerm_smul_unitGerm X x W hxW α]
        exact ha
      have hz : grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x W hxW α
          = grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x W hxW 0 := by
        rw [h0, map_zero]
      obtain ⟨V, hxV, iV, jV, hV⟩ := TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{u})
        (SheafOfModules.unit (structureSheafRing X)).val.presheaf x hxW hxW α 0 hz
      have hres : (X.presheaf.map iV.op).hom α = 0 := by
        refine hV.trans ?_
        exact map_zero ((SheafOfModules.unit (structureSheafRing X)).val.presheaf.map jV.op).hom
      have hg := TopCat.Presheaf.germ_res_apply X.presheaf iV x hxV α
      rw [hres, map_zero] at hg
      exact hg.symm
    · intro q
      obtain ⟨W, hxW, α, rfl⟩ :=
        exists_grpGerm_eq X (SheafOfModules.unit (structureSheafRing X)).val x q
      exact ⟨ringGerm X x W hxW α, ringGerm_smul_unitGerm X x W hxW α⟩

/-- The isomorphism `unitStalkLinearEquiv` on germs. -/
lemma unitStalkLinearEquiv_symm_grpGerm (x : X.carrier) (W : Opens X.carrier) (hxW : x ∈ W)
    (α : (SheafOfModules.unit (structureSheafRing X)).val.obj (op W)) :
    (unitStalkLinearEquiv X x).symm
        (grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x W hxW α)
      = ringGerm X x W hxW α := by
  rw [LinearEquiv.symm_apply_eq]
  exact (ringGerm_smul_unitGerm X x W hxW α).symm

end Stalks

section Nonvanishing

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable {X : RingedSpace.{u, u}}

/-- The set `X_s` of the points `x` with `s_x ∉ 𝔪_x L_x`, for a global section `s` of `L`. -/
def nonvanishingLocus [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
    (L : SheafOfModules.{u} (structureSheafRing X)) (s : L.sections) : Set X.carrier :=
  {x | grpGerm X L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) ∉
    IsLocalRing.maximalIdeal (ringStalk X x) •
      (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x))}

variable {L N : SheafOfModules.{u} (structureSheafRing X)}
  (ψ : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(X).presheaf,
      (X).IsSheaf⟩).obj L).obj N ≅
    SheafOfModules.unit (structureSheafRing X))

/-- The pairing `L(W) × N(W) → 𝒪_X(W)` of an isomorphism `L ⊗ N ≅ 𝒪_X`. -/
noncomputable def tensorPairing (W : Opens X.carrier)
    (a : L.val.obj (op W)) (b : N.val.obj (op W)) :
    (SheafOfModules.unit (structureSheafRing X)).val.obj (op W) :=
  ψ.hom.val.app (op W) (toTensorSheafSection X L N (op W) (a ⊗ₜ[X.presheaf.obj (op W)] b))

/-- The pairing commutes with restriction. -/
lemma tensorPairing_res {V W : Opens X.carrier} (i : V ⟶ W)
    (a : L.val.obj (op W)) (b : N.val.obj (op W)) :
    (SheafOfModules.unit (structureSheafRing X)).val.map i.op (tensorPairing ψ W a b)
      = tensorPairing ψ V (L.val.map i.op a) (N.val.map i.op b) := by
  have h1 : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(X).presheaf,
      (X).IsSheaf⟩).obj L).obj N).val.map
      i.op
        (toTensorSheafSection X L N (op W) (a ⊗ₜ[X.presheaf.obj (op W)] b))
      = toTensorSheafSection X L N (op V)
        (L.val.map i.op a ⊗ₜ[X.presheaf.obj (op V)] N.val.map i.op b) :=
    (PresheafOfModules.naturality_apply
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨(X).presheaf, (X).IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)) i.op
      (a ⊗ₜ[X.presheaf.obj (op W)] b)).symm
  have h2 := PresheafOfModules.naturality_apply ψ.hom.val i.op
    (toTensorSheafSection X L N (op W) (a ⊗ₜ[X.presheaf.obj (op W)] b))
  exact h2.symm.trans (congrArg (fun z ↦ ψ.hom.val.app (op V) z) h1)

/-- The isomorphism `L_x ⊗ N_x ≅ 𝒪_{X, x}` of an isomorphism `L ⊗ N ≅ 𝒪_X`. -/
noncomputable def stalkPairing (x : X.carrier) :
    (grpStalk X L.val x) ⊗[ringStalk X x] (grpStalk X N.val x) ≃ₗ[ringStalk X x]
      ringStalk X x :=
  (tensorStalkIso X x L N).symm.trans
    ((stalkLinearEquiv X ψ x).trans (unitStalkLinearEquiv X x).symm)

/-- The pairing of germs is the germ of the pairing. -/
lemma stalkPairing_germ (x : X.carrier) (W : Opens X.carrier) (hxW : x ∈ W)
    (a : L.val.obj (op W)) (b : N.val.obj (op W)) :
    stalkPairing ψ x
        (grpGerm X L.val x W hxW a ⊗ₜ[ringStalk X x] grpGerm X N.val x W hxW b)
      = ringGerm X x W hxW (tensorPairing ψ W a b) := by
  have h : (tensorStalkIso X x L N).symm
      (grpGerm X L.val x W hxW a ⊗ₜ[ringStalk X x] grpGerm X N.val x W hxW b)
      = grpGerm X
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(X).presheaf,
            (X).IsSheaf⟩).obj L).obj N).val
        x W hxW
        (toTensorSheafSection X L N (op W) (a ⊗ₜ[X.presheaf.obj (op W)] b)) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (tensorStalkIso_germ X x L N W hxW a b).symm
  rw [stalkPairing, LinearEquiv.trans_apply, h, LinearEquiv.trans_apply]
  exact (congrArg (unitStalkLinearEquiv X x).symm (stalkLinearEquiv_germ X ψ x W hxW _)).trans
    (unitStalkLinearEquiv_symm_grpGerm X x W hxW (tensorPairing ψ W a b))

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

omit [∀ x : X.carrier, IsLocalRing (ringStalk X x)] in
/-- The germ of a global section is that of its value over a neighbourhood. -/
private theorem grpGerm_eval (L : SheafOfModules.{u} (structureSheafRing X)) (s : L.sections)
    (x : X.carrier) :
    ∀ (W : Opens X.carrier) (hxW : x ∈ W),
      grpGerm X L.val x W hxW (s.eval (op W))
        = grpGerm X L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) := by
  intro W hxW
  have hres : L.val.map (homOfLE (le_top (a := W))).op (s.eval (op ⊤)) = s.eval (op W) :=
    PresheafOfModules.sections_property s (homOfLE (le_top (a := W))).op
  rw [← hres]
  exact grpGerm_map_top X L.val x W hxW _

/-- A section `s` does not vanish at `x` if and only if it has pairing `1` with a section of `N`
near `x`. -/
theorem mem_nonvanishingLocus_iff (s : L.sections) (x : X.carrier) :
    x ∈ nonvanishingLocus L s ↔
      ∃ (W : Opens X.carrier) (_ : x ∈ W) (b : N.val.obj (op W)),
        tensorPairing ψ W (s.eval (op W)) b = unitSection X W := by
  have hgerm := grpGerm_eval L s x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_tmul_eq_one (stalkPairing ψ x)
      (grpGerm X L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤))) hx
    obtain ⟨V, hxV, b, rfl⟩ := exists_grpGerm_eq X N.val x n
    rw [← hgerm V hxV, stalkPairing_germ] at hn
    have hu : grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x V hxV
        (tensorPairing ψ V (s.eval (op V)) b)
        = grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x ⊤ (Opens.mem_top x)
          (unitSection X ⊤) := by
      rw [← ringGerm_smul_unitGerm X x V hxV (tensorPairing ψ V (s.eval (op V)) b), hn,
        one_smul, unitGerm]
    obtain ⟨W, hxW, iW, jW, hW⟩ := TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{u})
      (SheafOfModules.unit (structureSheafRing X)).val.presheaf x hxV (Opens.mem_top x)
      (tensorPairing ψ V (s.eval (op V)) b) (unitSection X ⊤) hu
    refine ⟨W, hxW, N.val.map iW.op b, ?_⟩
    have hs : L.val.map iW.op (s.eval (op V)) = s.eval (op W) :=
      PresheafOfModules.sections_property s iW.op
    rw [← hs, ← tensorPairing_res]
    refine hW.trans ?_
    exact map_one ((structureSheafRing X).obj.map jW.op).hom
  · rintro ⟨W, hxW, b, hb⟩
    have hne := notMem_smul_of_tmul_eq_one (stalkPairing ψ x)
      (grpGerm X L.val x W hxW (s.eval (op W))) (grpGerm X N.val x W hxW b) (by
        rw [stalkPairing_germ, hb]
        exact map_one (ringGerm X x W hxW))
    rw [hgerm W hxW] at hne
    exact hne

/-- The locus where a section of an invertible module does not vanish is open. -/
@[stacks 01CY "openness", ega "0 5.5.2"]
theorem isOpen_nonvanishingLocus
    (L : SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] (s : L.sections) :
    IsOpen (nonvanishingLocus L s) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨W, hxW, b, hb⟩ := (mem_nonvanishingLocus_iff ψ s x).mp hx
  exact ⟨W, fun y hy ↦ (mem_nonvanishingLocus_iff ψ s y).mpr ⟨W, hy, b, hb⟩, W.isOpen, hxW⟩

/-- The open set where a section of an invertible module does not vanish. -/
noncomputable def nonvanishingOpen (L : SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] (s : L.sections) :
    Opens X.carrier :=
  ⟨nonvanishingLocus L s, isOpen_nonvanishingLocus L s⟩

end Nonvanishing

end DCAG.SheafOfModules

end
