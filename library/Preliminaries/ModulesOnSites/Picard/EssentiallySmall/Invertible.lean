/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/EssentiallySmall/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PicardSchemesOfCurves.EssentiallySmall.SmallModel
public import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# The invertible modules on a ringed site are essentially small

## References

* [Stacks Project, Tag 040B](https://stacks.math.columbia.edu/tag/040B)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {Lp Np : PresheafOfModules.{w} (ringPresheaf
    O)}

section Pairing

/-- A pairing `ψ : L ⊗ N ⟶ O` over an object `X`, as a linear map. -/
def pairingLin
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    (X : Cᵒᵖ) :
    (Lp.obj X) ⊗[O.obj X] (Np.obj X) →ₗ[O.obj X] O.obj X :=
  ((PresheafOfModules.evaluation _ X).map ψ).hom

/-- The pairing commutes with restriction. -/
theorem map_pairingLin_tmul
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (v : Lp.obj X) (z : Np.obj X) :
    (ringPresheaf O).map f (pairingLin ψ X (v ⊗ₜ
      z))
      = pairingLin ψ Y (Lp.map f v ⊗ₜ Np.map f z) :=
  (PresheafOfModules.naturality_apply ψ f (v ⊗ₜ[O.obj X] z)).symm

/-- The linear map `v ⊗ z ↦ ψ(a ⊗ z) • v` of a section `a` of `L`. -/
def smulPairing
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    (X : Cᵒᵖ) (a : Lp.obj X) :
    (Lp.obj X) ⊗[O.obj X] (Np.obj X) →ₗ[O.obj X] Lp.obj X :=
  TensorProduct.lift
    (LinearMap.flip (LinearMap.lsmul (O.obj X) (Lp.obj X) ∘ₗ
      (pairingLin ψ X ∘ₗ TensorProduct.mk (O.obj X) (Lp.obj X) (Np.obj X) a)))

end Pairing

/-- Let `ψ : L ⊗ N ⟶ O` be a locally injective pairing with `L` a sheaf. If `ψ(d ⊗ y) = 0`, then
`ψ(x ⊗ y) d = 0`. -/
private theorem pairingLin_smul_eq_zero
    (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    [PresheafOfModules.IsLocallyInjective J ψ]
    {W : C} (x d : Lp.obj (op W)) (y : Np.obj (op W)) (h : pairingLin ψ (op W) (d ⊗ₜ y) = 0) :
    (pairingLin ψ (op W) (x ⊗ₜ y)) • d = 0 := by
  have hmem : Presheaf.equalizerSieve (F := (Lp ⊗ Np).presheaf) (X := op W)
      (d ⊗ₜ y) 0 ∈ J W := by
    refine Presheaf.equalizerSieve_mem J
      ((PresheafOfModules.toPresheaf
        (ringPresheaf O)).map ψ) _ _ ?_
    exact h.trans (map_zero _).symm
  refine hLp.isSeparated W _ hmem _ _ ?_
  intro W' g hg
  have hz : (Lp.map g.op d ⊗ₜ Np.map g.op y :
      (Lp.obj (op W')) ⊗[O.obj (op W')] (Np.obj (op W'))) = 0 := by
    have h0 : (Lp ⊗ Np).presheaf.map g.op (d ⊗ₜ y)
        = (Lp ⊗ Np).presheaf.map g.op 0 := hg
    rw [map_zero] at h0
    exact h0
  have hs := congrArg (smulPairing ψ (op W') (Lp.map g.op x)) hz
  rw [map_zero] at hs
  have e2 : Lp.map g.op ((pairingLin ψ (op W) (x ⊗ₜ y)) • d)
      = (0 : Lp.obj (op W')) := by
    rw [PresheafOfModules.map_smul, map_pairingLin_tmul]
    exact hs
  exact e2.trans (map_zero _).symm

/-- Let `ψ : L ⊗ N ⟶ O` be a locally injective pairing with `L` a sheaf. If `∑ j, ψ(x_j ⊗ y_j) = 1`,
then a section `v` of `L` is determined by the `ψ(v ⊗ y_j)`. -/
theorem injective_pairingCoords
    (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    [PresheafOfModules.IsLocallyInjective J ψ]
    {W : C} {n : ℕ} (x : Fin n → Lp.obj (op W)) (y : Fin n → Np.obj (op W))
    (hxy : ∑ j, pairingLin ψ (op W) (x j ⊗ₜ y j) = 1) :
    Function.Injective
      (fun (v : Lp.obj (op W)) (j : Fin n) ↦ pairingLin ψ (op W) (v ⊗ₜ y j)) := by
  intro v v' h
  rw [← sub_eq_zero]
  set d : Lp.obj (op W) := v - v' with hd
  have h1 : ∀ j, pairingLin ψ (op W) (d ⊗ₜ y j) = 0 := by
    intro j
    rw [hd, TensorProduct.sub_tmul, map_sub]
    exact sub_eq_zero_of_eq (congrFun h j)
  rw [← one_smul (O.obj (op W)) d, ← hxy, Finset.sum_smul]
  exact Finset.sum_eq_zero fun j _ ↦
    pairingLin_smul_eq_zero hLp ψ (x j) d (y j) (h1 j)

/-- Let `ψ : L ⊗ N ⟶ O` be a locally injective pairing with `L` a sheaf. If `1` is a value of `ψ`
over `W`, then the sections of `L` over `W` embed in the finite tuples of sections of `O`. -/
private theorem exists_injective_of_pairingLin_eq_one
    (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    [PresheafOfModules.IsLocallyInjective J ψ]
    {W : C} (t : (Lp.obj (op W)) ⊗[O.obj (op W)] (Np.obj (op W)))
    (ht : pairingLin ψ (op W) t = 1) :
    ∃ f : Lp.obj (op W) → Σ n : ℕ, (Fin n → O.obj (op W)), Function.Injective f := by
  obtain ⟨n, x, y, rfl⟩ := exists_fin_tmul_eq t
  rw [map_sum] at ht
  exact ⟨fun v ↦ ⟨n, fun j ↦ pairingLin ψ (op W) (v ⊗ₜ y j)⟩, fun v v' h ↦
    injective_pairingCoords hLp ψ x y ht (eq_of_heq (Sigma.mk.injEq .. ▸ h).2)⟩

/-- The families of finite tuples of sections of `O`, indexed by the arrows to `X`. -/
def invertibleSectionBound (O : Cᵒᵖ ⥤ CommRingCat.{w}) (X : Cᵒᵖ) : Type (max u v w) :=
  ∀ W : C, (W ⟶ X.unop) → Σ n : ℕ, (Fin n → O.obj (op W))

section Bound

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The sections over `U` of an invertible sheaf of modules embed in `invertibleSectionBound O (op
U)`. -/
theorem exists_injective_invertibleSectionBound
    (hO : Presheaf.IsSheaf J (ringPresheaf O))
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) [hL :
      IsInvertible O hO L]
    (U : C) :
    ∃ f : L.val.obj (op U) → invertibleSectionBound O (op U), Function.Injective f := by
  obtain ⟨Lp, hLp, rfl⟩ : ∃ (Lp : PresheafOfModules.{w}
    (ringPresheaf O))
      (hLp : Presheaf.IsSheaf J Lp.presheaf),
      L = (⟨Lp, hLp⟩ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
        O hO)) :=
    ⟨L.val, L.isSheaf, rfl⟩
  obtain ⟨Np, ψ, hsurj, hinj⟩ :=
    exists_locallyBijective_pairing (hO := hO) hLp inferInstance
  set S : Sieve U := Presheaf.imageSieve
    ((PresheafOfModules.toPresheaf (ringPresheaf
      O)).map ψ)
    (1 : O.obj (op U))
  have hS : S ∈ J U := Presheaf.imageSieve_mem J _ _
  have key : ∀ (W : C) (g : W ⟶ U),
      ∃ f : Lp.obj (op W) → Σ n : ℕ, (Fin n → O.obj (op W)),
        S.arrows g → Function.Injective f := fun W g ↦ by
    by_cases hg : S.arrows g
    · obtain ⟨t, ht⟩ := hg
      obtain ⟨f, hf⟩ := exists_injective_of_pairingLin_eq_one hLp ψ t
        (ht.trans (PresheafOfModules.unit_map_one _ _))
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun _ ↦ ⟨0, Fin.elim0⟩, fun h ↦ absurd h hg⟩
  choose F hF using key
  refine ⟨fun a W g ↦ F W g (Lp.map g.op a), ?_⟩
  intro a b hab
  exact hLp.isSeparated U S hS a b
    (fun W g hg ↦ hF W g hg (congrFun (congrFun hab W) g))

/-- The invertible sheaves of modules on a ringed site form an essentially small class. -/
@[stacks 040B]
theorem essentiallySmall_isInvertible
    (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (hO : Presheaf.IsSheaf J (ringPresheaf O)) :
    ObjectProperty.EssentiallySmall.{max u v w} (IsInvertible O hO) :=
  essentiallySmall_of_exists_injective_sections _ (invertibleSectionBound O)
    fun L hL X ↦ exists_injective_invertibleSectionBound hO L (hL := hL) X.unop

end Bound

end DCAG.SheafOfModules

namespace DCAG.Picard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The Picard group of a ringed site is small. -/
theorem small_picardGroup :
    Small.{max u v w} (DCAG.SheafOfModules.PicardGroup O hO) :=
  have := DCAG.SheafOfModules.locallySmall
    (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) (C := C) (J := J)
  have := DCAG.SheafOfModules.essentiallySmall_isInvertible O hO
  small_picardGroup_of_essentiallySmall O hO

end DCAG.Picard
