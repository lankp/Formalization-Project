/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleModuleEndomorphismOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import SchemeTheory.Varieties.EulerChar.CohomologyLinear

/-!
# Endomorphisms of an invertible module over a field are the scalars

Let `f : X ⟶ Spec k` be a scheme over a field whose global functions are the constants, that is,
`k → Γ(X, 𝒪_X)` is an isomorphism. For the `k`-linear structure
`AlgebraicGeometry.modulesLinearOverField` on `𝒪_X`-modules, the endomorphisms of an invertible
`𝒪_X`-module `ℒ` are exactly the scalars: `c ↦ c • 𝟙 ℒ` is a `k`-linear isomorphism
`k ≃ End(ℒ)`, so `dim_k End(ℒ) = 1`.

## Main definitions

* `AlgebraicGeometry.endLinearEquivOfIsInvertible`: the isomorphism `k ≃ₗ[k] End(ℒ)`.

## Main results

* `AlgebraicGeometry.exists_eq_smul_id_unit`: an endomorphism of `𝒪_X` is a scalar.
* `AlgebraicGeometry.exists_eq_smul_id_of_isInvertible`: an endomorphism of an invertible
  module is a scalar.
* `AlgebraicGeometry.id_ne_zero_of_isInvertible`: the identity of an invertible module is not
  zero.
* `AlgebraicGeometry.finrank_end_eq_one_of_isInvertible`: `dim_k End(ℒ) = 1`.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]

include f

/-- Let `X` be a scheme over a field `k` whose global functions are the constants. Then every
endomorphism of `𝒪_X` is `c • 𝟙` for some `c ∈ k`. -/
theorem exists_eq_smul_id_unit
    (χ : structureSheafModule X ⟶ structureSheafModule X) :
    letI := modulesLinearOverField k f
    ∃ c : k, χ = c • 𝟙 (structureSheafModule X) := by
  let := modulesLinearOverField k f
  obtain ⟨a, rfl⟩ := IntegralTransformQcoh.sectionScalar_unit_surjective X χ
  set g := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop
  refine ⟨(inv g).hom a, ?_⟩
  have ha : f.appTop ((Scheme.ΓSpecIso (.of k)).inv ((inv g).hom a)) = a :=
    congrArg (fun φ : Γ(X, ⊤) ⟶ Γ(X, ⊤) ↦ φ.hom a) (IsIso.inv_hom_id g)
  have hb := IntegralTransformQcoh.sectionScalar_base k (Over.mk f) ((inv g).hom a)
    (structureSheafModule X)
  rw [← hb]
  exact congrArg (fun b ↦ IntegralTransformQcoh.sectionScalar X b _) ha.symm

/-- On a scheme over a field `k` whose global functions are the constants, the identity of `𝒪_X` is
not zero. -/
theorem id_structureSheafModule_ne_zero : 𝟙 (structureSheafModule X) ≠ 0 := by
  intro h0
  have h := congrArg (fun χ : structureSheafModule X ⟶ structureSheafModule X ↦
    (χ.val.app (op ⊤)).hom (1 : X.ringCatSheaf.obj.obj (op ⊤))) h0
  change (1 : Γ(X, ⊤)) = 0 at h
  have h1 := congrArg (inv ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)).hom h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

omit [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] in
/-- For an invertible module `ℒ` on a scheme over a field `k` there is a `k`-linear bijection
`End(𝒪_X) → End(ℒ)` which sends the identity to the identity. It is given by the functor `ℒ ⊗ -`, an
equivalence by [Stacks, Tag 01CS], and the isomorphism `ℒ ⊗ 𝒪_X ≅ ℒ`. -/
private theorem exists_linearMap_end_unit (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    letI := modulesLinearOverField k f
    ∃ E : (structureSheafModule X ⟶ structureSheafModule X) →ₗ[k] (L ⟶ L),
      Function.Bijective E ∧ E (𝟙 _) = 𝟙 L := by
  let := modulesLinearOverField k f
  let T : X.Modules ⥤ X.Modules :=
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        (ringSheafCond X)⟩).obj L
  have hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := ‹_›
  have : T.Linear k := tensorLeft_linear k (Over.mk f) L
  have : T.IsEquivalence :=
    DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence X.presheaf X.ringCatSheaf.2 L
  have : T.Additive := Functor.additive_of_preserves_binary_products T
  have := DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf
    X.ringCatSheaf.2 L
  let e : T.obj (structureSheafModule X) ≅ L :=
    (DCAG.SheafOfModules.TensorPower.tensorLeftIsoTensorRight X.presheaf X.ringCatSheaf.2
      L).app _ ≪≫ DCAG.SheafOfModules.TensorPower.tensorPowerOneIso X.presheaf
        X.ringCatSheaf.2 L
  refine ⟨(Linear.homCongr k e e).toLinearMap ∘ₗ T.mapLinearMap k,
    (Linear.homCongr k e e).bijective.comp ⟨T.map_injective, T.map_surjective⟩, ?_⟩
  simp [Linear.homCongr_apply]

variable (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- Let `X` be a scheme over a field `k` whose global functions are the constants, and let `ℒ` be an
invertible `𝒪_X`-module. Then every endomorphism of `ℒ` is `c • 𝟙 ℒ` for some `c ∈ k`. -/
theorem exists_eq_smul_id_of_isInvertible (φ : L ⟶ L) :
    letI := modulesLinearOverField k f
    ∃ c : k, φ = c • 𝟙 L := by
  let := modulesLinearOverField k f
  obtain ⟨E, hE, hE1⟩ := exists_linearMap_end_unit k f L
  obtain ⟨χ, rfl⟩ := hE.2 φ
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_unit k f χ
  exact ⟨c, by rw [map_smul, hE1]⟩

/-- On a scheme over a field `k` whose global functions are the constants, the identity of an
invertible module is not zero. -/
theorem id_ne_zero_of_isInvertible : 𝟙 L ≠ 0 := by
  let := modulesLinearOverField k f
  obtain ⟨E, hE, hE1⟩ := exists_linearMap_end_unit k f L
  rw [← hE1, ← map_zero E]
  exact fun h ↦ id_structureSheafModule_ne_zero k f (hE.1 h)

/-- On a scheme over a field `k` whose global functions are the constants, `c ↦ c • 𝟙 ℒ` is a
`k`-linear isomorphism from `k` onto `End(ℒ)`, for every invertible module `ℒ`. The `k`-linear
structure is `AlgebraicGeometry.modulesLinearOverField`. -/
def endLinearEquivOfIsInvertible :
    letI := modulesLinearOverField k f
    k ≃ₗ[k] (L ⟶ L) :=
  letI := modulesLinearOverField k f
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (L ⟶ L) (𝟙 L))
    ⟨fun _ _ h ↦ smul_left_injective k (id_ne_zero_of_isInvertible k f L) h,
      fun φ ↦ (exists_eq_smul_id_of_isInvertible k f L φ).imp fun _ h ↦ h.symm⟩

/-- The isomorphism `k ≃ End(ℒ)` sends a scalar `c` to `c • 𝟙 ℒ`. -/
@[simp]
theorem endLinearEquivOfIsInvertible_apply (c : k) :
    letI := modulesLinearOverField k f
    endLinearEquivOfIsInvertible k f L c = c • 𝟙 L :=
  rfl

/-- `dim_k End(ℒ) = 1` for an invertible module `ℒ` on a scheme over a field `k` whose global
functions are the constants, for the `k`-linear structure
`AlgebraicGeometry.modulesLinearOverField`. -/
theorem finrank_end_eq_one_of_isInvertible :
    letI := modulesLinearOverField k f
    Module.finrank k (L ⟶ L) = 1 :=
  let := modulesLinearOverField k f
  (endLinearEquivOfIsInvertible k f L).finrank_eq.symm.trans (Module.finrank_self k)

end AlgebraicGeometry
