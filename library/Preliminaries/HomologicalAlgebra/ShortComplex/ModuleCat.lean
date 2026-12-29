/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homology classes of cycles in complexes of modules

For a short complex `S` of `R`-modules, this file gives the homology class of an element of the
kernel of `S.g`, as a linear map to `S.homology`, and the same for a cycle of a homological complex
of `R`-modules, with the facts needed to compute with it: it is surjective, it vanishes exactly on
the boundaries, and it is compatible with the maps induced in homology.

## Main definitions

* `CategoryTheory.ShortComplex.moduleCatHomologyClass`,
  `HomologicalComplex.moduleCatHomologyClass`: the homology class of a cycle.

## Main results

* `CategoryTheory.ShortComplex.moduleCatHomologyClass_eq_zero_iff`
* `CategoryTheory.ShortComplex.homologyMap_moduleCatHomologyClass`
* `HomologicalComplex.moduleCatHomologyClass_eq_zero_iff`
* `HomologicalComplex.homologyMap_moduleCatHomologyClass`
* `CategoryTheory.ShortComplex.ShortExact.δ_moduleCatHomologyClass`: the connecting homomorphism
  on classes of cycles.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] (S : ShortComplex (ModuleCat.{v} R))

/-- The homology class of a cycle: for a short complex `S` of `R`-modules, the linear map from
the kernel of `S.g` to the homology of `S`. -/
noncomputable def moduleCatHomologyClass : LinearMap.ker S.g.hom →ₗ[R] S.homology :=
  S.homologyπ.hom ∘ₗ S.moduleCatCyclesIso.inv.hom

/-- The homology class of a cycle, through the description of the homology as a quotient of
the kernel of `S.g`. -/
lemma moduleCatHomologyClass_eq (x : LinearMap.ker S.g.hom) :
    S.moduleCatHomologyClass x =
      S.moduleCatHomologyIso.inv ((LinearMap.range S.moduleCatToCycles).mkQ x) :=
  congrArg (fun φ : S.moduleCatLeftHomologyData.K ⟶ S.homology ↦ φ x) S.moduleCatCyclesIso_inv_π

/-- Every homology class is the class of a cycle. -/
lemma moduleCatHomologyClass_surjective : Function.Surjective S.moduleCatHomologyClass :=
  ((ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi S.homologyπ)).comp
    ((ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi S.moduleCatCyclesIso.inv))

/-- The homology class of a cycle is zero if and only if the cycle is a boundary. -/
lemma moduleCatHomologyClass_eq_zero_iff (x : LinearMap.ker S.g.hom) :
    S.moduleCatHomologyClass x = 0 ↔ ∃ y, S.f y = x := by
  have hinj := (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.inv).1 inferInstance
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have h₀ : (LinearMap.range S.moduleCatToCycles).mkQ x = 0 :=
      hinj (((S.moduleCatHomologyClass_eq x).symm.trans h).trans (map_zero _).symm)
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h₀
    exact ⟨y, congrArg Subtype.val hy⟩
  · have h₀ : (LinearMap.range S.moduleCatToCycles).mkQ x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨y, Subtype.ext hy⟩
    exact (S.moduleCatHomologyClass_eq x).trans
      ((congrArg S.moduleCatHomologyIso.inv h₀).trans (map_zero _))

/-- For a short complex `S` of modules, the inclusion of the cycles in the middle term sends the
cycle given by an element `x` of the kernel of `S.g` to `x`. -/
lemma iCycles_moduleCatCyclesIso_inv (x : LinearMap.ker S.g.hom) :
    S.iCycles (S.moduleCatCyclesIso.inv x) = x :=
  congrArg (fun φ : S.moduleCatLeftHomologyData.K ⟶ S.X₂ ↦ φ x) S.moduleCatCyclesIso_inv_iCycles

variable {S} in
/-- The map induced in homology by a morphism of short complexes sends the class of a cycle `x`
to the class of its image. -/
lemma homologyMap_moduleCatHomologyClass {S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S')
    (x : LinearMap.ker S.g.hom) (hx : S'.g (φ.τ₂ x) = 0) :
    homologyMap φ (S.moduleCatHomologyClass x) = S'.moduleCatHomologyClass ⟨φ.τ₂ x, hx⟩ := by
  have h : cyclesMap φ (S.moduleCatCyclesIso.inv x) = S'.moduleCatCyclesIso.inv ⟨φ.τ₂ x, hx⟩ := by
    apply (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono S'.iCycles)
    rw [iCycles_moduleCatCyclesIso_inv]
    exact (congrArg (fun ψ : S.cycles ⟶ S'.X₂ ↦ ψ (S.moduleCatCyclesIso.inv x))
      (cyclesMap_i φ)).trans (congrArg φ.τ₂ (S.iCycles_moduleCatCyclesIso_inv x))
  exact (congrArg (fun ψ : S.cycles ⟶ S'.homology ↦ ψ (S.moduleCatCyclesIso.inv x))
    (homologyπ_naturality φ)).trans (congrArg S'.homologyπ h)

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c) (i j k : ι) (hi : c.prev j = i)
  (hk : c.next j = k)

/-- The homology class of a cycle of degree `j` of a complex of `R`-modules, for `i` and `k` the
degrees before and after `j`: a linear map from the kernel of `K.d j k` to `K.homology j`. -/
noncomputable def moduleCatHomologyClass : LinearMap.ker (K.d j k).hom →ₗ[R] K.homology j :=
  (ShortComplex.homologyMap (K.isoSc' i j k hi hk).inv).hom ∘ₗ
    (K.sc' i j k).moduleCatHomologyClass

/-- Every homology class is the class of a cycle. -/
lemma moduleCatHomologyClass_surjective :
    Function.Surjective (K.moduleCatHomologyClass i j k hi hk) :=
  ((ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (ShortComplex.homologyMap (K.isoSc' i j k hi hk).inv))).comp
      (K.sc' i j k).moduleCatHomologyClass_surjective

/-- The homology class of a cycle is zero if and only if the cycle is a boundary. -/
lemma moduleCatHomologyClass_eq_zero_iff (x : LinearMap.ker (K.d j k).hom) :
    K.moduleCatHomologyClass i j k hi hk x = 0 ↔ ∃ y, K.d i j y = x :=
  (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1
    (inferInstance : Mono (ShortComplex.homologyMap (K.isoSc' i j k hi hk).inv)))).trans
      ((K.sc' i j k).moduleCatHomologyClass_eq_zero_iff x)

variable {K} in
/-- The map induced in homology by a morphism of complexes sends the class of a cycle to the
class of its image. -/
lemma homologyMap_moduleCatHomologyClass {L : HomologicalComplex (ModuleCat.{v} R) c}
    (φ : K ⟶ L) (x : LinearMap.ker (K.d j k).hom) (hx : L.d j k (φ.f j x) = 0) :
    homologyMap φ j (K.moduleCatHomologyClass i j k hi hk x) =
      L.moduleCatHomologyClass i j k hi hk ⟨φ.f j x, hx⟩ := by
  have h := ShortComplex.homologyMap_moduleCatHomologyClass
    ((shortComplexFunctor' (ModuleCat.{v} R) c i j k).map φ) x hx
  have e : (K.isoSc' i j k hi hk).inv ≫ (shortComplexFunctor (ModuleCat.{v} R) c j).map φ =
      (shortComplexFunctor' (ModuleCat.{v} R) c i j k).map φ ≫ (L.isoSc' i j k hi hk).inv :=
    ((natIsoSc' (ModuleCat.{v} R) c i j k hi hk).inv.naturality φ).symm
  have nat : ShortComplex.homologyMap (K.isoSc' i j k hi hk).inv ≫ homologyMap φ j =
      ShortComplex.homologyMap ((shortComplexFunctor' (ModuleCat.{v} R) c i j k).map φ) ≫
        ShortComplex.homologyMap (L.isoSc' i j k hi hk).inv := by
    change ShortComplex.homologyMap (K.isoSc' i j k hi hk).inv ≫
      ShortComplex.homologyMap ((shortComplexFunctor (ModuleCat.{v} R) c j).map φ) = _
    rw [← ShortComplex.homologyMap_comp, e, ShortComplex.homologyMap_comp]
  exact (congrArg (fun ψ : (K.sc' i j k).homology ⟶ L.homology j ↦
    ψ ((K.sc' i j k).moduleCatHomologyClass x)) nat).trans
      (congrArg (ShortComplex.homologyMap (L.isoSc' i j k hi hk).inv) h)

/-- The homology class of a cycle `x` is the image of any element of `K.cycles j` over `x`. -/
lemma moduleCatHomologyClass_eq_homologyπ (x : LinearMap.ker (K.d j k).hom) (z : K.cycles j)
    (hz : K.iCycles j z = x) :
    K.moduleCatHomologyClass i j k hi hk x = K.homologyπ j z := by
  have h : ShortComplex.cyclesMap (K.isoSc' i j k hi hk).inv
      ((K.sc' i j k).moduleCatCyclesIso.inv x) = z := by
    apply (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (K.iCycles j))
    refine ((congrArg (fun ψ : (K.sc' i j k).cycles ⟶ K.X j ↦
      ψ ((K.sc' i j k).moduleCatCyclesIso.inv x))
        (ShortComplex.cyclesMap_i (K.isoSc' i j k hi hk).inv)).trans ?_).trans hz.symm
    exact (K.sc' i j k).iCycles_moduleCatCyclesIso_inv x
  exact (congrArg (fun ψ : (K.sc' i j k).cycles ⟶ K.homology j ↦
    ψ ((K.sc' i j k).moduleCatCyclesIso.inv x))
      (ShortComplex.homologyπ_naturality (K.isoSc' i j k hi hk).inv)).trans
        (congrArg (K.homologyπ j) h)

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)} (hS : S.ShortExact)

/-- The connecting homomorphism of a short exact sequence of complexes of modules on classes of
cycles: if `x₂` lifts the cycle `x₃` and `x₁` maps to the differential of `x₂`, then the class
of `x₃` is sent to the class of `x₁`. -/
lemma δ_moduleCatHomologyClass (i j : ι) (hij : c.Rel i j) (i' k : ι) (hi' : c.prev i = i')
    (hk : c.next j = k) (x₃ : LinearMap.ker (S.X₃.d i j).hom) (x₂ : S.X₂.X i)
    (hx₂ : S.g.f i x₂ = x₃) (x₁ : LinearMap.ker (S.X₁.d j k).hom)
    (hx₁ : S.f.f j x₁ = S.X₂.d i j x₂) :
    hS.δ i j hij (S.X₃.moduleCatHomologyClass i' i j hi' (c.next_eq' hij) x₃) =
      S.X₁.moduleCatHomologyClass i j k (c.prev_eq' hij) hk x₁ := by
  rw [S.X₃.moduleCatHomologyClass_eq_homologyπ i' i j hi' (c.next_eq' hij) x₃
      (S.X₃.cyclesMk x₃.1 j (c.next_eq' hij) x₃.2) (S.X₃.i_cyclesMk _ _ _ _),
    S.X₁.moduleCatHomologyClass_eq_homologyπ i j k (c.prev_eq' hij) hk x₁
      (S.X₁.cyclesMk x₁.1 k hk x₁.2) (S.X₁.i_cyclesMk _ _ _ _)]
  exact hS.δ_apply i j hij x₃.1 x₃.2 x₂ hx₂ x₁.1 hx₁ k hk

end CategoryTheory.ShortComplex.ShortExact
