/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.HomologicalAlgebra.Endomorphism
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Skyscraper

/-!
# Endomorphisms of the structure sheaf of a closed point

Let $x$ be a closed point of a scheme $X$ with inclusion
$\iota_x \colon \operatorname{Spec}(\kappa(x)) \to X$, and
$S = \mathbf{R}(\iota_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.

## Main results

* `DCAG.CompleteIntersection.isField_end_skyscraperObj`: the ring
  $\operatorname{End}(S) \cong \kappa(x)$ is a field.
* `DCAG.CompleteIntersection.eq_zero_of_hom_skyscraperObj_shift`:
  $\operatorname{Hom}(S, S[i]) = 0$ for $i < 0$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- The endomorphism ring of the structure sheaf of the spectrum of a field is a field. -/
theorem isField_end_unit_Spec (K : CommRingCat.{u}) (hK : IsField K) :
    IsField (End (SheafOfModules.unit (Spec K).ringCatSheaf : (Spec K).Modules)) := by
  let e : End (SheafOfModules.unit (Spec K).ringCatSheaf : (Spec K).Modules) ≃+* Kᵐᵒᵖ :=
    ((tilde.fullyFaithfulFunctor (R := K)).ringEquivEnd (ModuleCat.of K K)).symm.trans
      ((ModuleCat.endRingEquiv (ModuleCat.of K K)).trans (RingEquiv.moduleEndSelf K).symm)
  exact e.toMulEquiv.isField ((RingEquiv.toOpposite K).symm.toMulEquiv.isField hK)

end AlgebraicGeometry

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}} {x : X} (hx : IsClosed ({x} : Set X))

include hx

/-- The endomorphism ring of the structure sheaf of a closed point is a field. -/
theorem isField_end_skyscraperObj : IsField (End (skyscraperObj X x)) := by
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  let F := Scheme.Modules.pushforward (X.fromSpecResidueField x) ⋙
    DerivedCategory.singleFunctor X.Modules 0
  let O : (Spec (X.residueField x)).Modules := SheafOfModules.unit _
  exact ((skyscraperObjIsoSingle x hx).conj.trans
    ((Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd O).symm).isField
      (isField_end_unit_Spec _ (Field.toIsField (X.residueField x)))

/-- There are no nonzero morphisms from the structure sheaf of a closed point to its shifts by
negative integers. -/
theorem eq_zero_of_hom_skyscraperObj_shift {i : ℤ} (hi : i < 0)
    (g : skyscraperObj X x ⟶ (skyscraperObj X x)⟦i⟧) : g = 0 := by
  have h (n : ℤ) (hn : n ≠ 0) := isZero_homology_skyscraperObj x hx n hn
  have : (skyscraperObj X x).IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun n hn ↦ h n hn.ne'
  have : (skyscraperObj X x).IsGE 0 := (DerivedCategory.isGE_iff _ _).2 fun n hn ↦ h n hn.ne
  have := DerivedCategory.TStructure.t.isGE_shift (skyscraperObj X x) 0 i (-i) (by lia)
  exact DerivedCategory.TStructure.t.zero g 0 (-i) (by lia)

/-- The structure sheaf of a closed point is nonzero. -/
theorem not_isZero_skyscraperObj : ¬ IsZero (skyscraperObj X x) := fun h ↦
  (isField_end_skyscraperObj hx).exists_pair_ne.elim fun _ ⟨_, hab⟩ ↦
    hab (End.ext (h.eq_of_src _ _))

end DCAG.CompleteIntersection
