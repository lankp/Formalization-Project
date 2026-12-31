/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/PointPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AcyclicCoveringComputesDerivedSections
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.FlasqueComplexDerivedSections
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# Cohomology of the direct image from a point

For a field `K`, a morphism `x : Spec K ⟶ X` and a module `N` on `Spec K`, the module `x_* N` is
flasque, and `Hⁱ(X, x_* N) = 0` for `i > 0`.

## Main results

* `isFlasque_pushforward_of_spec_field`: the direct image is flasque.
* `isZero_H_pushforward_of_spec_field`: its higher cohomology is zero.
* `isZero_H_pushforward_pushforward_of_comp_eq`: the case of a morphism that factors through `x`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09SY
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.KunnethLowDegree

variable {K : Type u} [Field K] {X : Scheme.{u}} (x : Spec (.of K) ⟶ X)

/-- An open of the spectrum of a field is empty or the whole space. -/
theorem opens_spec_field_eq_bot_or_eq_top (V : (Spec (.of K)).Opens) : V = ⊥ ∨ V = ⊤ := by
  by_cases h : (V : Set (Spec (.of K))).Nonempty
  · right
    obtain ⟨y, hy⟩ := h
    ext z
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    rwa [Subsingleton.elim z y]
  · left
    ext z
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hz ↦ h ⟨z, hz⟩

/-- The direct image of a module along a morphism from the spectrum of a field is flasque. -/
theorem isFlasque_pushforward_of_spec_field (N : (Spec (.of K)).Modules) :
    TopCat.Sheaf.IsFlasque
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj ((Scheme.Modules.pushforward x).obj N)) where
  epi {U V} i := by
    let F := (SheafOfModules.toSheaf (Spec (.of K)).ringCatSheaf).obj N
    change Epi (F.obj.map ((Opens.map x.base).map i.unop).op)
    rcases opens_spec_field_eq_bot_or_eq_top ((Opens.map x.base).obj V.unop) with h | h
    · have hz : IsTerminal (F.obj.obj (op ((Opens.map x.base).obj V.unop))) := by
        rw [h]
        exact TopCat.Sheaf.isTerminalOfEmpty F
      exact hz.isZero.epi _
    · have hU : (Opens.map x.base).obj U.unop = ⊤ :=
        top_unique (h ▸ (Opens.map x.base).map i.unop |>.le)
      have hUV : (Opens.map x.base).obj U.unop = (Opens.map x.base).obj V.unop := hU.trans h.symm
      have : IsIso ((Opens.map x.base).map i.unop).op := by
        have : (Opens.map x.base).map i.unop = eqToHom hUV.symm := Subsingleton.elim _ _
        rw [this]
        infer_instance
      infer_instance

/-- The higher cohomology of the direct image of a module on the spectrum of a field is zero. -/
theorem isZero_H_pushforward_of_spec_field (N : (Spec (.of K)).Modules) (i : ℕ) (hi : 0 < i) :
    IsZero (((moduleGlobalSections X).rightDerived i).obj ((Scheme.Modules.pushforward x).obj N)) :=
  DCAG.Cech.Flasque.isZero_rightDerived_evaluation_of_isFlasque X.toTopCat X.ringCatSheaf ⊤ _
    (isFlasque_pushforward_of_spec_field x N) i hi

/-- Let `i ≫ π = g ≫ x` for a morphism `x` from the spectrum of a field.  Then
`Hⁿ(X, π_* i_* N) = 0` for `n > 0`. -/
theorem isZero_H_pushforward_pushforward_of_comp_eq {Z T : Scheme.{u}} (i : Z ⟶ T) (π : T ⟶ X)
    (g : Z ⟶ Spec (.of K)) (h : i ≫ π = g ≫ x) (N : Z.Modules) (n : ℕ) (hn : 0 < n) :
    IsZero (((moduleGlobalSections X).rightDerived n).obj
      ((Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward i).obj N))) :=
  (isZero_H_pushforward_of_spec_field x ((Scheme.Modules.pushforward g).obj N) n hn).of_iso
    (((moduleGlobalSections X).rightDerived n).mapIso
      ((Scheme.Modules.pushforwardComp i π).app N ≪≫
        (Scheme.Modules.pushforwardCongr h).app N ≪≫
        ((Scheme.Modules.pushforwardComp g x).app N).symm))

end DCAG.KunnethLowDegree
