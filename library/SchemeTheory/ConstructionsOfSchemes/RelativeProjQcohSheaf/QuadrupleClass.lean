/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ZariskiAmalgamation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.OpensCoverHom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleWitnessOverBase
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ZariskiSeparated

/-!
# Equality of classes of quadruples over equal morphisms

Let `𝒜` be a graded algebra on a scheme `S` and `d` an integer. Two quadruples over morphisms
`f, f' : T ⟶ S` have the same class in `F_d(T)` if and only if `f = f'` and the quadruples are
strictly equivalent over this equality.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.mk_eq_mk_iff_over`: this criterion.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pullback_mk_eq_pullback_mk_iff_over`: the criterion
  for inverse images of quadruples.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- An element of `F_d(T)` over a morphism `k` is the class of a quadruple over `k`. -/
theorem Fd.exists_rep_of_fst {T : Scheme.{u}} (ζ : Fd A d T) {k : T ⟶ S} (hk : ζ.1 = k) :
    ∃ P : Quadruple k A d, Fd.mk k P = ζ := by
  obtain ⟨k', q⟩ := ζ
  subst hk
  obtain ⟨P, hP⟩ := Quotient.exists_rep q
  exact ⟨P, congrArg (fun r ↦ (⟨k', r⟩ : Fd A d T)) hP⟩

/-- Two quadruples have the same class in `F_d(T)` if and only if their morphisms to `S` are equal
and they are strictly equivalent over this equality. -/
theorem Fd.mk_eq_mk_iff_over {T : Scheme.{u}} {f f' : T ⟶ S}
    (P : Quadruple f A d) (Q : Quadruple f' A d) :
    Fd.mk f P = Fd.mk f' Q ↔ ∃ h : f = f', Quadruple.StrictlyEquivalentOver h P Q := by
  refine ⟨fun hEq ↦ ?_, fun ⟨h, he⟩ ↦ ?_⟩
  · have hb : f = f' := congrArg (fun ζ : Fd A d T ↦ ζ.1) hEq
    subst hb
    exact ⟨rfl, (Quadruple.strictlyEquivalentOver_rfl_iff P Q).mpr ((Fd.mk_eq_mk_iff P Q).mp hEq)⟩
  · subst h
    exact (Fd.mk_eq_mk_iff P Q).mpr ((Quadruple.strictlyEquivalentOver_rfl_iff P Q).mp he)

/-- The two inclusions of the intersection of two opens of `T` have the same composite with a
morphism `T ⟶ S`. -/
theorem overlapBase_eq {T : Scheme.{u}} (f : T ⟶ S) {ι : Type*} (W : ι → T.Opens) (a b : ι) :
    T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a) ≫ ((W a).ι ≫ f) =
      T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b) ≫ ((W b).ι ≫ f) := by
  rw [← Category.assoc, Scheme.homOfLE_ι, ← Category.assoc, Scheme.homOfLE_ι]

/-- The inverse images of the classes of two quadruples on `T'` are equal if and only if the
morphisms from `T'` to `S` are equal and the inverse images of the quadruples are strictly
equivalent over this equality. -/
theorem pullback_mk_eq_pullback_mk_iff_over {T₁ T₂ T' : Scheme.{u}} {f₁ : T₁ ⟶ S}
    {f₂ : T₂ ⟶ S} (g₁ : T' ⟶ T₁) (g₂ : T' ⟶ T₂) (P₁ : Quadruple f₁ A d) (P₂ : Quadruple f₂ A d) :
    Fd.pullback g₁ (Fd.mk f₁ P₁) = Fd.pullback g₂ (Fd.mk f₂ P₂) ↔
      ∃ h : g₁ ≫ f₁ = g₂ ≫ f₂,
        Quadruple.StrictlyEquivalentOver h (P₁.pullback g₁) (P₂.pullback g₂) := by
  rw [Fd.pullback_mk, Fd.pullback_mk]
  exact Fd.mk_eq_mk_iff_over _ _

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
