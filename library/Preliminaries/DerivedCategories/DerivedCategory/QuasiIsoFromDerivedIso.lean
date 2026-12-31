/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/QuasiIsoFromDerivedIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Isomorphisms of the derived category from a bounded above complex of projectives

## Main results

* `CochainComplex.exists_quasiIso_of_derived_iso`: if a bounded above complex of projectives `P` is
  isomorphic to a complex `L` in the derived category, then there is a quasi-isomorphism `P ⟶ L`.
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex

/-- If a bounded above complex of projectives `P` is isomorphic to a complex `L` in the derived
category, then there is a quasi-isomorphism `P ⟶ L`. -/
lemma exists_quasiIso_of_derived_iso
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (P L : CochainComplex C ℤ) (d : ℤ) [P.IsStrictlyLE d] [∀ i, Projective (P.X i)]
    (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj L) :
    ∃ π : P ⟶ L, QuasiIso π := by
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P d
  let ι := DerivedCategory.quotientCompQhIso C
  let e' : (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj P ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj L :=
    ι.app P ≪≫ e ≪≫ (ι.app L).symm
  obtain ⟨f, hf⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L)).surjective e'.hom
  obtain ⟨π, hπ⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective f
  refine ⟨π, ?_⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine (NatIso.isIso_map_iff ι π).1 ?_
  rw [show (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map π =
    DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map π) from rfl,
    hπ, hf]
  infer_instance

end CochainComplex

end
