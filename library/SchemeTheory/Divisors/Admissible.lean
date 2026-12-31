/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Admissible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Proper
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Admissible blowups

Let `U` be an open of a scheme `X`. A `U`-admissible blowup is the blowup of `X` in a closed
subscheme of finite presentation that does not meet `U`. It is separated, and proper.

## Main definitions

* `DCAG.Blowup.IsAdmissibleBlowup`

## Main results

* `DCAG.Blowup.isAdmissibleBlowup_blowUpToBase`
* `DCAG.Blowup.IsAdmissibleBlowup.isSeparated`
* `DCAG.Blowup.IsAdmissibleBlowup.isProper_of_fg`

## References

* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 01TP](https://stacks.math.columbia.edu/tag/01TP)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Blowup

variable {X X' : Scheme.{u}}

/-- A morphism `f : X' ⟶ X` is a `U`-admissible blowup if it is isomorphic to the blowup of `X` in
an ideal sheaf whose closed subscheme is of finite presentation and does not meet `U`. -/
@[stacks 080K]
abbrev IsAdmissibleBlowup (U : X.Opens) (f : X' ⟶ X) : Prop :=
  ∃ I : X.IdealSheafData,
    FinitePresentation I.subschemeι ∧
      Disjoint (U : Set X) (I.support : Set X) ∧
        ∃ e : X' ≅ blowUp I, e.hom ≫ blowUpToBase I = f

variable {U : X.Opens} {f : X' ⟶ X}

/-- The blowup in a closed subscheme of finite presentation that does not meet `U` is
`U`-admissible. -/
theorem isAdmissibleBlowup_blowUpToBase {I : X.IdealSheafData}
    (hfp : FinitePresentation I.subschemeι)
    (hdisj : Disjoint (U : Set X) (I.support : Set X)) :
    IsAdmissibleBlowup U (blowUpToBase I) :=
  ⟨I, hfp, hdisj, Iso.refl _, Category.id_comp _⟩

namespace IsAdmissibleBlowup

/-- A `U`-admissible blowup is separated. -/
theorem isSeparated (h : IsAdmissibleBlowup U f) : IsSeparated f := by
  obtain ⟨I, -, -, e, he⟩ := h
  rw [← he]
  infer_instance

/-- The blowup in an ideal sheaf of finite type is proper. -/
theorem isProper_of_fg {I : X.IdealSheafData} (e : X' ≅ blowUp I)
    (he : e.hom ≫ blowUpToBase I = f) (hfg : ∀ V : X.affineOpens, (I.ideal V).FG) :
    IsProper f := by
  have : IsProper (blowUpToBase I) := isProper_blowUpToBase I hfg
  rw [← he]
  infer_instance

/-- The composite of an isomorphism and a `U`-admissible blowup is a `U`-admissible blowup. -/
theorem comp_iso {X X' X'' : AlgebraicGeometry.Scheme.{u}} {U : X.Opens}
    {f : X' ⟶ X} (h : IsAdmissibleBlowup U f) (e : X'' ≅ X') :
    IsAdmissibleBlowup U (e.hom ≫ f) := by
  obtain ⟨I, hfp, hdisj, e', he⟩ := h
  exact ⟨I, hfp, hdisj, e ≪≫ e', by rw [Iso.trans_hom, Category.assoc, he]⟩

end IsAdmissibleBlowup

end DCAG.Blowup

end
