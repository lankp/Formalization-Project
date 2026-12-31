/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/Shrink.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProj
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSmallPresentation
public import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent

/-!
# Relative Proj situations with sections in the universe of the site

The sections of the graded algebra of a relative Proj situation are fewer than the cutoff of the
site.  Hence the algebra is isomorphic to one with sections in the universe of the site.

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjSituation.smallAlgebra`: the graded algebra with sections in
  the universe `u`.
* `AlgebraicGeometry.Space.RelativeProjSituation.smallAlgebraEquiv`: its comparison with the given
  one.
* `AlgebraicGeometry.Space.RelativeProjSituation.shrink`: the situation with this algebra.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 000H](https://stacks.math.columbia.edu/tag/000H)
-/

@[expose] public noncomputable section

universe u m

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space.RelativeProjSituation

variable (s : RelativeProjSituation.{u, m})

/-- The sections of the graded algebra are `u`-small. -/
instance small_sections (n : ℤ) (U : (SmallEtale s.site s.base s.containsBase s.space.1)ᵒᵖ) :
    Small.{u} ((s.algebra.piece n).val.obj U) :=
  (s.sections_hasCardinalLT n U).small

/-- The graded algebra of the situation, with sections in the universe `u`. -/
def smallAlgebra : SheafOfModules.GradedAlgebra.{u, u}
    (structureRingSheaf s.site s.base s.containsBase s.space) :=
  SheafOfModules.GradedAlgebra.smallPresentation.{u, m, u} s.algebra

/-- The comparison of the pieces of `smallAlgebra` with those of the graded algebra. -/
def smallAlgebraEquiv : SheafOfModules.GradedAlgebra.PieceEquiv s.algebra s.smallAlgebra.piece :=
  SheafOfModules.GradedAlgebra.smallPresentationEquiv s.algebra

/-- The comparison `smallAlgebraEquiv` is multiplicative. -/
theorem smallAlgebraEquiv_mul_app (i j : ℤ)
    (U : (SmallEtale s.site s.base s.containsBase s.space.1)ᵒᵖ)
    (x : (s.smallAlgebra.piece i).val.obj U) (y : (s.smallAlgebra.piece j).val.obj U) :
    s.smallAlgebraEquiv.equiv (i + j) U ((s.smallAlgebra.mul i j).app U x y) =
      (s.algebra.mul i j).app U (s.smallAlgebraEquiv.equiv i U x)
        (s.smallAlgebraEquiv.equiv j U y) :=
  SheafOfModules.GradedAlgebra.smallPresentation_equiv_mul_app s.algebra i j U x y

/-- The pieces of `smallAlgebra` are quasi-coherent. -/
theorem isQuasicoherent_smallAlgebra (n : ℤ) : (s.smallAlgebra.piece n).IsQuasicoherentOnSite := by
  have h₁ : (SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u}
      (s.algebra.piece n)).IsQuasicoherentOnSite :=
    SheafOfModules.isQuasicoherentOnSite_uliftForPresentation' (s.isQuasicoherent n)
  have h₂ : (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, m}
      (s.smallAlgebra.piece n)).IsQuasicoherentOnSite :=
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      (SheafOfModules.GradedAlgebra.smallPresentationPieceIso s.algebra n).symm h₁
  exact SheafOfModules.IsQuasicoherentOnSite.of_uliftForPresentation' h₂

/-- The pieces of `smallAlgebra` in negative degrees are zero. -/
theorem isZero_smallAlgebra_piece (n : ℤ) (hn : n < 0) : IsZero (s.smallAlgebra.piece n) := by
  have h₁ : IsZero ((DCAG.SheafOfModules.moduleULift.{u, m} _).obj (s.algebra.piece n)) :=
    Functor.map_isZero _ (s.negative_isZero n hn)
  have h₂ : IsZero ((DCAG.SheafOfModules.moduleULift.{m, u} _).obj (s.smallAlgebra.piece n)) :=
    h₁.of_iso (SheafOfModules.GradedAlgebra.smallPresentationPieceIso s.algebra n)
  rw [IsZero.iff_id_eq_zero] at h₂ ⊢
  apply (DCAG.SheafOfModules.moduleULiftFullyFaithful.{m, u} _).map_injective
  simpa using h₂

/-- The situation with the graded algebra `smallAlgebra`.  It is an abbreviation, so that its site,
base and space are those of `s` by reduction. -/
abbrev shrink : RelativeProjSituation.{u, u} where
  site := s.site
  base := s.base
  containsBase := s.containsBase
  space := s.space
  algebra := s.smallAlgebra
  mul_comm i j U _ _ :=
    (SheafOfModules.GradedAlgebra.smallPresentationEquiv s.algebra).heq_symm U (add_comm i j)
      (s.mul_comm i j U _ _)
  negative_isZero := s.isZero_smallAlgebra_piece
  isQuasicoherent := s.isQuasicoherent_smallAlgebra
  sections_hasCardinalLT n U :=
    (hasCardinalLT_iff_of_equiv
      (SheafOfModules.GradedAlgebra.smallPieceEquiv s.algebra n U).toEquiv _).2
      (s.sections_hasCardinalLT n U)

/-- The site of `s.shrink` is that of `s`. -/
@[simp] theorem shrink_site : s.shrink.site = s.site := rfl
/-- The base of `s.shrink` is that of `s`. -/
@[simp] theorem shrink_base : s.shrink.base = s.base := rfl
/-- The space of `s.shrink` is that of `s`. -/
@[simp] theorem shrink_space : s.shrink.space = s.space := rfl

end AlgebraicGeometry.Space.RelativeProjSituation
