/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/ShrinkComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Algebra
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Shrink
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraHomUnital
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union

/-!
# The comparison with the small graded algebra at scheme points

Let the sections of the graded algebra `𝒜` lie in the universe of the site.  Then `smallAlgebra` is
isomorphic to `𝒜`, and so are their restrictions to the scheme points.

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjSituation.smallAlgebraIso`: the isomorphism
  `smallAlgebra ≅ 𝒜`.
* `AlgebraicGeometry.Space.RelativeProjSituation.shrinkPointAlgebraIso`: the isomorphism of the
  restrictions to a scheme point.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite
open DCAG.Sheaves.GradedAlgebraEssentiallySmall (gradedPull)
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace AlgebraicGeometry.Space.RelativeProjSituation

variable (s : RelativeProjSituation.{u, u})

/-- The pieces of `smallAlgebra` are isomorphic to those of the graded algebra. -/
def smallAlgebraPieceIso (n : ℤ) : s.smallAlgebra.piece n ≅ s.algebra.piece n :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (s.smallAlgebraEquiv.equiv n U).toModuleIso)
      (fun _ _ f ↦ by ext x; exact s.smallAlgebraEquiv.naturality n f x))

/-- The graded algebra `smallAlgebra` is isomorphic to that of the situation. -/
def smallAlgebraIso : s.smallAlgebra ≅ s.algebra :=
  SheafOfModules.GradedAlgebra.isoOfPieceIso s.smallAlgebraPieceIso
    (fun i j U x y ↦ s.smallAlgebraEquiv_mul_app i j U x y)

/-- The restrictions of `smallAlgebra` and of the graded algebra to a scheme point are isomorphic.
-/
def zariskiReadingSmallAlgebraIso (T : BigFppfOver s.site s.base s.containsBase)
    (f : yoneda.obj T ⟶ s.space.1) :
    zariskiReading T (etalePointAlgebra s.smallAlgebra T f) ≅
      zariskiReading T (etalePointAlgebra s.algebra T f) :=
  haveI := isContinuous_selfOpensFunctor s.site s.base s.containsBase T
  SheafOfModules.GradedAlgebra.Iso.pushforward
    (selfOpensStructureMap s.site s.base s.containsBase T)
    ((gradedPull (X := smallEtaleRingedTopos s.site s.base s.containsBase
      (yonedaSpace s.site s.base s.containsBase T))
    (Y := smallEtaleRingedTopos s.site s.base s.containsBase s.space)
    (smallEtaleRingedToposHom s.site s.base s.containsBase (pointHom f))).mapIso s.smallAlgebraIso)

/-- The graded algebra that underlies `f^*𝒜`. -/
theorem situationAlgebra_pointAlgebra {t : RelativeProjSituation.{u, u}}
    (T : BigFppfOver t.site t.base t.containsBase) (f : yoneda.obj T ⟶ t.space.1) :
    situationAlgebra (t.pointAlgebra T f) = zariskiReading T (etalePointAlgebra t.algebra T f) :=
  congrArg situationAlgebra (pointAlgebra_def t T f)

/-- The graded algebras at a scheme point of `s.shrink` and of `s` are isomorphic. -/
def shrinkPointAlgebraIso (T : BigFppfOver s.site s.base s.containsBase)
    (f : yoneda.obj T ⟶ s.space.1) :
    situationAlgebra (s.shrink.pointAlgebra T f) ≅ situationAlgebra (s.pointAlgebra T f) :=
  eqToIso (situationAlgebra_pointAlgebra (t := s.shrink) T f) ≪≫
    s.zariskiReadingSmallAlgebraIso T f ≪≫
      eqToIso (situationAlgebra_pointAlgebra (t := s) T f).symm

end AlgebraicGeometry.Space.RelativeProjSituation
