/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FlatFiniteTypeNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeModules
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.StalkFinitePresentation

/-!
# Base change of the direct image along an affine morphism

## Main definitions

* `AlgebraicGeometry.affinePushforwardBaseChangeIso`: the isomorphism $g^* f_* F ≅ f'_* g'^* F$ for
  a cartesian square with $f$ affine and a quasi-coherent module $F$

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- For a cartesian square with `f` affine and a quasi-coherent module `F`, the base change map
`g^* f_* F ⟶ f'_* g'^* F` as an isomorphism. -/
def affinePushforwardBaseChangeIso {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (hw : IsPullback g' f' f g) [IsAffineHom f] (F : X.Modules)
    [F.IsQuasicoherent] :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj F) ≅
      (Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F) :=
  haveI := DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    hw F
  asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hw.w).app F)

end AlgebraicGeometry

end
