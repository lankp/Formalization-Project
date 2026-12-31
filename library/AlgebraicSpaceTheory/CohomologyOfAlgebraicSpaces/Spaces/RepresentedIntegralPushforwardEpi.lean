/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedIntegralPushforwardEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseAssembly
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseDecomposition
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseIdempotents
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrim
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrivialize
public import SchemeTheory.EtaleCohomology.Descent.LimitPresentation
public import SchemeTheory.EtaleCohomology.Descent.PropertyB
public import SchemeTheory.EtaleCohomology.Descent.ShrunkStagePrime
public import SchemeTheory.EtaleCohomology.IntegralPushforwardBoundedSite
public import SchemeTheory.EtaleCohomology.IntegralPushforwardExact
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleDenseSubsite
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# The direct image along an integral morphism of schemes preserves surjections

## References

* [Stacks Project, Tag 04C2](https://stacks.math.columbia.edu/tag/04C2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- The inverse of an equivalence is a dense subsite for the induced topology. -/
private theorem isDenseSubsite_inverse_of_inducedTopology_eq {C D : Type*} [Category C]
    [Category D] (e : C ≌ D) (K : GrothendieckTopology D) (J : GrothendieckTopology C)
    (h : e.functor.inducedTopology K = J) : e.inverse.IsDenseSubsite K J := by
  rw [← h]
  exact inferInstanceAs (e.symm.functor.IsDenseSubsite K (e.symm.inverse.inducedTopology K))

/-- Let `L` and `R` be continuous functors that agree up to equivalences of the sites. If the direct
image along `R` preserves epimorphisms, so does that along `L`. -/
private theorem preservesEpimorphisms_sheafPushforwardContinuous_of_iso {C C' D D' : Type*}
    [Category C] [Category C'] [Category D] [Category D'] (A : Type*) [Category A]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'} {K : GrothendieckTopology D}
    {K' : GrothendieckTopology D'} (e : C ≌ D) (e' : C' ≌ D') (L : C ⥤ C') (R : D ⥤ D')
    (i : L ⋙ e'.functor ≅ e.functor ⋙ R) [L.IsContinuous J J'] [R.IsContinuous K K']
    [e.inverse.IsDenseSubsite K J] [e'.inverse.IsDenseSubsite K' J']
    (h : (R.sheafPushforwardContinuous A K K').PreservesEpimorphisms) :
    (L.sheafPushforwardContinuous A J J').PreservesEpimorphisms := by
  have : (L ⋙ e'.functor).IsContinuous J K' := Functor.isContinuous_comp _ _ J J' K'
  have : (e.functor ⋙ R).IsContinuous J K' := Functor.isContinuous_comp _ _ J K K'
  have hiso : e'.functor.sheafPushforwardContinuous A J' K' ⋙
        L.sheafPushforwardContinuous A J J' ≅
      R.sheafPushforwardContinuous A K K' ⋙ e.functor.sheafPushforwardContinuous A J K :=
    Functor.sheafPushforwardContinuousComp' (F := L) (G := e'.functor) (Iso.refl _) A J J' K' ≪≫
      Functor.sheafPushforwardContinuousIso i A J K' ≪≫
      (Functor.sheafPushforwardContinuousComp' (F := e.functor) (G := R) (Iso.refl _) A J K K').symm
  have : (e.functor.sheafPushforwardContinuous A J K).IsEquivalence :=
    inferInstanceAs (Equivalence.sheafCongr J K e A).inverse.IsEquivalence
  have := CategoryTheory.Functor.preservesEpimorphisms_comp
    (R.sheafPushforwardContinuous A K K') (e.functor.sheafPushforwardContinuous A J K)
  have hequiv : (e'.functor.sheafPushforwardContinuous A J' K').IsEquivalence :=
    inferInstanceAs (Equivalence.sheafCongr J' K' e' A).inverse.IsEquivalence
  let eq' := (e'.functor.sheafPushforwardContinuous A J' K').asEquivalence
  have : (eq'.functor ⋙ L.sheafPushforwardContinuous A J J').PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso hiso.symm
  have := CategoryTheory.Functor.preservesEpimorphisms_comp eq'.inverse
    (eq'.functor ⋙ L.sheafPushforwardContinuous A J J')
  exact Functor.PreservesEpimorphisms.of_iso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eq'.counitIso _ ≪≫ Functor.leftUnitor _)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

include hg

/-- For an integral morphism `g : T' ⟶ T` of schemes, the restriction of sheaves of sets along the
base change of charts preserves epimorphisms. -/
theorem representedSmallBaseChange_pushforward_preservesEpimorphisms
    (hint : _root_.AlgebraicGeometry.IsIntegralHom ((BigFppfOver.toScheme B S hS).map g)) :
    letI := isContinuous_smallBaseChange B S hS (representedSpaceMap B S hS g) hg
    ((smallBaseChange B S hS (representedSpaceMap B S hS g) hg).sheafPushforwardContinuous
      (Type (u + 1)) (SmallEtale.topology B S hS (yoneda.obj T))
      (SmallEtale.topology B S hS (yoneda.obj T'))).PreservesEpimorphisms := by
  have := isContinuous_smallBaseChange B S hS (representedSpaceMap B S hS g) hg
  have := isDenseSubsite_inverse_of_inducedTopology_eq (representedSmallEtaleEquivalence B S hS T)
    _ _ (representedSmallEtaleEquivalence_topology B S hS T)
  have := isDenseSubsite_inverse_of_inducedTopology_eq (representedSmallEtaleEquivalence B S hS T')
    _ _ (representedSmallEtaleEquivalence_topology B S hS T')
  let K := _root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj T) T.left.property
  let K' := _root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj T') T'.left.property
  have : (_root_.AlgebraicGeometry.smallEtaleBaseChange (associatedBigEtaleSite B)
      g.left).IsContinuous K K' :=
    _root_.AlgebraicGeometry.smallEtaleBaseChange_isContinuous (associatedBigEtaleSite B) g.left
  have : _root_.AlgebraicGeometry.IsIntegralHom
    ((associatedBigEtaleSite B).inclusion.map g.left) := hint
  exact preservesEpimorphisms_sheafPushforwardContinuous_of_iso _ (K := K) (K' := K')
    (representedSmallEtaleEquivalence B S hS T) (representedSmallEtaleEquivalence B S hS T') _ _
    (representedSmallEtaleBaseChangeIso B S hS g hg)
    (_root_.AlgebraicGeometry.SmallEtale.smallEtaleBaseChange_pushforward_preservesEpimorphisms
      (associatedBigEtaleSite B) g.left)

/-- For an integral morphism `g : T' ⟶ T` of schemes, the direct image of sheaves of sets on the
small étale sites of the algebraic spaces preserves epimorphisms. -/
theorem representedSmallEtalePushforward_preservesEpimorphisms
    (hint : _root_.AlgebraicGeometry.IsIntegralHom ((BigFppfOver.toScheme B S hS).map g)) :
    Functor.PreservesEpimorphisms
      (smallToposMorphism B S hS (representedSpaceMap B S hS g)).pushforward := by
  have := (smallBaseChange_isMorphismOfSites B S hS
    (representedSpaceMap B S hS g) hg).toIsContinuous
  have hL : Functor.PreservesEpimorphisms
      ((smallBaseChange B S hS (representedSpaceMap B S hS g) hg).sheafPushforwardContinuous
        (Type (u + 1)) (SmallEtale.topology B S hS (yoneda.obj T))
        (SmallEtale.topology B S hS (yoneda.obj T'))) :=
    representedSmallBaseChange_pushforward_preservesEpimorphisms B S hS g hg hint
  exact Functor.PreservesEpimorphisms.of_iso
    (smallBaseChangeTopos B S hS (representedSpaceMap B S hS g) hg).symm

end AlgebraicGeometry.Space
