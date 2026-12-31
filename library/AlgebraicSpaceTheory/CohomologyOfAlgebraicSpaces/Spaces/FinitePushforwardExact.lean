/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedIntegralPushforwardEpi
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteriaRepresentable03ZQ
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPreservesEpi
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact

/-!
# The direct image along a finite morphism preserves surjections

## References

* [Stacks Project, Tag 04C2](https://stacks.math.columbia.edu/tag/04C2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of sheaves of sets on small étale sites along a finite morphism preserves
epimorphisms. -/
theorem smallEtalePushforward_preservesEpimorphisms_of_isFinite
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsFinite B S hS f.hom) :
    Functor.PreservesEpimorphisms (smallToposMorphism B S hS f).pushforward := by
  obtain ⟨T, a, hasurj, haetale⟩ := Y.property.exists_atlas
  have hrep : yoneda.relativelyRepresentable f.hom :=
    relativelyRepresentable_of_isFinite B S hS X.property.isSheaf Y.property.isSheaf hf
  let s : hrep.pullback a ⟶ T := hrep.snd a
  let Y' : AlgebraicSpaces B S hS := ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩
  let X' : AlgebraicSpaces B S hS :=
    ⟨yoneda.obj (hrep.pullback a), isAlgebraicSpace_yoneda B S hS (hrep.pullback a)⟩
  let g : Y' ⟶ Y := ObjectProperty.homMk a
  let i : X' ⟶ X := ObjectProperty.homMk (hrep.fst a)
  let f' : X' ⟶ Y' := representedSpaceMap B S hS s
  have sq : IsPullback i f' f g :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι _) (hrep.isPullback a)
  have hg : IsEtale B S hS g.hom := isEtale_of_presheaf_etale B S hS haetale
  have hgs : IsSurjective B S hS g.hom :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS Y.1 Y.property T a).mp hasurj
  -- the base change is finite, so its morphism of schemes is finite, hence integral
  have hfin' : IsFinite B S hS f'.hom :=
    (isFinite_iff_holdsOnAffineBaseChange f'.hom).mpr
      (HoldsOnAffineBaseChange.of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq)
        ((isFinite_iff_holdsOnAffineBaseChange f.hom).mp hf))
  have hsrep : yoneda.relativelyRepresentable (yoneda.map s) :=
    relativelyRepresentable_yoneda_map B S hS s
  have hfinS : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map s) :=
    (presheaf_isFinite_of_isFinite (yoneda.map s) hsrep hfin').2 (𝟙 _) (𝟙 _) s
      (IsPullback.id_horiz _)
  have hintS : _root_.AlgebraicGeometry.IsIntegralHom ((BigFppfOver.toScheme B S hS).map s) :=
    ((_root_.AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp hfinS).1
  exact smallEtalePushforward_preservesEpimorphisms_of_etaleCover B S hS i f' f g sq hg hgs
    (representedSmallEtalePushforward_preservesEpimorphisms B S hS s hsrep hintS)

end AlgebraicGeometry.Space
