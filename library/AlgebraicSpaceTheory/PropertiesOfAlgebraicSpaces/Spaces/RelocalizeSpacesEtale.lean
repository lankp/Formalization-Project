/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeSpacesEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekOverMap
public import Preliminaries.SitesAndSheaves.RelocalizationMorphism

/-!
# The spaces-étale site and change of the base scheme

Let $T \to S$ be a morphism of schemes. The functor $\Lambda$ from the algebraic spaces over $T$ to
those over $S$ preserves étale morphisms and fibre products. For an algebraic space $X$ over $T$ it
gives a fully faithful functor from the spaces-étale site of $X$ to that of $\Lambda X$.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeSpacesFunctor`: the functor $\Lambda$.
* `AlgebraicGeometry.Space.relocalizeSpacesEtale`: the functor of the spaces-étale sites.
* `AlgebraicGeometry.Space.relocalizeSpacesEtaleFullyFaithful`: it is fully faithful.
* `AlgebraicGeometry.Space.relocalizeSpacesEtaleBaseChangeIso`: its compatibility with base change.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS)

/-- The functor $\Lambda$ from the algebraic spaces over $T$ to the algebraic spaces over $S$. -/
abbrev relocalizeSpacesFunctor : AlgebraicSpaces B T hT ⥤ AlgebraicSpaces B S hS :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ OverShriek.relocalizePresheafFunctor g)
    (fun Y ↦ isAlgebraicSpace_relocalize' B hT hS g Y.1 Y.2)

/-- The functor $\Lambda$ preserves fibre products. -/
instance relocalizeSpacesFunctor_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (relocalizeSpacesFunctor B hT hS g) := by
  have : PreservesLimitsOfShape WalkingCospan
      (relocalizeSpacesFunctor B hT hS g ⋙ ObjectProperty.ι _) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (ObjectProperty.ι _ ⋙ OverShriek.relocalizePresheafFunctor g))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (ObjectProperty.ι _)

/-- A morphism $\varphi$ of algebraic spaces over $T$ is étale if and only if $\Lambda\varphi$ is.
-/
theorem isEtale_relocalizeHom_iff {Y Z : AlgebraicSpaces B T hT} (φ : Y ⟶ Z) :
    IsEtale B S hS (relocalizeHom B hT hS g φ).hom ↔ IsEtale B T hT φ.hom :=
  (isEtale_iff_holdsOnEveryEtaleChart B S hS (relocalizeSpace B hT hS g Y).2
      (relocalizeSpace B hT hS g Z).2 _).trans
    ((Space.holdsOnEveryEtaleChart_relocalizeMap_iff B T S hT hS g _ φ.hom).trans
      (isEtale_iff_holdsOnEveryEtaleChart B T hT Y.2 Z.2 φ.hom).symm)

variable (X : AlgebraicSpaces B T hT)

/-- The functor from the spaces-étale site of $X$ to that of $\Lambda X$. -/
def relocalizeSpacesEtale :
    SpacesEtale B T hT X ⥤ SpacesEtale B S hS (relocalizeSpace B hT hS g X) :=
  ObjectProperty.lift _
    (SpacesEtale.inclusion B T hT X ⋙ Over.post (relocalizeSpacesFunctor B hT hS g))
    (fun W ↦ (isEtale_relocalizeHom_iff B hT hS g W.1.hom).2 W.2)

/-- An étale chart of $X$, as an algebraic space over $S$, is the corresponding étale chart of
$\Lambda X$. -/
def relocalizeChartFunctorIso :
    OverShriek.relocalizeChart g X.1 ⋙ chartFunctor B S hS (relocalizeSpace B hT hS g X) ≅
      chartFunctor B T hT X ⋙ Over.post (relocalizeSpacesFunctor B hT hS g) :=
  NatIso.ofComponents
    (fun A ↦ Over.isoMk
      ((ObjectProperty.fullyFaithfulι _).preimageIso
        ((OverShriek.relocalizeYonedaIso g).app A.left).symm)
      (ObjectProperty.hom_ext _ (relocalizeChart_hom_eq B hT hS g X.1 A).symm))
    (fun {_ _} k ↦ Over.OverMorphism.ext (ObjectProperty.hom_ext _
      ((OverShriek.relocalizeYonedaIso g).inv.naturality k.left)))

/-- The functors from the small étale site to the spaces-étale site of $X$ and of $\Lambda X$
commute with $\Lambda$. -/
def relocalizeComparisonIso :
    (SmallEtale.relocalize B hT hS g X.1 X.2).functor ⋙
        comparisonFunctor B S hS (relocalizeSpace B hT hS g X) ≅
      comparisonFunctor B T hT X ⋙ relocalizeSpacesEtale B hT hS g X :=
  ((ObjectProperty.fullyFaithfulι
      (IsEtaleOver B S hS (relocalizeSpace B hT hS g X))).whiskeringRight
    (SmallEtale B T hT X.1)).preimageIso
    (Functor.isoWhiskerLeft (SmallEtale.inclusion B T hT X.1)
      (relocalizeChartFunctorIso B hT hS g X))

variable {X} in
/-- For a morphism $f \colon X \to Y$ and $W$ étale over $Y$, $\Lambda(X \times_Y W) \cong \Lambda X
\times_{\Lambda Y} \Lambda W$. -/
def relocalizeSpacesEtaleBaseChangeIso {Y : AlgebraicSpaces B T hT} (f : X ⟶ Y) :
    (spacesBaseChange B T hT f).functor ⋙ relocalizeSpacesEtale B hT hS g X ≅
      relocalizeSpacesEtale B hT hS g Y ⋙
        (spacesBaseChange B S hS (relocalizeHom B hT hS g f)).functor :=
  ((ObjectProperty.fullyFaithfulι
      (IsEtaleOver B S hS (relocalizeSpace B hT hS g X))).whiskeringRight
    (SpacesEtale B T hT Y)).preimageIso
    (Functor.isoWhiskerLeft (SpacesEtale.inclusion B T hT Y)
      (Over.postPullbackIso (relocalizeSpacesFunctor B hT hS g) f))

/-! ### Full faithfulness -/

/-- The functor $\Lambda$ is fully faithful on the presheaves over a presheaf $F$. -/
def relocalizePresheafPostFullyFaithful (F : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u) :
    (Over.post (X := F) (OverShriek.relocalizePresheafFunctor g)).FullyFaithful :=
  have : (Over.post (X := F)
      (OverShriek.presheafEquivalence (U := B.obj hT)).functor).IsEquivalence := inferInstance
  have := (inferInstance : (Over.post
    (X := (Over.map (yoneda.map g)).obj
      ((OverShriek.presheafEquivalence (U := B.obj hT)).functor.obj F))
    (OverShriek.presheafEquivalence (U := B.obj hS)).inverse).IsEquivalence)
  have hE := DCAG.SheafOfModules.isEquivalence_overPost_overMap (yoneda.map g)
    ((OverShriek.presheafEquivalence (U := B.obj hT)).functor.obj F)
  have h₁ := Functor.FullyFaithful.ofFullyFaithful (Over.post (X := F)
      (OverShriek.presheafEquivalence (U := B.obj hT)).functor)
  have h₂ := (@Functor.asEquivalence _ _ _ _ _ hE).fullyFaithfulFunctor
  have h₃ := Functor.FullyFaithful.ofFullyFaithful (Over.post
    (X := (Over.map (yoneda.map g)).obj
      ((OverShriek.presheafEquivalence (U := B.obj hT)).functor.obj F))
    (OverShriek.presheafEquivalence (U := B.obj hS)).inverse)
  h₁.comp (h₂.comp h₃)

/-- The functor $\Lambda$ is fully faithful on the algebraic spaces over $X$. -/
def relocalizeSpacesPostFullyFaithful :
    (Over.post (X := X) (relocalizeSpacesFunctor B hT hS g)).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful
    (G := Over.post (X := relocalizeSpace B hT hS g X)
      (ObjectProperty.ι fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F))
    ((Functor.FullyFaithful.ofFullyFaithful (Over.post (X := X)
      (ObjectProperty.ι fun F : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u ↦
        IsAlgebraicSpace B T hT F))).comp
      (relocalizePresheafPostFullyFaithful B hT hS g X.1))

/-- The functor from the spaces-étale site of $X$ to that of $\Lambda X$ is fully faithful. -/
def relocalizeSpacesEtaleFullyFaithful : (relocalizeSpacesEtale B hT hS g X).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful
    (G := ObjectProperty.ι (IsEtaleOver B S hS (relocalizeSpace B hT hS g X)))
    ((ObjectProperty.fullyFaithfulι (IsEtaleOver B T hT X)).comp
      (relocalizeSpacesPostFullyFaithful B hT hS g X))

instance : (relocalizeSpacesEtale B hT hS g X).Full :=
  (relocalizeSpacesEtaleFullyFaithful B hT hS g X).full

instance : (relocalizeSpacesEtale B hT hS g X).Faithful :=
  (relocalizeSpacesEtaleFullyFaithful B hT hS g X).faithful

end AlgebraicGeometry.Space
