/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleInverseImageFiberType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Limits.Final.Type
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# The stalks of the inverse image of a sheaf of sets

Let $f : X → Y$ be a morphism of algebraic spaces over $S$, $x$ a geometric point of $X$ and $y$ its
image in $Y$. For a sheaf of sets $G$ on the small étale site of $Y$ the stalk of $f^{-1}G$ at $x$
is the stalk of $G$ at $y$.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleSkyscraperIso`: the direct image of the skyscraper sheaf at $x$
  is the skyscraper sheaf at $y$.
* `AlgebraicGeometry.Space.smallEtaleInverseImageFiberIso`: the isomorphism $(f^{-1}G)_x ≅ G_y$.

## References

* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The skyscraper sheaf at $x$ on the small étale site is the restriction of the one on the site of
algebraic spaces étale over $X$. -/
def chartSkyscraperIso :
    (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafFunctor (A := Type u) ≅
      (spacesEtaleSitePoint x).skyscraperSheafFunctor ⋙
        (comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) :=
  Iso.refl _

/-- On the sites of algebraic spaces étale over $X$ and $Y$, the direct image of the skyscraper
sheaf at $x$ is the skyscraper sheaf at $y$. -/
def spacesBaseChangeSkyscraperIso :
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    (spacesEtaleSitePoint x).skyscraperSheafFunctor (A := Type u) ⋙
        (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ≅
      (spacesEtaleSitePoint (geometricPointMap f.hom x)).skyscraperSheafFunctor := by
  letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  set u := (spacesBaseChange B S hS f).functor with hu
  set Px := spacesEtaleSitePoint x with hPx
  set Py := spacesEtaleSitePoint (geometricPointMap f.hom x) with hPy
  haveI : PreservesLimitsOfShape (Discrete PEmpty.{1}) u :=
    Functor.preservesLimitsOfShape_pempty_of_isTerminal u
      (SpacesEtale.isTerminalFinal B S hS Y)
      (isTerminalSpacesBaseChangeIdObj B S hS f)
  letI : HasFiniteLimits (SpacesEtale B S hS Y) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI : PreservesFiniteLimits u := preservesFiniteLimits_of_preservesTerminal_and_pullbacks u
  letI : RepresentablyFlat u := flat_of_preservesFiniteLimits u
  let hcover : CoverPreserving (SpacesEtale.topology B S hS Y)
      (SpacesEtale.topology B S hS X) u := CoverPreserving.of_isContinuous u _ _
  let efib : u ⋙ Px.fiber ≅ Py.fiber := spacesBaseChangeFiberIso B S hS f x
  haveI : InitiallySmall.{u} (u ⋙ Px.fiber).Elements :=
    initiallySmall_of_initial_of_initiallySmall
      (CategoryOfElements.equivalenceOfNatIso efib).inverse
  exact Px.skyscraperSheafFunctorCompSheafPushforwardContinuous u hcover (Type u) ≪≫
    Adjunction.rightAdjointUniq
      ((Px.comap u hcover).skyscraperSheafAdjunction.ofNatIsoLeft
        (Point.sheafFiberIsoOfFiberIso (Px.comap u hcover) Py efib))
      Py.skyscraperSheafAdjunction

/-- The direct image along $f$ of the skyscraper sheaf at $x$ is the skyscraper sheaf at the image
$y$ of $x$. -/
def smallEtaleSkyscraperIso :
    (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafFunctor (A := Type u) ⋙
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward ≅
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafFunctor := by
  letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact Functor.isoWhiskerRight (chartSkyscraperIso B S hS x) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (smallEtaleRingedToposHomPushforwardIso B S hS f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (spacesBaseChangeSkyscraperIso B S hS f x) _ ≪≫
    (chartSkyscraperIso B S hS (geometricPointMap f.hom x)).symm

/-- For a sheaf of sets $G$ on the small étale site of $Y$, the stalk of $f^{-1}G$ at a geometric
point $x$ is the stalk of $G$ at the image of $x$. -/
@[stacks 04K2 "part (4), for sheaves of sets at the universe of the structure rings"]
def smallEtaleInverseImageFiberIso :
    (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).sheafFiber (A := Type u) ≅
      (smallEtaleRingedToposHom B S hS f).toToposHom.inverseImage ⋙
        (etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := Type u) :=
  (conjugateIsoEquiv
      ((smallEtaleRingedToposHom B S hS f).toToposHom.adj.comp
        (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafAdjunction)
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafAdjunction).symm
    (smallEtaleSkyscraperIso B S hS f x)

end AlgebraicGeometry.Space

end

end
