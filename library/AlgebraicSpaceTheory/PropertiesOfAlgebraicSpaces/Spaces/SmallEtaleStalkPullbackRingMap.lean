/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkPullbackRingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageFiberType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap

/-!
# The map of structure sheaves on fibres of sheaves of sets

Let $f : X → Y$ be a morphism of algebraic spaces over $S$, $x$ a geometric point of $X$ and $y$ its
image in $Y$. The map $𝒪_{Y,y} → (f^{-1}𝒪_Y)_x → 𝒪_{X,x}$ of fibres of sheaves of sets is adjoint to
the composite of $f^♯$ and the map from $f_*𝒪_X$ to the skyscraper sheaf at $y$ with value
$𝒪_{X,x}$.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleStructureSetSheaf`: the sheaf of sets underlying the structure
  sheaf.
* `AlgebraicGeometry.Space.smallEtaleStructureSetSkyscraperHom`: the map from $𝒪_Y$ to the
  skyscraper sheaf at $y$.

## Main results

* `AlgebraicGeometry.Space.fiberIso_comp_setFSharpInverseImage`: the map of fibres is adjoint to the
  map to the skyscraper sheaf.
* `AlgebraicGeometry.Space.setFSharp_eq_forgetRing_fSharp`: the two forms of $f^♯$ on sheaves of
  sets agree.

## References

* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology Opposite
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sheaf of sets underlying the structure sheaf of the small étale ringed topos. -/
abbrev smallEtaleStructureSetSheaf (Z : AlgebraicSpaces B S hS) :
    Sheaf (SmallEtale.topology B S hS Z.1) (Type u) :=
  (sheafCompose (SmallEtale.topology B S hS Z.1) (forget RingCat.{u})).obj
    (ringedToposStructureRingSheaf B S hS Z)

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The fibre $𝒪_{X,x}$ at $x$ of the sheaf of sets underlying the structure sheaf. -/
abbrev smallEtaleStructureSetFiber :=
  ((etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := Type u)).obj
    (smallEtaleStructureSetSheaf B S hS X)

/-- The map from $𝒪_X$ to the skyscraper sheaf at $x$ with value $𝒪_{X,x}$ that takes germs at $x$.
-/
abbrev smallEtaleStructureSetUnit :
    smallEtaleStructureSetSheaf B S hS X ⟶
      (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafFunctor.obj
        (smallEtaleStructureSetFiber B S hS x) :=
  ((etaleSitePoint B S hS X.1 x X.2).skyscraperSheafAdjunction (A := Type u)).homEquiv
    (smallEtaleStructureSetSheaf B S hS X) (smallEtaleStructureSetFiber B S hS x) (𝟙 _)

/-- The map from $𝒪_Y$ to the skyscraper sheaf at $y$ with value $𝒪_{X,x}$: $f^♯$, followed by the
direct image of taking germs at $x$. -/
abbrev smallEtaleStructureSetSkyscraperHom :
    smallEtaleStructureSetSheaf B S hS Y ⟶
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafFunctor.obj
        (smallEtaleStructureSetFiber B S hS x) :=
  (sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
      (smallEtaleRingedToposModulesHom B S hS f).fSharp ≫
    (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map
      (smallEtaleStructureSetUnit B S hS x) ≫
    (smallEtaleSkyscraperIso B S hS f x).hom.app (smallEtaleStructureSetFiber B S hS x)

/-- The map $𝒪_{Y,y} → (f^{-1}𝒪_Y)_x → 𝒪_{X,x}$ is adjoint to the map from $𝒪_Y$ to the skyscraper
sheaf at $y$ with value $𝒪_{X,x}$. -/
theorem fiberIso_comp_setFSharpInverseImage :
    (smallEtaleInverseImageFiberIso B S hS f x).hom.app
          (smallEtaleStructureSetSheaf B S hS Y) ≫
        ((etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := Type u)).map
          ((sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u})).map
            (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage) =
      (((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafAdjunction
          (A := Type u)).homEquiv (smallEtaleStructureSetSheaf B S hS Y)
          (smallEtaleStructureSetFiber B S hS x)).symm
        (smallEtaleStructureSetSkyscraperHom B S hS f x) := by
  have hadj : ((smallEtaleRingedToposHom B S hS f).toToposHom.adj.homEquiv
        (smallEtaleStructureSetSheaf B S hS Y) (smallEtaleStructureSetSheaf B S hS X)).symm
      ((sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
        (smallEtaleRingedToposModulesHom B S hS f).fSharp) =
      (sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u})).map
        (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage :=
    (Equiv.symm_apply_eq _).2 (smallEtaleRingedToposModulesHom B S hS f).fSharp_adjunct
  have hcc := Adjunction.conjugate_comp
    (A := smallEtaleStructureSetSheaf B S hS Y) (B := smallEtaleStructureSetSheaf B S hS X)
    (M := smallEtaleStructureSetFiber B S hS x)
    (smallEtaleRingedToposHom B S hS f).toToposHom.adj
    ((etaleSitePoint B S hS X.1 x X.2).skyscraperSheafAdjunction (A := Type u))
    ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafAdjunction
      (A := Type u))
    (smallEtaleSkyscraperIso B S hS f x)
    ((sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
      (smallEtaleRingedToposModulesHom B S hS f).fSharp) (𝟙 _) _
    (Equiv.apply_symm_apply _ _).symm
  rw [hadj, Category.comp_id] at hcc
  exact hcc

/-- The map of sheaves of sets underlying $f^♯$ is the same for the morphism of ringed topoi and for
its form on sheaves of rings. -/
theorem setFSharp_eq_forgetRing_fSharp :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
        (smallEtaleRingedToposModulesHom B S hS f).fSharp =
      (smallEtaleRingedTopos B S hS Y).forgetRing.map
        (smallEtaleRingedToposHom B S hS f).fSharp := by
  refine Eq.trans (AlgebraicGeometry.RingedToposHom.ringSheafMap_ringFsharp
    (smallEtaleRingedToposHom B S hS f)) ?_
  refine Eq.trans (congrArg
    ((smallEtaleRingedToposHom B S hS f).toToposHom.adj.homEquiv
      ((smallEtaleRingedTopos B S hS Y).forgetRing.obj (smallEtaleRingedTopos B S hS Y).O)
      ((smallEtaleRingedTopos B S hS X).forgetRing.obj (smallEtaleRingedTopos B S hS X).O))
    (AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv
      (smallEtaleRingedToposHom B S hS f))) ?_
  exact Equiv.apply_symm_apply _ _

end AlgebraicGeometry.Space

end

end
