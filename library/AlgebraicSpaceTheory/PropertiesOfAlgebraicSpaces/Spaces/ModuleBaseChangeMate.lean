/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleBaseChangeComparison
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesAdjunction
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PastingOfMates
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData

/-!
# The base change map of modules as a mate

For a commutative square of algebraic spaces, the base change map $f^*g_*M \to g'_*f'^*M$ is the
mate of the isomorphism $f'^*g^* \cong g'^*f^*$, and the isomorphisms of iterated pullbacks and
direct images are conjugate.

## Main results

* `AlgebraicGeometry.Space.conjugateEquiv_modulePullbackSquareComparison_inv`: the isomorphisms
  around the square are conjugate.
* `AlgebraicGeometry.Space.moduleBaseChangeMap_eq_mateEquiv`: the base change map is a mate.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedBaseChangePasting (transportNatTrans)

universe u

namespace AlgebraicGeometry.Space

/-- The identification of two equal functors is the transformation `transportNatTrans`. -/
theorem eqToHom_eq_transportNatTrans {A C : Type*} [Category A] [Category C] {F G : A ⥤ C}
    (e : F = G) : eqToHom e = transportNatTrans e := by
  subst e
  ext M
  simp [transportNatTrans]

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Conjugate

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphisms $(g \circ f)^* \cong f^*g^*$ and $g_*f_* \cong (g \circ f)_*$ are conjugate. -/
theorem conjugateEquiv_modulePullbackCompIso_inv (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((modulePullbackAdjunction B S hS g).comp (modulePullbackAdjunction B S hS f))
        (modulePullbackAdjunction B S hS (f ≫ g)) (modulePullbackCompIso B S hS f g).inv =
      (modulePushforwardCompIso B S hS f g).hom := by
  rw [modulePullbackCompIso_eq_leftAdjointCompIso]
  exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _

/-- The isomorphisms $f^*g^* \cong (g \circ f)^*$ and $(g \circ f)_* \cong g_*f_*$ are conjugate. -/
theorem conjugateEquiv_modulePullbackCompIso_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (modulePullbackAdjunction B S hS (f ≫ g))
        ((modulePullbackAdjunction B S hS g).comp (modulePullbackAdjunction B S hS f))
        (modulePullbackCompIso B S hS f g).hom =
      (modulePushforwardCompIso B S hS f g).inv := by
  refine (Iso.comp_hom_eq_id (modulePushforwardCompIso B S hS f g)).1 ?_
  rw [← conjugateEquiv_modulePullbackCompIso_inv f g, conjugateEquiv_comp]
  simp

end Conjugate

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- For a commutative square, the isomorphism of the two iterated pullbacks is conjugate to that of
the two iterated direct images. -/
theorem conjugateEquiv_modulePullbackSquareComparison_inv (comm : g' ≫ f = f' ≫ g) :
    conjugateEquiv ((modulePullbackAdjunction B S hS f).comp
          (modulePullbackAdjunction B S hS g'))
        ((modulePullbackAdjunction B S hS g).comp (modulePullbackAdjunction B S hS f'))
        (modulePullbackSquareComparison f g f' g' comm).inv =
      (modulePushforwardCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm) ≫
        (modulePushforwardCompIso B S hS f' g).inv := by
  have hα : (modulePullbackSquareComparison f g f' g' comm).inv =
      (modulePullbackCompIso B S hS f' g).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePullback B S hS k) comm).symm ≫
        (modulePullbackCompIso B S hS g' f).inv := by
    rw [modulePullbackSquareComparison]
    simp
  rw [hα, ← conjugateEquiv_comp _ (modulePullbackAdjunction B S hS (f' ≫ g)),
    ← conjugateEquiv_comp _ (modulePullbackAdjunction B S hS (g' ≫ f)),
    conjugateEquiv_modulePullbackCompIso_inv, conjugateEquiv_eqToHom_modulePullback comm,
    conjugateEquiv_modulePullbackCompIso_hom, Category.assoc]

/-- The base change map of a commutative square is the mate of the isomorphism of the two iterated
pullbacks. -/
theorem moduleBaseChangeMap_eq_mateEquiv (comm : g' ≫ f = f' ≫ g) :
    moduleBaseChangeMap f g f' g' comm =
      mateEquiv (modulePullbackAdjunction B S hS f) (modulePullbackAdjunction B S hS f')
        (TwoSquare.mk (modulePullback B S hS g) (modulePullback B S hS f)
          (modulePullback B S hS f') (modulePullback B S hS g')
          (modulePullbackSquareComparison f g f' g' comm).inv) := by
  refine (mateEquiv (modulePullbackAdjunction B S hS g')
    (modulePullbackAdjunction B S hS g)).injective ?_
  rw [moduleBaseChangeMap, Equiv.apply_symm_apply]
  exact ((iterated_mateEquiv_conjugateEquiv (modulePullbackAdjunction B S hS f)
        (modulePullbackAdjunction B S hS f') (modulePullbackAdjunction B S hS g)
        (modulePullbackAdjunction B S hS g') _).trans
      (conjugateEquiv_modulePullbackSquareComparison_inv f g f' g' comm)).symm

/-- The isomorphism of the two iterated pullbacks around a commutative square is the composite of
the isomorphisms of the pullbacks along the composites. -/
theorem modulePullbackSquareComparison_inv_eq (comm : g' ≫ f = f' ≫ g) :
    (modulePullbackSquareComparison f g f' g' comm).inv =
      (modulePullbackCompIso B S hS f' g).hom ≫
        transportNatTrans (congrArg (fun k : X' ⟶ Y ↦ modulePullback B S hS k) comm).symm ≫
        (modulePullbackCompIso B S hS g' f).inv := by
  rw [modulePullbackSquareComparison, ← eqToHom_eq_transportNatTrans]
  simp

end Square

section Paste

variable {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h : Y'' ⟶ Y') (f'' : X'' ⟶ Y'') (h' : X'' ⟶ X')

/-- Two adjacent commutative squares form a commutative rectangle. -/
theorem pasteBaseComm (comm₁ : g' ≫ f = f' ≫ g) (comm₂ : h' ≫ f' = f'' ≫ h) :
    (h' ≫ g') ≫ f = f'' ≫ (h ≫ g) := by
  rw [Category.assoc, comm₁, ← Category.assoc, comm₂, Category.assoc]

end Paste

end AlgebraicGeometry.Space
