/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusComparisons.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.CompositionComparisonIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Isomorphisms of right derived functors on the bounded below derived category

## Main definitions

* `CategoryTheory.Functor.rightDerivedFunctorPlusNatIso`: an isomorphism `F ≅ G` of additive
  functors gives an isomorphism `RF ≅ RG`.
* `CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic`: `R(G ∘ F) ≅ RG ∘ RF` if `F`
  carries injective objects to right acyclic objects for `G`.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public noncomputable section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits

namespace CategoryTheory.Functor

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### An isomorphism of functors on homotopy categories -/

section HomotopyCategoryPlus

variable {A : Type u} [Category.{v} A] [Preadditive A]
  {B : Type u'} [Category.{v'} B] [Preadditive B]

/-- The isomorphism of functors on `K⁺` induced by an isomorphism of additive functors. -/
def mapHomotopyCategoryPlusNatIso {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapHomotopyCategoryPlus ≅ G.mapHomotopyCategoryPlus :=
  ((HomotopyCategory.plus B).fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (HomotopyCategory.Plus.ι A)
      (DCAG.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ)))

end HomotopyCategoryPlus

/-! ### Invariance of the right derived functor -/

section Invariance

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  [EnoughInjectives A]

/-- An isomorphism `F ≅ G` of additive functors gives an isomorphism `RF ≅ RG` of functors on `D⁺`.
-/
def rightDerivedFunctorPlusNatIso {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
  rightDerivedNatIso _ _ F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso A)
    (isoWhiskerRight (mapHomotopyCategoryPlusNatIso e) DerivedCategory.Plus.Qh)

end Invariance

/-! ### The composition isomorphism under the acyclicity hypothesis -/

section AcyclicComposition

variable {A : Type u} {B : Type u'} {C : Type u''}
  [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
  [EnoughInjectives A] [EnoughInjectives B]

/-- If `F` carries injective objects to right acyclic objects for `G`, then the canonical map `R(G ∘
F) ⟶ RG ∘ RF` is an isomorphism. -/
theorem isIso_rightDerivedFunctorPlusComp_of_rightAcyclic
    (hFG : ∀ I : A, Injective I → G.rightAcyclic (F.obj I)) :
    IsIso (rightDerivedFunctorPlusComp F G) :=
  (isIso_iff_rightAcyclic_obj_injective F G (rightDerivedFunctorPlusComp F G)
    (rightDerivedFunctorPlusComp_fac F G)).2 hFG

/-- If `F` carries injective objects to right acyclic objects for `G`, the isomorphism `R(G ∘ F) ≅
RG ∘ RF` given by the canonical map. -/
def rightDerivedFunctorPlusCompIsoOfRightAcyclic
    (hFG : ∀ I : A, Injective I → G.rightAcyclic (F.obj I)) :
    (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  have := isIso_rightDerivedFunctorPlusComp_of_rightAcyclic F G hFG
  asIso (rightDerivedFunctorPlusComp F G)

end AcyclicComposition

end CategoryTheory.Functor

end
