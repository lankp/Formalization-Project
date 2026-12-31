/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackCompAssoc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChangeUnderived
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.Categories.Adjunction.UniqueCompOfNatIsoRight
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PastingOfMates
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# Associativity of the composition of derived pullbacks of algebraic spaces

For morphisms $a \colon W \to X$, $b \colon X \to Y$ and $c \colon Y \to Z$ of algebraic spaces, the
two isomorphisms $La^* Lb^* Lc^* \cong L(c \circ b \circ a)^*$ built from the isomorphisms $Lf^*
Lg^* \cong L(g \circ f)^*$ agree.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleModulePullbackCompIso`: the isomorphism $f^* g^* \cong (g \circ
  f)^*$ for modules.
* `AlgebraicGeometry.Space.smallEtaleDerivedPushforwardCompIsoToposHom`: the isomorphism $Rg_* Rf_*
  \cong R(g \circ f)_*$ adjoint to that of derived pullbacks.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_assoc`: the associativity.

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0E46](https://stacks.math.columbia.edu/tag/0E46)
* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pullbackMapHomotopy)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Modules -/

section Modules

variable {W X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism $f^* g^* \cong (g \circ f)^*$ of pullbacks of modules along the morphisms of
small étale ringed topoi. -/
abbrev smallEtaleModulePullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS Y)
        (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS g).toModulesHom ⋙
        DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f).toModulesHom ≅
      DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS (f ≫ g)).toModulesHom :=
  (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).symm ≪≫ pullbackModulesCompTransport B S hS f g

/-- The isomorphism $f^* g^* \cong (g \circ f)^*$ is adjoint to $g_* f_* \cong (g \circ f)_*$. -/
theorem smallEtaleModulePullbackCompIso_eq_leftAdjointCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleModulePullbackCompIso B S hS f g =
      Adjunction.leftAdjointCompIso
        (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS g))
        (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS f))
        (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS (f ≫ g)))
        (pushforwardModulesCompAt B S hS f g) :=
  Adjunction.leftAdjointUniq_symm_trans_leftAdjointUniq_ofNatIsoRight _ _ _ _ _ _

/-- The isomorphisms $f^* g^* \cong (g \circ f)^*$ of pullbacks of modules are associative. -/
theorem smallEtaleModulePullbackCompIso_assoc (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    Functor.isoWhiskerLeft (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS Y)
        (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS c).toModulesHom)
          (smallEtaleModulePullbackCompIso B S hS a b) ≪≫
        smallEtaleModulePullbackCompIso B S hS (a ≫ b) c =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (smallEtaleModulePullbackCompIso B S hS b c)
          (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS W)
        (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS a).toModulesHom) ≪≫
        smallEtaleModulePullbackCompIso B S hS a (b ≫ c) := by
  simp only [smallEtaleModulePullbackCompIso_eq_leftAdjointCompIso]
  refine Adjunction.leftAdjointCompIso_assoc _ _ _ _ _ _ _ _ _ _ ?_
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ?_))
  exact (pushforwardModulesCompAt_assoc B S hS a b c M).symm

end Modules

/-! ### Homotopy categories -/

section Homotopy

variable {W X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism $f^* g^* \cong (g \circ f)^*$ on homotopy categories of complexes is induced by
that for modules. -/
theorem smallEtaleUnderivedPullbackCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    haveI := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS (f ≫ g))
    smallEtaleUnderivedPullbackCompIso B S hS f g =
      Functor.mapHomotopyCategoryCompIso (smallEtaleModulePullbackCompIso B S hS f g)
        (ComplexShape.up ℤ) := by
  have := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHomComp B S hS f g)
  have := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS (f ≫ g))
  exact DCAG.Homology.mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso _ _ _

/-- The isomorphisms $f^* g^* \cong (g \circ f)^*$ on homotopy categories of complexes are
associative. -/
theorem smallEtaleUnderivedPullbackCompIso_assoc (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    Functor.whiskerLeft (smallEtalePullbackMapHomotopy B S hS c)
          (smallEtaleUnderivedPullbackCompIso B S hS a b).hom ≫
        (smallEtaleUnderivedPullbackCompIso B S hS (a ≫ b) c).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (smallEtaleUnderivedPullbackCompIso B S hS b c).hom
          (smallEtalePullbackMapHomotopy B S hS a) ≫
        (smallEtaleUnderivedPullbackCompIso B S hS a (b ≫ c)).hom := by
  rw [smallEtaleUnderivedPullbackCompIso_eq, smallEtaleUnderivedPullbackCompIso_eq,
    smallEtaleUnderivedPullbackCompIso_eq, smallEtaleUnderivedPullbackCompIso_eq]
  exact DCAG.Cohomology.DerivedBaseChangeComposition.mapHomotopyCategoryCompIso_assoc _ _ _ _
    (congrArg Iso.hom (smallEtaleModulePullbackCompIso_assoc B S hS a b c)) _

end Homotopy

/-! ### Derived categories -/

section Derived

variable {W X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphisms $Lf^* Lg^* \cong L(g \circ f)^*$ of derived pullbacks are associative ([Stacks,
Tag 0D6D]). -/
theorem smallEtaleDerivedModulePullbackCompIso_assoc (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    Functor.whiskerLeft (smallEtaleDerivedModulePullback B S hS c)
          (smallEtaleDerivedModulePullbackCompIso B S hS a b).hom ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS (a ≫ b) c).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (smallEtaleDerivedModulePullbackCompIso B S hS b c).hom
          (smallEtaleDerivedModulePullback B S hS a) ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS a (b ≫ c)).hom :=
  DCAG.Cohomology.DerivedBaseChangeComposition.leftDerived_comparison_assoc
    (smallEtaleDerivedModulePullbackComparison B S hS c)
    (smallEtaleDerivedModulePullbackComparison B S hS b)
    (smallEtaleDerivedModulePullbackComparison B S hS a)
    (smallEtaleDerivedModulePullbackComparison B S hS (b ≫ c))
    (smallEtaleDerivedModulePullbackComparison B S hS (a ≫ b))
    (smallEtaleDerivedModulePullbackComparison B S hS (a ≫ b ≫ c))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
    (smallEtaleUnderivedPullbackCompIso B S hS b c).hom
    (smallEtaleUnderivedPullbackCompIso B S hS a b).hom
    (smallEtaleUnderivedPullbackCompIso B S hS (a ≫ b) c).hom
    (smallEtaleUnderivedPullbackCompIso B S hS a (b ≫ c)).hom
    (smallEtaleDerivedModulePullbackCompIso B S hS b c).hom
    (smallEtaleDerivedModulePullbackCompIso B S hS a b).hom
    (smallEtaleDerivedModulePullbackCompIso B S hS (a ≫ b) c).hom
    (smallEtaleDerivedModulePullbackCompIso B S hS a (b ≫ c)).hom
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS b c)
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS a b)
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS (a ≫ b) c)
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS a (b ≫ c))
    (smallEtaleUnderivedPullbackCompIso_assoc B S hS a b c)

/-- The associativity of the isomorphisms $Lf^* Lg^* \cong L(g \circ f)^*$, on an object ([Stacks,
Tag 0D6D]). -/
theorem smallEtaleDerivedModulePullbackCompIso_assoc_app (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))) :
    (smallEtaleDerivedModulePullbackCompIso B S hS a b).hom.app
          ((smallEtaleDerivedModulePullback B S hS c).obj K) ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS (a ≫ b) c).hom.app K =
      (smallEtaleDerivedModulePullback B S hS a).map
          ((smallEtaleDerivedModulePullbackCompIso B S hS b c).hom.app K) ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS a (b ≫ c)).hom.app K := by
  simpa using NatTrans.congr_app (smallEtaleDerivedModulePullbackCompIso_assoc B S hS a b c) K

end Derived

/-! ### Derived direct images -/

section Pushforward

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism $Rg_* Rf_* \cong R(g \circ f)_*$ of derived direct images which is adjoint to
$Lf^* Lg^* \cong L(g \circ f)^*$. -/
def smallEtaleDerivedPushforwardCompIsoToposHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedPushforward (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
        (smallEtaleRingedToposHom B S hS f) ⋙
      derivedPushforward (X := smallEtaleRingedTopos B S hS Y)
        (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS g) ≅
    derivedPushforward (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS (f ≫ g)) :=
  Adjunction.rightAdjointUniq
    (((smallEtaleDerivedModuleAdjunction B S hS g).comp
      (smallEtaleDerivedModuleAdjunction B S hS f)).ofNatIsoLeft
        (smallEtaleDerivedModulePullbackCompIso B S hS f g))
    (smallEtaleDerivedModuleAdjunction B S hS (f ≫ g))

end Pushforward

end AlgebraicGeometry.Space
