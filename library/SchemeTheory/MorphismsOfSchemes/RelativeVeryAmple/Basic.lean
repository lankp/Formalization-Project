/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmple/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleLocallyClosed.Basic
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# Pullbacks of modules under immersions over a base

## Main definitions

* `DCAG.RelativeVeryAmple.HasRelativeTwistImmersion`: a module is the pullback of a relatively ample
  module under an immersion over `S`.
* `DCAG.RelativeVeryAmple.modulePullbackPairIso`, `DCAG.RelativeVeryAmple.pullbackSquareIso`:
  pullbacks of modules under compositions and in commutative squares.
* `DCAG.RelativeVeryAmple.restrictPullbackIso`: the restriction of a pullback to the preimage of an
  open.

## References

* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeVeryAmple



/-- The invertible module `L` on `X` is the pullback of an invertible module ample relative to `P ⟶
S` under an immersion `X ⟶ P` over `S`, for some scheme `P` over `S`. -/
def HasRelativeTwistImmersion {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [IsInvertibleModule X L] : Prop :=
  ∃ (P : Scheme.{u}) (p : P ⟶ S) (M : P.Modules) (hM : IsInvertibleModule P M) (i : X ⟶ P),
    letI : IsInvertibleModule P M := hM
    IsImmersion i ∧ i ≫ p = f ∧ DCAG.RelativeAmple.IsRelativelyAmple p M ∧
      Nonempty (L ≅ (modulePullback i.toLRSHom.toShHom).obj M)



/-- The iterated pullback `a^* b^* M` is isomorphic to the pullback of `M` under the composite `a ≫
b`. -/
def modulePullbackPairIso {A B D : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ D) (M : D.Modules) :
    (modulePullback a.toLRSHom.toShHom).obj ((modulePullback b.toLRSHom.toShHom).obj M) ≅
      (modulePullback (a ≫ b).toLRSHom.toShHom).obj M :=
  ((DCAG.PullbackPseudofunctor.modulePullbackCompIso b.toLRSHom.toShHom
    a.toLRSHom.toShHom).app M).symm

/-- Equal morphisms have isomorphic pullbacks of a module. -/
def modulePullbackEqIso {A D : Scheme.{u}} {g g' : A ⟶ D} (h : g = g') (M : D.Modules) :
    (modulePullback g.toLRSHom.toShHom).obj M ≅
      (modulePullback g'.toLRSHom.toShHom).obj M :=
  eqToIso (congrArg (fun k : A ⟶ D => (modulePullback k.toLRSHom.toShHom).obj M) h)

/-- For a commutative square `a ≫ b = c ≫ d` of schemes, `a^* b^* M` is isomorphic to `c^* d^* M`.
-/
def pullbackSquareIso {A B C D : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C) (d : C ⟶ D)
    (hsq : a ≫ b = c ≫ d) (M : D.Modules) :
    (modulePullback a.toLRSHom.toShHom).obj ((modulePullback b.toLRSHom.toShHom).obj M) ≅
      (modulePullback c.toLRSHom.toShHom).obj ((modulePullback d.toLRSHom.toShHom).obj M) :=
  (modulePullbackPairIso a b M).trans
    ((modulePullbackEqIso hsq M).trans (modulePullbackPairIso c d M).symm)

/-- For a morphism `i : X ⟶ P` and an open `W` of `P`, the restriction of `i^* M` to `i⁻¹(W)` is the
pullback of the restriction of `M` to `W`. -/
def restrictPullbackIso {X P : Scheme.{u}} (i : X ⟶ P) (W : P.Opens) (M : P.Modules) :
    (modulePullback (i ⁻¹ᵁ W).ι.toLRSHom.toShHom).obj
        ((modulePullback i.toLRSHom.toShHom).obj M) ≅
      (modulePullback (i ∣_ W).toLRSHom.toShHom).obj
        ((modulePullback W.ι.toLRSHom.toShHom).obj M) :=
  pullbackSquareIso (i ⁻¹ᵁ W).ι i (i ∣_ W) W.ι (morphismRestrict_ι i W).symm M



end DCAG.RelativeVeryAmple

end
