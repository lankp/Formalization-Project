/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The unbounded derived category of abelian sheaves on a small étale site

The étale cohomology of this library is developed on bounded below derived categories, through
`CategoryTheory.Functor.rightDerivedFunctorPlus`. Several constructions in the étale theory are
however stated on the *unbounded* derived category `D(X_étale)` of abelian sheaves on the small
étale site of a scheme, with unbounded derived global sections `RΓ(X, -)` and unbounded derived
inverse image as its basic functors. This file introduces those three.

Unbounded derived global sections are the total right derived functor of the global sections
functor, taken on the localization of the homotopy category of cochain complexes; the existence
of that derivation is an instance argument here, as for
`AlgebraicGeometry.Stack.derivedGlobalSections` on the fppf site, so that this file depends only
on the site itself. It is not a hypothesis of the theory:
`DCAG.EtaleCohomology.smallEtaleGlobalSectionsAb_hasRightDerivedFunctor` discharges it for
every scheme, abelian sheaves on a small étale site being a Grothendieck abelian category and
hence having unbounded K-injective resolutions. Derived inverse image and the derived stalk at a
geometric point need no such hypothesis at all, both functors being exact, so each acts on
unbounded derived categories degreewise through
`CategoryTheory.Functor.mapDerivedCategory`.

The file also provides the descent construction those three are used with. A natural
transformation `τ : F ⟶ G ⋙ H` out of an *exact* functor `F` extends canonically to the derived
categories, as a transformation `F.mapDerivedCategory ⟶ G.mapDerivedCategory ⋙ RH` into the
composite of the degreewise action of `G` with a right derived functor of `H`: the degreewise
action of an exact functor is a right derived functor of itself, so the extension is the unique
one factoring the degreewise comparison through the unit of `RH`. This is what produces a
canonical map out of a derived stalk, and it is why the hypotheses on `F` and `G` are exactness
while `H` is only additive.

## Main results

* `DCAG.DerivedFunctor.isRightDerivedFunctor_mapDerivedCategory` — the degreewise action of an
  exact functor on unbounded derived categories is a right derived functor of that action on
  homotopy categories, because it inverts quasi-isomorphisms.

## References

* [Stacks Project, Tag 03QO](https://stacks.math.columbia.edu/tag/03QO)
* [Stacks Project, Tag 0GJN](https://stacks.math.columbia.edu/tag/0GJN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

namespace DCAG.DerivedFunctor

/-! ### Descending a transformation out of an exact functor to unbounded derived categories -/

section Descent

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [HasDerivedCategory.{w₁} A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂] [HasDerivedCategory.{w₂} A₂]
  {A₃ : Type u₃} [Category.{v₃} A₃] [Abelian A₃] [HasDerivedCategory.{w₃} A₃]
  (F : A₁ ⥤ A₃) [F.Additive] (G : A₁ ⥤ A₂) [G.Additive] (H : A₂ ⥤ A₃) [H.Additive]

section

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (RH : DerivedCategory A₂ ⥤ DerivedCategory A₃)
  (η : H.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RH)
  (τ : F ⟶ G ⋙ H)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The degreewise action of an exact functor on unbounded derived categories is a right derived
functor of its action on homotopy categories: that action inverts quasi-isomorphisms, the
witness being the identification of the two actions. -/
instance isRightDerivedFunctor_mapDerivedCategory :
    F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso A₁ (.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh

end

end Descent

end DCAG.DerivedFunctor

namespace DCAG.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

/-! ### The unbounded derived category of abelian sheaves on a small étale site -/

/-- Global sections of abelian sheaves on a small étale site form an additive functor: it is a
right adjoint, so it preserves binary products. -/
instance smallEtaleGlobalSectionsAb_additive (X : Scheme.{u}) :
    (Sheaf.Γ (smallEtaleTopology X) Ab.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

end DCAG.EtaleCohomology

end
