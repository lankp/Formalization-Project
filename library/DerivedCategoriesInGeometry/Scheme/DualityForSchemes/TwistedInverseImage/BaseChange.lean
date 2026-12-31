/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Base change for the twisted inverse image

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

let `a`, `a'` be the right adjoints of `Rf_*`, `Rf'_*` on `D_QCoh` ([Stacks, Tag 0A9E]).  This file
has the transformation `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*` ([Stacks, Tag 0A9K]) and, if `ξ` is invertible,
the base change map `L(g')^* ∘ a ⟶ a' ∘ Lg^*` ([Stacks, Tag 0AA6]).

## Main definitions

* `DCAG.Duality.derivedPushforwardCompIso`: the isomorphism `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`.
* `DCAG.Duality.derivedPushforwardSquareIso`,
  `DCAG.Duality.quasiCoherentDerivedPushforwardSquareIso`: the isomorphism
  `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*` of a commutative square, on `D(𝒪)` and on `D_QCoh`.
* `DCAG.Duality.twistedInverseImagePushforwardBaseChange`: the transformation `ξ`.
* `DCAG.Duality.twistedInverseImageBaseChangeMap`: the base change map.

## Implementation notes

`ξ` is the mate of the isomorphism `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*`.  The derived base change map
`Lg^* Rf_* ⟶ Rf'_* L(g')^*` ([Stacks, Tag 08HY]), whose mate it is in [Stacks, Tag 0A9K], is itself
a mate of this isomorphism.

## References

* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.Duality

/-! ### The composition formula for derived direct image -/

section Composition

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **The isomorphism `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`** of derived direct images: both are right adjoint
to `L(f ≫ g)^*`. -/
def derivedPushforwardCompIso :
    derivedPushforward f ⋙ derivedPushforward g ≅ derivedPushforward (f ≫ g) :=
  Adjunction.rightAdjointUniq
    (((derivedAdjunction g).comp (derivedAdjunction f)).ofNatIsoLeft
      (derivedPullbackCompIso f g))
    (derivedAdjunction (f ≫ g))

end Composition

/-! ### Derived direct image around a commutative square -/

section Square

variable {X' X Y' Y : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  (hpushg' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward g').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor Y'.Modules i).obj
      ((derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushg : ∀ (K : quasiCoherentDerivedCategory Y') (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward g).obj K.obj)).IsQuasicoherent)

/-- **The isomorphism `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*`** of a commutative square of schemes: both are
derived direct image along `g' ≫ f = f' ≫ g`. -/
def derivedPushforwardSquareIso (w : g' ≫ f = f' ≫ g) :
    derivedPushforward g' ⋙ derivedPushforward f ≅
      derivedPushforward f' ⋙ derivedPushforward g :=
  derivedPushforwardCompIso g' f ≪≫
    eqToIso (congrArg (fun h : X' ⟶ Y ↦ derivedPushforward h) w) ≪≫
      (derivedPushforwardCompIso f' g).symm

/-- The isomorphism `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*` of a commutative square of schemes on `D_QCoh`, if
the four derived direct images preserve quasi-coherent cohomology. -/
def quasiCoherentDerivedPushforwardSquareIso (w : g' ≫ f = f' ≫ g) :
    quasiCoherentDerivedPushforward g' hpushg' ⋙ quasiCoherentDerivedPushforward f hpushf ≅
      quasiCoherentDerivedPushforward f' hpushf' ⋙ quasiCoherentDerivedPushforward g hpushg :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _ ((derivedPushforwardSquareIso g' f' f g w).app K.obj))
    fun e ↦ ObjectProperty.hom_ext _ <|
      (derivedPushforwardSquareIso g' f' f g w).hom.naturality e.hom

end Square

/-! ### The two base change transformations -/

section BaseChange

variable {X' X Y' Y : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  (hpushg' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward g').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory X') (i : ℤ),
    ((DerivedCategory.homologyFunctor Y'.Modules i).obj
      ((derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushg : ∀ (K : quasiCoherentDerivedCategory Y') (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward g).obj K.obj)).IsQuasicoherent)
  [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]

/-- **The transformation `ξ : Rg'_* ∘ a' ⟶ a ∘ Rg_*`** ([Stacks, Tag 0A9K]) for a cartesian square
of schemes whose derived direct images preserve quasi-coherent cohomology: the mate of the
isomorphism `Rg'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rg_*` for the adjunctions `Rf_* ⊣ a` and `Rf'_* ⊣ a'`. -/
def twistedInverseImagePushforwardBaseChange (sq : IsPullback g' f' f g) :
    twistedInverseImage f' hpushf' ⋙ quasiCoherentDerivedPushforward g' hpushg' ⟶
      quasiCoherentDerivedPushforward g hpushg ⋙ twistedInverseImage f hpushf :=
  mateEquiv (twistedInverseImageAdjunction f' hpushf') (twistedInverseImageAdjunction f hpushf)
    (quasiCoherentDerivedPushforwardSquareIso g' f' f g hpushg' hpushf hpushf' hpushg sq.w).hom

/-- **The base change map `L(g')^* ∘ a ⟶ a' ∘ Lg^*`** ([Stacks, Tag 0AA6]) for a cartesian square of
schemes for which `ξ` is invertible: the unit of `Lg^* ⊣ Rg_*`, then `L(g')^* ⋆ ξ⁻¹ ⋆ Lg^*`, then
the counit of `L(g')^* ⊣ Rg'_*`.  For a Tor independent square `ξ` is invertible, by
`DCAG.Duality.isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent`. -/
@[stacks 0AA6]
def twistedInverseImageBaseChangeMap (sq : IsPullback g' f' f g)
    [IsIso (twistedInverseImagePushforwardBaseChange g' f' f g hpushg' hpushf hpushf' hpushg
      sq)] :
    twistedInverseImage f hpushf ⋙ quasiCoherentDerivedPullback' g' ⟶
      quasiCoherentDerivedPullback' g ⋙ twistedInverseImage f' hpushf' :=
  let a := twistedInverseImage f hpushf
  let a' := twistedInverseImage f' hpushf'
  let L := quasiCoherentDerivedPullback' g
  let L' := quasiCoherentDerivedPullback' g'
  let R := quasiCoherentDerivedPushforward g hpushg
  let R' := quasiCoherentDerivedPushforward g' hpushg'
  let adjg := quasiCoherentDerivedAdjunction g
    (isQuasicoherent_homology_derivedPullback' g) hpushg
  let adjg' := quasiCoherentDerivedAdjunction g'
    (isQuasicoherent_homology_derivedPullback' g') hpushg'
  let ξ := twistedInverseImagePushforwardBaseChange g' f' f g hpushg' hpushf hpushf' hpushg sq
  Functor.whiskerRight (a.leftUnitor.inv ≫ Functor.whiskerRight adjg.unit a) L' ≫
    Functor.whiskerRight ((Functor.associator L R a).hom ≫
      Functor.whiskerLeft L (inv ξ) ≫ (Functor.associator L a' R').inv) L' ≫
    (Functor.associator (L ⋙ a') R' L').hom ≫
      Functor.whiskerLeft (L ⋙ a') adjg'.counit ≫ (L ⋙ a').rightUnitor.hom

end BaseChange

end DCAG.Duality

end
