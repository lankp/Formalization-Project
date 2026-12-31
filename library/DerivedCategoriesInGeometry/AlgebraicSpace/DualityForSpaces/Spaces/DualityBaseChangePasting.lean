/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityBaseChangePasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChangePasting
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBaseChange

/-!
# Pasting of base change maps on the quasi-coherent derived categories of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedModulePullbackCompIso`: `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` on
  `D_QCoh`.
* `AlgebraicGeometry.Space.quasicoherentDerivedPushforwardCompIso`: `Rg_* ∘ Rf_* ≅ R(g ∘ f)_*` on
  `D_QCoh`.

## Main results

* `AlgebraicGeometry.Space.quasicoherentDerivedBaseChange_vertical`,
  `AlgebraicGeometry.Space.quasicoherentDerivedBaseChange_horizontal`: the base change map of the
  outer rectangle of two commutative squares is the composite of those of the squares.

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0E46](https://stacks.math.columbia.edu/tag/0E46)
* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Composition

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` on `D_QCoh`. -/
def quasicoherentDerivedModulePullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    quasicoherentDerivedModulePullback g ⋙ quasicoherentDerivedModulePullback f ≅
      quasicoherentDerivedModulePullback (f ≫ g) :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _
      ((smallEtaleDerivedModulePullbackCompIso B S hS f g).app K.obj))
    (fun φ => ObjectProperty.hom_ext _
      ((smallEtaleDerivedModulePullbackCompIso B S hS f g).hom.naturality φ.hom))

/-- The isomorphism `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` on `D_QCoh` is the restriction of that on the derived
categories of modules. -/
@[simp]
theorem quasicoherentDerivedModulePullbackCompIso_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (K) :
    ((quasicoherentDerivedModulePullbackCompIso f g).hom.app K).hom =
      (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom.app K.obj := rfl

/-- The inverse of `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` on `D_QCoh` is the restriction of that on the derived
categories of modules. -/
@[simp]
theorem quasicoherentDerivedModulePullbackCompIso_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (K) :
    ((quasicoherentDerivedModulePullbackCompIso f g).inv.app K).hom =
      (smallEtaleDerivedModulePullbackCompIso B S hS f g).inv.app K.obj := rfl

/-- The isomorphism `Rg_* ∘ Rf_* ≅ R(g ∘ f)_*` on `D_QCoh`. -/
def quasicoherentDerivedPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
    (hfgqc : IsQuasiCompact B S hS (f ≫ g).hom) (hfgqs : IsQuasiSeparated B S hS (f ≫ g).hom) :
    quasicoherentDerivedPushforward B S hS f hfqc hfqs ⋙
        quasicoherentDerivedPushforward B S hS g hgqc hgqs ≅
      quasicoherentDerivedPushforward B S hS (f ≫ g) hfgqc hfgqs :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _
      ((smallEtaleDerivedPushforwardCompIsoToposHom B S hS f g).app K.obj))
    (fun φ => ObjectProperty.hom_ext _
      ((smallEtaleDerivedPushforwardCompIsoToposHom B S hS f g).hom.naturality φ.hom))

/-- The isomorphism `Rg_* ∘ Rf_* ≅ R(g ∘ f)_*` on `D_QCoh` is the restriction of that on the derived
categories of modules. -/
@[simp]
theorem quasicoherentDerivedPushforwardCompIso_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfqc hfqs hgqc hgqs hfgqc hfgqs) (K) :
    ((quasicoherentDerivedPushforwardCompIso f g hfqc hfqs hgqc hgqs hfgqc hfgqs).hom.app K).hom =
      (smallEtaleDerivedPushforwardCompIsoToposHom B S hS f g).hom.app K.obj := rfl

/-- The inverse of `Rg_* ∘ Rf_* ≅ R(g ∘ f)_*` on `D_QCoh` is the restriction of that on the derived
categories of modules. -/
@[simp]
theorem quasicoherentDerivedPushforwardCompIso_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfqc hfqs hgqc hgqs hfgqc hfgqs) (K) :
    ((quasicoherentDerivedPushforwardCompIso f g hfqc hfqs hgqc hgqs hfgqc hfgqs).inv.app K).hom =
      (smallEtaleDerivedPushforwardCompIsoToposHom B S hS f g).inv.app K.obj := rfl

end Composition

section Vertical

variable {X X' Y Y' Z Z' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y')
  (g' : Y' ⟶ Z') (k : X' ⟶ X) (l : Y' ⟶ Y) (m : Z' ⟶ Z)
  (wtop : k ≫ f = f' ≫ l) (wbot : l ≫ g = g' ≫ m)
  (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
  (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
  (hfgqc : IsQuasiCompact B S hS (f ≫ g).hom) (hfgqs : IsQuasiSeparated B S hS (f ≫ g).hom)
  (hf'qc : IsQuasiCompact B S hS f'.hom) (hf'qs : IsQuasiSeparated B S hS f'.hom)
  (hg'qc : IsQuasiCompact B S hS g'.hom) (hg'qs : IsQuasiSeparated B S hS g'.hom)
  (hfg'qc : IsQuasiCompact B S hS (f' ≫ g').hom)
  (hfg'qs : IsQuasiSeparated B S hS (f' ≫ g').hom)

/-- The base change map of the outer rectangle of two vertically composable commutative squares is
the vertical composite of those of the two squares. -/
theorem quasicoherentDerivedBaseChange_vertical (K) :
    (quasicoherentDerivedBaseChange (f ≫ g) m (f' ≫ g') k
        (comp_stack B S hS f g f' g' k l m wtop wbot) hfgqc hfgqs hfg'qc hfg'qs).app K =
      (quasicoherentDerivedModulePullback m).map
          ((quasicoherentDerivedPushforwardCompIso f g hfqc hfqs hgqc hgqs hfgqc hfgqs).inv.app
            K) ≫
        (quasicoherentDerivedBaseChange g m g' l wbot hgqc hgqs hg'qc hg'qs).app
          ((quasicoherentDerivedPushforward B S hS f hfqc hfqs).obj K) ≫
        (quasicoherentDerivedPushforward B S hS g' hg'qc hg'qs).map
          ((quasicoherentDerivedBaseChange f l f' k wtop hfqc hfqs hf'qc hf'qs).app K) ≫
        (quasicoherentDerivedPushforwardCompIso f' g' hf'qc hf'qs hg'qc hg'qs hfg'qc
          hfg'qs).hom.app ((quasicoherentDerivedModulePullback k).obj K) :=
  ObjectProperty.hom_ext _
    (smallEtaleDerivedBaseChangeMap_vertical B S hS f g f' g' k l m wtop wbot K.obj).symm

end Vertical

section Horizontal

variable {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (f' : X' ⟶ Y')
  (f'' : X'' ⟶ Y'') (g' : X' ⟶ X) (g'' : X'' ⟶ X') (g : Y' ⟶ Y) (h : Y'' ⟶ Y')
  (w : g' ≫ f = f' ≫ g) (w' : g'' ≫ f' = f'' ≫ h)
  (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
  (hf'qc : IsQuasiCompact B S hS f'.hom) (hf'qs : IsQuasiSeparated B S hS f'.hom)
  (hf''qc : IsQuasiCompact B S hS f''.hom) (hf''qs : IsQuasiSeparated B S hS f''.hom)

/-- The base change map of the outer rectangle of two horizontally composable commutative squares is
the horizontal composite of those of the two squares. -/
theorem quasicoherentDerivedBaseChange_horizontal (K) :
    (quasicoherentDerivedBaseChange f (h ≫ g) f'' (g'' ≫ g')
        (comp_rectangle_smallEtaleDerivedBaseChange B S hS f f' f'' g' g'' g h w w')
        hfqc hfqs hf''qc hf''qs).app K =
      (quasicoherentDerivedModulePullbackCompIso h g).inv.app
          ((quasicoherentDerivedPushforward B S hS f hfqc hfqs).obj K) ≫
        (quasicoherentDerivedModulePullback h).map
          ((quasicoherentDerivedBaseChange f g f' g' w hfqc hfqs hf'qc hf'qs).app K) ≫
        (quasicoherentDerivedBaseChange f' h f'' g'' w' hf'qc hf'qs hf''qc hf''qs).app
          ((quasicoherentDerivedModulePullback g').obj K) ≫
        (quasicoherentDerivedPushforward B S hS f'' hf''qc hf''qs).map
          ((quasicoherentDerivedModulePullbackCompIso g'' g').hom.app K) :=
  ObjectProperty.hom_ext _
    (smallEtaleDerivedBaseChangeMap_horizontal B S hS f f' f'' g' g'' g h w w' K.obj).symm

end Horizontal

end AlgebraicGeometry.Space

end
