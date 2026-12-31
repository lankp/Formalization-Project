/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Tor amplitude and Tor dimension

Let `R` be a commutative ring. An object `K` of the derived category `D(R)` has *Tor amplitude
in `[a, b]`* when, for every `R`-module `M`, the cohomology of `K ⊗ᴸ M[0]` vanishes in every
degree outside `[a, b]`. It has *finite Tor dimension* when some finite interval works. A module
`M` has *Tor dimension at most `d`* when `M[0]` has Tor amplitude in `[-d, 0]`.

## Main definitions

* `DCAG.TorAmplitude.tensorModuleRight`: ordinary tensoring on the right, with
  independent ring and module universes.
* `DCAG.TorAmplitude.HasTorAmplitude`: Tor amplitude in `[a, b]`, Stacks 0652 (1).
* `DCAG.TorAmplitude.HasFiniteTorDimension`: finite Tor dimension, Stacks 0652 (2).
* `DCAG.TorAmplitude.HasTorDimensionLE`: Tor dimension of a module, Stacks 0652 (3).
* `DCAG.TorAmplitude.ModuleHasFiniteTorDimension`: finite Tor dimension of a module,
  Stacks 0652 (4).

## References

* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace DCAG.TorAmplitude

universe u v

/-- A cochain complex `K` is *bounded above* if there is an `N` with `K^n = 0` for all `n > N`. -/
def BoundedAbove {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  ∃ N : ℤ, ∀ n : ℤ, N < n → IsZero (K.X n)

/-- Ordinary tensoring on the right by `M`, with independent ring and module universes. -/
def tensorModuleRight {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj N := ModuleCat.of R (TensorProduct R N M)
  map f := ModuleCat.ofHom (f.hom.rTensor M)
  map_id N := ModuleCat.hom_ext (LinearMap.rTensor_id M N)
  map_comp f g := ModuleCat.hom_ext (LinearMap.rTensor_comp M g.hom f.hom)

instance {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    (tensorModuleRight M).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.rTensor_add M f.hom g.hom)

/-- An object `K` of `D(R)` has Tor amplitude in `[a, b]` if, for every `R`-module `M`, the
cohomology of `K ⊗ᴸ[R] M[0]` vanishes in every degree outside `[a, b]`. -/
@[stacks 0652 "(1)", sga "4½ Rapport 4.5" "tor-dimension ≤ r", sga "6 I 5.2" "Tor-amp(F) ⊂ [m,n]"]
def HasTorAmplitude {R : Type u} [CommRing R]
    [HasDerivedCategory (ModuleCat.{v} R)]
    (derivedTensor :
      DerivedCategory (ModuleCat.{v} R) ⥤
        DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R))
    (comparison : ∀ M : ModuleCat.{v} R,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (_isLeftDerived : ∀ M : ModuleCat.{v} R,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).IsLeftDerivedFunctor
        (comparison M)
        (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))
    (K : DerivedCategory (ModuleCat.{v} R)) (a b : ℤ) : Prop :=
  ∀ (M : ModuleCat.{v} R) (i : ℤ), i ∉ Set.Icc a b →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj
      ((derivedTensor.obj K).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)))

/-- An object of `D(R)` has finite Tor dimension if it has Tor amplitude in some finite
integer interval. See also [SGA, 5 I 1.10]. See also [SGA, 4½ Rapport 4.5], [SGA, 6 I 5.2]. -/
@[stacks 0652 "(2)"]
def HasFiniteTorDimension {R : Type u} [CommRing R]
    [HasDerivedCategory (ModuleCat.{v} R)]
    (derivedTensor :
      DerivedCategory (ModuleCat.{v} R) ⥤
        DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R))
    (comparison : ∀ M : ModuleCat.{v} R,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) ⟶
        (tensorModuleRight M).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ M : ModuleCat.{v} R,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).IsLeftDerivedFunctor
        (comparison M)
        (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))
    (K : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  ∃ a b : ℤ, HasTorAmplitude derivedTensor comparison isLeftDerived K a b

/-- An `R`-module `M` has Tor dimension at most `d` if `M[0]` has Tor amplitude in
`[-d, 0]`. See also [SGA, 4½ Rapport 4.5]. See also [SGA, 4 XVII 4.1.9]. -/
@[stacks 0652 "(3)"]
def HasTorDimensionLE {R : Type u} [CommRing R]
    [HasDerivedCategory (ModuleCat.{v} R)]
    (derivedTensor :
      DerivedCategory (ModuleCat.{v} R) ⥤
        DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R))
    (comparison : ∀ N : ModuleCat.{v} R,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) ⟶
        (tensorModuleRight N).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{v} R,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))
    (M : ModuleCat.{v} R) (d : ℤ) : Prop :=
  HasTorAmplitude derivedTensor comparison isLeftDerived
    ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) (-d) 0

/-- An `R`-module `M` has finite Tor dimension if `M[0]` has finite Tor dimension as an
object of `D(R)`. -/
@[stacks 0652 "(4)"]
def ModuleHasFiniteTorDimension {R : Type u} [CommRing R]
    [HasDerivedCategory (ModuleCat.{v} R)]
    (derivedTensor :
      DerivedCategory (ModuleCat.{v} R) ⥤
        DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R))
    (comparison : ∀ N : ModuleCat.{v} R,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) ⟶
        (tensorModuleRight N).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{v} R,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))
    (M : ModuleCat.{v} R) : Prop :=
  HasFiniteTorDimension derivedTensor comparison isLeftDerived
    ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)

/-! ### The certificate as a single datum -/

/-- A derived tensor product certified as the total left derived functor of ordinary tensoring
with each module placed in degree zero: the bifunctor, the comparison with termwise tensoring,
and the `IsLeftDerivedFunctor` certificate. This is exactly the datum Stacks 0652 reads Tor
amplitude off. -/
structure CertifiedDerivedTensoring (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat.{v} R)] where
  /-- The derived tensor bifunctor. -/
  tensor : DerivedCategory (ModuleCat.{v} R) ⥤
    DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R)
  /-- Comparison with ordinary termwise tensoring by a module placed in degree zero. -/
  comparison : ∀ M : ModuleCat.{v} R,
    DerivedCategory.Q ⋙ tensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) ⟶
      (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  /-- The comparison exhibits each `- ⊗ᴸ M[0]` as the total left derived functor of `- ⊗ M`. -/
  isLeftDerived : ∀ M : ModuleCat.{v} R,
    (tensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).IsLeftDerivedFunctor
      (comparison M)
      (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))

/-- Tor amplitude in `[a, b]` read off a bundled certificate. This is `HasTorAmplitude` at the
certificate's three fields, so it is the same proposition and not a second notion. -/
def CertifiedDerivedTensoring.HasTorAmplitudeIn {R : Type u} [CommRing R]
    [HasDerivedCategory (ModuleCat.{v} R)] (D : CertifiedDerivedTensoring.{u, v} R)
    (K : DerivedCategory (ModuleCat.{v} R)) (a b : ℤ) : Prop :=
  HasTorAmplitude D.tensor D.comparison D.isLeftDerived K a b

end DCAG.TorAmplitude
