/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Tor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# `Tor` of modules in integral degrees

## Main definitions

* `CochainComplex.Tor.moduleTensorBifunctor`: the tensor product of modules, functorial in both
  variables.
* `CochainComplex.Tor.TorInDegree`: `Torₙ` for an integer `n`.
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex.Tor

universe u v

/-- The tensor product of modules, as a functor in both variables, for modules in a universe that
may be larger than that of the ring. -/
@[simps]
noncomputable def moduleTensorBifunctor (R : Type u) [CommRing R] :
    ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} R where
  obj X :=
    { obj := fun Y ↦ ModuleCat.of R (TensorProduct R X Y)
      map := fun f ↦ ModuleCat.ofHom (f.hom.lTensor X)
      map_id := fun _ ↦ ModuleCat.hom_ext (LinearMap.lTensor_id _ _)
      map_comp := fun _ _ ↦ ModuleCat.hom_ext (LinearMap.lTensor_comp _ _ _) }
  map f :=
    { app := fun Y ↦ ModuleCat.ofHom (f.hom.rTensor Y)
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (TensorProduct.ext rfl) }
  map_id _ := by
    ext Y : 2
    exact ModuleCat.hom_ext (LinearMap.rTensor_id _ _)
  map_comp _ _ := by
    ext Y : 2
    exact ModuleCat.hom_ext (LinearMap.rTensor_comp _ _ _)

/-- The tensor product with a fixed module is additive. -/
instance (R : Type u) [CommRing R] (X : ModuleCat.{max u v} R) :
    ((moduleTensorBifunctor R).obj X).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.lTensor_add X f.hom g.hom)

/-- The tensor product preserves zero morphisms in the first variable. -/
instance (R : Type u) [CommRing R] : (moduleTensorBifunctor.{u, v} R).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext Z : 2
    exact ModuleCat.hom_ext (LinearMap.rTensor_zero _)

/-- `Torₙ(X, Y)` for an integer `n`; it is zero for `n < 0`. -/
noncomputable abbrev TorInDegree (R : Type u) [CommRing R] (n : ℤ)
    (X Y : ModuleCat.{max u v} R) : ModuleCat.{max u v} R :=
  if _h : 0 ≤ n then (((moduleTensorBifunctor R).obj X).leftDerived n.toNat).obj Y
  else ModuleCat.of R (ULift.{v} (Fin 0 → R))

end CochainComplex.Tor
