/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Tor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.InducedFiltration
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.PageComplex
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Cycles
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.DerivedCategories.Embedding.ExtendMap

@[expose] public section

/-!
# Spectral sequences for tensoring a chain complex with a module

For a bounded-below chain complex `K` of modules and a module `M`, a free resolution of
`M` gives a double complex. Its two filtrations give spectral sequences computing the
homology of the derived tensor product. One starts with the Tor groups of the homology
of `K`; the other starts with the Tor groups of the terms of `K`.

## Main definitions

* `moduleTensorBifunctor` is the tensor-product bifunctor for modules whose
  carriers may lie in a larger universe than the ring.
* `TorInDegree` extends Tor to an integer grading by zero in negative degrees.

## Implementation notes

The chain complex is represented by the cochain complex obtained by degree
reversal, so that `K_i` is written `K.X (-i)`. The derived tensor product is represented
by the total tensor complex with a free resolution of the module. We use the underlying
tensor-product bifunctor directly, allowing the module carriers to lie in a universe
larger than that of the ring. The ring, the terms of `K`, and `M` have independent
universes; `ULift` puts both arguments in a common module category before taking the
tensor product. The coordinate filtrations are sums of the images of the canonical
summand inclusions. Page projections identify the entire spectral sequences with these
filtered-complex constructions, including differentials and transition isomorphisms.
Convergence uses the induced filtration on homology and the unique comparison
compatible with cycle classes. The two spectral-sequence shapes use respectively the
bidegrees `(r - 1, -r)` and `(-r, r - 1)`, which reproduce the differentials in the
homological indexing.

Two definitions here are deliberately opaque `def`s rather than reducible abbreviations:
`tensorBicomplex`, the double complex, and `tensorStep`, the step of a coordinate filtration.
Reducible, every `isDefEq` on a type mentioning either descends into
`mapBifunctorHomologicalComplex` and into `Subobject.underlying` -- hence `ThinSkeleton`
representatives and `Classical.choose` -- and that descent, not the size of any one term, is what
exhausted the budget of every declaration downstream. The comparisons that genuinely need the
unfolding ask for it in declarations that carry their own budget. The package is assembled from
two halves, `TorSpectralSequenceSecond` and `TorSpectralSequenceFirst`, for the same reason: a
heartbeat ceiling is per declaration.

## References

* [The Stacks Project, Tag 061Z](https://stacks.math.columbia.edu/tag/061Z)
* [The Stacks Project, Tag 012X](https://stacks.math.columbia.edu/tag/012X)
* [The Stacks Project, Tag 0132](https://stacks.math.columbia.edu/tag/0132)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CochainComplex.Tor

universe u v w

/-- The tensor-product bifunctor on modules, formulated without requiring the ring and
the module carriers to lie in the same universe. -/
@[simps]
public noncomputable def moduleTensorBifunctor (R : Type u) [CommRing R] :
    ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} R where
  obj X :=
    { obj := fun Y ↦ ModuleCat.of R (TensorProduct R X Y)
      map := fun f ↦ ModuleCat.ofHom (f.hom.lTensor X)
      map_id := fun Y ↦ by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        rfl
      map_comp := fun f g ↦ ModuleCat.hom_ext (LinearMap.lTensor_comp _ _ _) }
  map f :=
    { app := fun Y ↦ ModuleCat.ofHom (f.hom.rTensor Y)
      naturality := by
        intro Y Z g
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        rfl }
  map_id X := by
    ext Y x y
    rfl
  map_comp f g := by
    ext Y x y
    rfl

/-- Tensoring with a fixed module is additive. -/
public instance (R : Type u) [CommRing R] (X : ModuleCat.{max u v} R) :
    ((moduleTensorBifunctor R).obj X).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.lTensor_add X f.hom g.hom)

/-- The tensor-product bifunctor preserves zero morphisms in the first variable. -/
public instance (R : Type u) [CommRing R] :
    (moduleTensorBifunctor.{u, v} R).PreservesZeroMorphisms where
  map_zero X Y := by
    ext Z z
    change ((0 : X →ₗ[R] Y).rTensor Z)
      (show TensorProduct R X Z from z) =
        (0 : TensorProduct R X Z →ₗ[R] TensorProduct R Y Z) z
    rw [LinearMap.rTensor_zero]

/-- Tor in an integral degree, extended by the zero object in negative degrees. -/
public noncomputable abbrev TorInDegree (R : Type u) [CommRing R] (n : ℤ)
    (X Y : ModuleCat.{max u v} R) : ModuleCat.{max u v} R :=
  if _h : 0 ≤ n then (((moduleTensorBifunctor R).obj X).leftDerived n.toNat).obj Y
  else ModuleCat.of R (ULift.{v} (Fin 0 → R))

end CochainComplex.Tor

end
