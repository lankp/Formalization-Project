/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/KFlatResolutionSingleTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicModule
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor

/-!
# A K-flat resolution of one factor computes the derived tensor product of two modules

Let `R` be a commutative ring, `M` and `N` two `R`-modules and `P^• ⟶ M` a K-flat resolution of
`M`. Then

`M ⊗^𝐋_R N ≅ P^• ⊗_R N`  in `D(R)`,

the right-hand side being the degreewise tensor product. Indeed a K-flat resolution `L^• ⟶ N`
computes the derived tensor product `P^• ⊗_R L^•`, and `P^•` being K-flat the induced map
`P^• ⊗_R L^• ⟶ P^• ⊗_R N[0]` is a quasi-isomorphism; the right-hand factor of the latter is
concentrated in degree zero, so its total complex is the degreewise tensor product.

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor

attribute [local instance 10000] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

/-- **Tensoring with a K-flat complex in the first variable preserves quasi-isomorphisms.** This
is the mirror of `CochainComplex.KFlat.kFlat_tright_preserves_quasiIso`, obtained by reading
K-flatness at the transposed bifunctor. -/
theorem quasiIso_tleftCochain_map_of_kFlat (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : CochainComplex.KFlat.{u, u} P) {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : X ⟶ Y) (hf : QuasiIso f) :
    QuasiIso ((TleftCochain P).map f) :=
  CochainComplex.KFlatBifunctor.quasiIso_of_kFlatLeft (curriedTensor (ModuleCat.{u} R)) P
    (CochainComplex.KFlat.kFlatLeft_of_kFlat.{u, u} hP) f hf

end CochainComplex.DerivedTensor

end
