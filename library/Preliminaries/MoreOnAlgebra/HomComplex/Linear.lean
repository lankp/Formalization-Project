/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/ShiftHom.lean
StacksFrontier/Homology/HomComplex/RingEquivTransport.lean
StacksFrontier/Homology/HomComplex/CochainScalarTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.Basic

/-!
# Linear structures on Hom complexes

## Main definitions

* `CochainComplex.HomComplex.negOnePowLinearEquiv`: multiplication by `(-1)^k` as a linear
  automorphism.

## Main results

* `DCAG.ScalarTransport.postcomp_precomp`: precomposition and postcomposition on the Hom complex of
  a linear category commute.
* `CochainComplex.HomComplex.Cochain.isScalarTower`: for an `A`-algebra `B`, the cochains between
  two complexes of `B`-modules are a scalar tower over `A` and `B`. -/

@[expose] public section

open CategoryTheory

namespace CochainComplex.HomComplex

/-- Multiplication by the sign `(-1)^k`, as an `R`-linear automorphism of a module. -/
noncomputable def negOnePowLinearEquiv (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] (k : ℤ) : V ≃ₗ[R] V :=
  DistribMulAction.toLinearEquiv R V k.negOnePow

open scoped ModuleCat.Algebra in
/-- For an `A`-algebra `B`, the action of `A` on the cochains between two complexes of `B`-modules
is the action of `B` restricted along `A ⟶ B`.  This is not an instance, since the `A`-linear
structure on the category of `B`-modules is a scoped instance. -/
theorem Cochain.isScalarTower {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (P F : CochainComplex (ModuleCat B) ℤ) (n : ℤ) :
    IsScalarTower A B (Cochain P F n) where
  smul_assoc a b z := Cochain.ext _ _ fun p q hpq ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ smul_assoc a b ((z.v p q hpq).hom x))

end CochainComplex.HomComplex

namespace DCAG.ScalarTransport

open CochainComplex CochainComplex.HomComplex DCAG.HomComplex.TensorHomMap

/-- Precomposition and postcomposition on the Hom complex commute: both send a cochain `z` to
`g ≫ z ≫ h`. -/
@[reassoc]
theorem postcomp_precomp (R : Type*) [Ring R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {L' L M M' : CochainComplex C ℤ} (g : L' ⟶ L) (h : M ⟶ M') :
    postcomp R L M M' h ≫ precomp R L' L M' g =
      precomp R L' L M g ≫ postcomp R L' M M' h :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    (Cochain.comp_assoc (Cochain.ofHom g) z (Cochain.ofHom h) (zero_add _) (add_zero _)
      (by lia)).symm

end DCAG.ScalarTransport
