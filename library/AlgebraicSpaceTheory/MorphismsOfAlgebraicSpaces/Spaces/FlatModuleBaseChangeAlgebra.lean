/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleBaseChangeAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.CommutativeAlgebra.Flat.BaseChangeAlongFlatAlgebra

/-!
# Flat modules and base change

Let `R → A` and `R → S` be ring homomorphisms, `T` a flat algebra over `A ⊗_R S` and `M` an
`A`-module that is flat over `R`. Then `T ⊗_A M` is flat over `S`.

## References

* [Stacks Project, Tag 05VW](https://stacks.math.columbia.edu/tag/05VW)
* [Stacks Project, Tag 0584](https://stacks.math.columbia.edu/tag/0584)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe v w

/-- Let `P = A ⊗_R S` and let `T` be a flat `P`-algebra. If the `A`-module `M` is flat over `R`,
then `T ⊗_A M` is flat over `S`. -/
theorem Module.Flat.tensorProduct_of_isPushout (R A S P T M : Type*)
    [CommRing R] [CommRing A] [CommRing S] [CommRing P] [CommRing T]
    [Algebra R A] [Algebra R S] [Algebra R P]
    [Algebra A P] [Algebra S P] [IsScalarTower R A P] [IsScalarTower R S P]
    [Algebra A T] [Algebra S T] [Algebra P T]
    [IsScalarTower A P T] [IsScalarTower S P T]
    [Algebra.IsPushout R S A P] [Module.Flat P T]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Flat R M] :
    Module.Flat S (T ⊗[A] M) := by
  have hP : Module.Flat S (P ⊗[A] M) :=
    Module.Flat.of_linearEquiv (Algebra.IsPushout.cancelBaseChange R S A P M)
  have hT : Module.Flat S (T ⊗[P] (P ⊗[A] M)) := Module.Flat.tensorProduct_of_flat
  exact Module.Flat.of_linearEquiv
    ((AlgebraTensorModule.cancelBaseChange A P T T M).restrictScalars S).symm

/-- Let `R → A'` and `A → A'` be ring homomorphisms and `M` an `A`-module. The extension of scalars
of `M` in `ModuleCat` is flat over `R` if and only if `A' ⊗_A M` is. -/
theorem ModuleCat.flat_extendScalars_obj_iff {R A A' : Type w}
    [CommRing R] [CommRing A] [CommRing A'] (γ : A →+* A') (δ : R →+* A') (M : ModuleCat.{v} A) :
    (letI : Module R ↥((ModuleCat.extendScalars γ).obj M) := Module.compHom _ δ;
      Module.Flat R ↥((ModuleCat.extendScalars γ).obj M)) ↔
      (letI : Algebra A A' := γ.toAlgebra;
        letI : Algebra R A' := δ.toAlgebra;
        Module.Flat R (A' ⊗[A] M)) :=
  Iff.rfl

/-- Let `R → A'` be a ring homomorphism. Of two isomorphic `A'`-modules, one is flat over `R` if and
only if the other is. -/
theorem ModuleCat.flat_iff_of_iso {R A' : Type w} [CommRing R] [CommRing A'] (δ : R →+* A')
    {N P : ModuleCat.{v} A'} (e : N ≅ P) :
    letI : Module R ↥N := Module.compHom _ δ
    letI : Module R ↥P := Module.compHom _ δ
    (Module.Flat R ↥N ↔ Module.Flat R ↥P) := by
  let : Module R ↥N := Module.compHom _ δ
  let : Module R ↥P := Module.compHom _ δ
  let : Algebra R A' := δ.toAlgebra
  let : IsScalarTower R A' ↥N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower R A' ↥P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.Flat.equiv_iff (e.toLinearEquiv.restrictScalars R)

end
