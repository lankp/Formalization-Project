/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/CoextendDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.CommutativeAlgebra.Tor.TorOneBaseChange
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings

/-!
# Coextension of scalars as a Hom complex

Let `f : A → B` be a homomorphism of commutative rings and let `I` be a complex of `A`-modules.  The
coextension of scalars of `I`, with the terms `Hom_A(B, Iⁿ)`, is as a complex of `A`-modules the Hom
complex from `B` in degree zero to `I`.

## Main definitions

* `Dualizing.targetAsModule`: the ring `B` as an `A`-module.
* `Dualizing.coextendScalarsHomLinearEquiv`: the coextension of scalars of a module as a module of
  linear maps.
* `Dualizing.cochainFromSingleLinearEquiv`: cochains on a module in degree zero as linear maps.
* `Dualizing.coextendComplexIsoHomComplexSingle`: the isomorphism of complexes.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

@[expose] public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

universe u v

namespace Dualizing

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- The ring `B` as an `A`-module by `f`, in a larger universe. It is an abbreviation, since the
instances of the restriction of scalars are used. -/
noncomputable abbrev targetAsModule : ModuleCat.{max v u} A :=
  (ModuleCat.restrictScalars.{max v u} f).obj (ModuleCat.of B (ULift.{max v u} B))

/-- The coextension of scalars of `M` along `f` is, as an `A`-module, the module of `A`-linear maps
from `B` to `M`. -/
noncomputable def coextendScalarsHomLinearEquiv (M : ModuleCat.{max v u} A) :
    ((ModuleCat.restrictScalars.{max v u} f).obj
        ((ModuleCat.coextendScalars.{u, u, max v u} f).obj M) : Type (max v u)) ≃ₗ[A]
      ((targetAsModule.{u, v} f : Type (max v u)) →ₗ[A] (M : Type (max v u))) where
  toFun w := show (targetAsModule.{u, v} f : Type (max v u)) →ₗ[A] (M : Type (max v u)) from
    { toFun := fun x ↦ ModuleCat.CoextendScalars.equiv f M w x.down
      map_add' := fun x y ↦ (ModuleCat.CoextendScalars.equiv f M w).map_add _ _
      map_smul' := fun a x ↦ (ModuleCat.CoextendScalars.equiv f M w).map_smul a x.down }
  invFun h := (ModuleCat.CoextendScalars.equiv f M).symm
    { toFun := fun b ↦ h (ULift.up b)
      map_add' := fun x y ↦ h.map_add _ _
      map_smul' := fun a x ↦ h.map_smul a (ULift.up x) }
  left_inv _ := (ModuleCat.CoextendScalars.equiv f M).symm_apply_apply _
  right_inv _ := rfl
  map_add' w w' := by
    ext x
    exact LinearMap.congr_fun ((ModuleCat.CoextendScalars.equiv f M).map_add w w') x.down
  map_smul' a w := by
    ext x
    have h := (ModuleCat.CoextendScalars.equiv f M w).map_smul a x.down
    change (ModuleCat.CoextendScalars.equiv f M w) (x.down * f a) = _
    rw [mul_comm]
    exact h

/-- The cochains of degree `n` from a module `P` in degree zero to `I` are the linear maps from `P`
to the term of degree `n` of `I`. -/
noncomputable def cochainFromSingleLinearEquiv (P : ModuleCat.{max v u} A)
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (n : ℤ) :
    Cochain ((singleFunctor (ModuleCat.{max v u} A) 0).obj P) I n ≃ₗ[A]
      ((P : Type (max v u)) →ₗ[A] (I.X n : Type (max v u))) :=
  { (Cochain.fromSingleEquiv (p := 0) (q := n) (n := n) (by lia)).trans
      ModuleCat.homAddEquiv with
    map_smul' := fun a z ↦ by
      ext x
      simp [Cochain.fromSingleEquiv, Cochain.smul_v] }

/-- The coextension of scalars of a complex `I` along `f` is, as a complex of `A`-modules, the Hom
complex from `B` in degree zero to `I`. -/
noncomputable def coextendComplexIsoHomComplexSingle
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    ((ModuleCat.restrictScalars.{max v u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((coextendComplex.{u, u, v} f).obj I) ≅
      CochainComplex.HomComplexR A
        ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (targetAsModule.{u, v} f)) I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((coextendScalarsHomLinearEquiv.{u, v} f (I.X n)).trans
      (cochainFromSingleLinearEquiv.{u, v} (targetAsModule.{u, v} f) I n).symm).toModuleIso)
    (fun i j _ ↦ by
      ext w
      change δ i j (Cochain.fromSingleMk
            (ModuleCat.ofHom (coextendScalarsHomLinearEquiv.{u, v} f (I.X i) w))
            (by lia : (0 : ℤ) + i = i))
          = Cochain.fromSingleMk (ModuleCat.ofHom
              (coextendScalarsHomLinearEquiv.{u, v} f (I.X j)
                (((ModuleCat.restrictScalars.{max v u} f).map
                  ((ModuleCat.coextendScalars.{u, u, max v u} f).map (I.d i j))).hom w)))
            (by lia : (0 : ℤ) + j = j)
      rw [Cochain.δ_fromSingleMk _ (by lia : (0 : ℤ) + i = i) j j (by lia)]
      congr 1)

end Dualizing
