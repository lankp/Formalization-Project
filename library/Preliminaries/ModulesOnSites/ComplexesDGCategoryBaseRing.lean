/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ComplexesDGCategoryBaseRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Linear structures over a base ring

## Main definitions

* `CategoryTheory.Linear.ofRingHom`: the restriction of scalars of a linear structure.

## Main results

* `AlgebraicGeometry.RingedSite.ringSheafSectionsIsMulCommutative`: the rings of sections of the
  structure sheaf of a ringed site are commutative.

## References

* [Stacks Project, Tag 0CS6](https://stacks.math.columbia.edu/tag/0CS6)
* [Stacks Project, Tag 09L9](https://stacks.math.columbia.edu/tag/09L9)
* [Stacks Project, Tag 09LE](https://stacks.math.columbia.edu/tag/09LE)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped IsMulCommutative

universe w r v u

namespace CategoryTheory.Linear

/-- An `S`-linear category is `R`-linear along a ring homomorphism `R →+* S`. -/
@[instance_reducible]
public def ofRingHom {R S : Type*} [CommRing R] [CommRing S] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear S D] (φ : R →+* S) : Linear R D where
  homModule P Q :=
    { smul := fun x f => φ x • f
      one_smul := fun f => show φ 1 • f = f by rw [map_one, one_smul]
      mul_smul := fun x y f => show φ (x * y) • f = φ x • φ y • f by rw [map_mul, mul_smul]
      smul_zero := fun x => show φ x • (0 : P ⟶ Q) = 0 from smul_zero _
      smul_add := fun x f g => show φ x • (f + g) = φ x • f + φ x • g from smul_add _ f g
      add_smul := fun x y f => show φ (x + y) • f = φ x • f + φ y • f by rw [map_add, add_smul]
      zero_smul := fun f => show φ 0 • f = 0 by rw [map_zero, zero_smul] }
  smul_comp P Q T x f g := Linear.smul_comp P Q T (φ x) f g
  comp_smul P Q T f x g := Linear.comp_smul P Q T f (φ x) g

end CategoryTheory.Linear

namespace AlgebraicGeometry.RingedSite

/-- The rings of sections of the structure sheaf of a ringed site are commutative. -/
public instance ringSheafSectionsIsMulCommutative (X : RingedSite.{u, v, w}) (U : X.Cᵒᵖ) :
    IsMulCommutative ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) :=
  ⟨⟨fun a b => mul_comm (G := X.O.obj.obj U) a b⟩⟩

end AlgebraicGeometry.RingedSite

end
