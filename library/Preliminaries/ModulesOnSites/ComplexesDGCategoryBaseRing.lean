/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ComplexesDGCategoryBaseRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.DifferentialGradedAlgebra.DGCategory
public import Preliminaries.DifferentialGradedAlgebra.DifferentialGraded.HomRepresentation
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.Tags.StacksAttribute

/-!
# Complexes of modules on a site as a differential graded category over a base ring

Let `C` be a site and let `O` be a sheaf of rings on it whose rings of sections are commutative.
Multiplying by a global section of `O` makes the category of sheaves of `O`-modules linear over
the ring `Γ(C, O)` of global sections, which is
`DCAG.Cohomology.SiteModules.linearSheafOfModules`. The complexes of `O`-modules are therefore
the objects of a differential graded category *over `Γ(C, O)`*, and the endomorphism differential
graded algebra of a complex of `O`-modules is a `Γ(C, O)`-algebra, not merely a `ℤ`-algebra.

This is the base ring of Stacks 0CS6. There the datum is a ring `R` together with the structure
of a sheaf of commutative `R`-algebras on `O`; `AlgebraSheaf` is that datum, and
`AlgebraSheaf.toGlobalSections` identifies it with a ring map `R → Γ(C, O)`, so `Γ(C, O)` is the
universal choice of base ring and every other one is obtained from it by restricting scalars
along that map.

## Main definitions

* `CategoryTheory.Linear.ofRingHom`: a category linear over `S` is linear over any commutative
  ring mapping to `S`.

## Implementation notes

The differential graded category is `CochainComplex.dgCategoryLinear`, which is the same objects,
homogeneous morphisms, differential, composition and identities as the `ℤ`-linear
`CochainComplex.dgCategory` of Stacks 09L9 — they agree by `rfl` — with the module structure on
homogeneous morphisms kept.

Commutativity of the sections of `O` is assumed in the unbundled form
`∀ U, IsMulCommutative (O.obj.obj U)`, as in
`library/Preliminaries/CohomologyOnSites/Modules/GlobalSectionLinear.lean`; registering
`CommRing (O.obj.obj U)` globally would be a second route to `Ring (O.obj.obj U)` beside the one
`RingCat` carries. For a ringed site that hypothesis is discharged by
`AlgebraicGeometry.RingedSite.ringSheafSectionsIsMulCommutative`, which asserts only
commutativity of the multiplication and so introduces no such diamond.

`CategoryTheory.Linear.ofRingHom` is not an instance: a ring map is data, and two of them give
two different linear structures on the same category.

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

/-- A category linear over `S` is linear over any commutative ring mapping to `S`: a scalar acts
through its image. This is restriction of scalars for a linear structure, and it is data rather
than an instance because the ring map is. -/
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

/-- The rings of sections of the structure sheaf of a ringed site are commutative. Only
commutativity of the multiplication is asserted, so no second `Ring` instance on the sections is
introduced. -/
public instance ringSheafSectionsIsMulCommutative (X : RingedSite.{u, v, w}) (U : X.Cᵒᵖ) :
    IsMulCommutative ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) :=
  ⟨⟨fun a b => mul_comm (G := X.O.obj.obj U) a b⟩⟩

end AlgebraicGeometry.RingedSite

end
