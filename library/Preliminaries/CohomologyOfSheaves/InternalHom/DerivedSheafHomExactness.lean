/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafHomExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.DerivedCategories.DistinguishedOfIso

/-!
# The derived internal Hom and distinguished triangles

Let `T` be a distinguished triangle in the derived category of a ringed space and let `E` be an
object. The morphisms that `T` induces on `RSheafHom(-, E)` and on `RSheafHom(E, -)` extend to
distinguished triangles.

## Main results

* `DCAG.SheafOfModules.exists_distinguished_derivedSheafHom_first`: the statement for
  `RSheafHom(-, E)`.

## References

* [Stacks Project, Tag 08I0](https://stacks.math.columbia.edu/tag/08I0)
* [Stacks Project, Tag 08JC](https://stacks.math.columbia.edu/tag/08JC)
* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-- Let `T` be a distinguished triangle of `D(O_X)`. The morphisms
`RSheafHom(T₃, E) ⟶ RSheafHom(T₂, E) ⟶ RSheafHom(T₁, E)` extend by some third morphism to a
distinguished triangle. -/
theorem exists_distinguished_derivedSheafHom_first
    (E : DerivedCategory (StructureSheafModules Rc))
    (T : Triangle (DerivedCategory (StructureSheafModules Rc)))
    (hT : T ∈ distTriang (DerivedCategory (StructureSheafModules Rc))) :
    ∃ δ : ((derivedSheafHom Rc).flip.obj E).obj (op T.obj₁) ⟶
        (((derivedSheafHom Rc).flip.obj E).obj (op T.obj₃))⟦(1 : ℤ)⟧,
      Triangle.mk
        (((derivedSheafHom Rc).flip.obj E).map T.mor₂.op)
        (((derivedSheafHom Rc).flip.obj E).map T.mor₁.op)
        δ ∈ distTriang (DerivedCategory (StructureSheafModules Rc)) :=
  RingedSite.exists_distinguished_derivedSheafHom (ringedSite Rc) E T hT

end DCAG.SheafOfModules

end
