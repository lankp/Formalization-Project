/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DistinguishedTriangles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedLocalApproximations
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalRepresentationOfADerivedMap
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
import Preliminaries.Tags.StacksAttribute

/-!
# Perfect objects and distinguished triangles on a ringed site

Let `(C, O)` be a ringed site and let `(K, L, M, f, g, h)` be a distinguished triangle in
`D(O)`. If two of `K`, `L`, `M` are perfect then so is the third. This is Stacks 08G9.

## Implementation notes

The source offers two proofs. The one followed here is the second, which does not pass through
Stacks 08G8: above a small enough object both `K` and `L` are represented by strictly perfect
complexes, the map `K → L` is represented by a map of complexes (Stacks 08FR), and `M` is then
the cone of that map, which is strictly perfect by Stacks 08FM.

Carrying a strictly perfect model is stable under restriction along an arrow of the site, by
`DCAG.SheafOfModules.isStrictlyPerfect_restrictComplexAlong`, so the objects of `C` above
which a complex has one form a sieve; perfectness of the complex says exactly that this sieve is
covering above every object. Phrasing it that way turns the two layers of coverings produced by
the argument into a single application of the transitivity axiom, with no explicit binding of
presieves.

Stacks 08FR is available only for a site whose objects and morphisms live in the same universe,
so this file is stated at `RingedSite.{u, u, 0}`.

## References

* [Stacks Project, Tag 08G9](https://stacks.math.columbia.edu/tag/08G9)
* [Stacks Project, Tag 08FM](https://stacks.math.columbia.edu/tag/08FM)
* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u₁ u₂ v₁ v₂ u d

namespace AlgebraicGeometry.RingedSite

section Cone

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory B]

/-- Let `H` be an exact functor of abelian categories and let `T` be a distinguished triangle in
`D(A)` whose first two objects are represented by complexes `P` and `Q`. If the image under `H`
of the connecting map `P ⟶ Q` is represented by a map of complexes `β`, then the cone of `β`
represents `H(T.obj₃)`.

This is the general form of the step in Stacks 08G9 which exhibits the third object of a
distinguished triangle as a cone. -/
private theorem exists_cone_iso
    (H : A ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distinguishedTriangles)
    {P Q : CochainComplex A ℤ}
    (eP : DerivedCategory.Q.obj P ≅ T.obj₁) (eQ : DerivedCategory.Q.obj Q ≅ T.obj₂)
    (β : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
      (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q)
    (hβ : H.mapDerivedCategory.map (eP.hom ≫ T.mor₁ ≫ eQ.inv) ≫
        H.mapDerivedCategoryFactors.hom.app Q =
      H.mapDerivedCategoryFactors.hom.app P ≫ DerivedCategory.Q.map β) :
    Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCone β) ≅
      H.mapDerivedCategory.obj T.obj₃) := by
  let α := eP.hom ≫ T.mor₁ ≫ eQ.inv
  let i : Arrow.mk α ≅ Arrow.mk T.mor₁ := Arrow.isoMk eP eQ (by simp [α])
  let j : Arrow.mk (DerivedCategory.Q.map β) ≅ Arrow.mk (H.mapDerivedCategory.map α) :=
    Arrow.isoMk (H.mapDerivedCategoryFactors.app P).symm
      (H.mapDerivedCategoryFactors.app Q).symm (by
        change H.mapDerivedCategoryFactors.inv.app P ≫ H.mapDerivedCategory.map α =
          DerivedCategory.Q.map β ≫ H.mapDerivedCategoryFactors.inv.app Q
        apply (cancel_mono (H.mapDerivedCategoryFactors.hom.app Q)).mp
        simpa only [α, Functor.comp_obj, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
          Iso.inv_hom_id_app_assoc] using
          congrArg (fun f => H.mapDerivedCategoryFactors.inv.app P ≫ f) hβ)
  obtain ⟨e, _⟩ := exists_iso_of_arrow_iso
    (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle β))
    (H.mapDerivedCategory.mapTriangle.obj T)
    (DerivedCategory.mappingCone_triangle_distinguished β)
    (H.mapDerivedCategory.map_distinguished T hT)
    (j ≪≫ H.mapDerivedCategory.mapArrow.mapIso i)
  exact ⟨Triangle.π₃.mapIso e⟩

end Cone

variable (X : RingedSite.{u, u, 0})
variable [HasSheafify X.J AddCommGrpCat.{0}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{0}]
variable [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{0}]
variable [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{0}]

attribute [local instance] preservesFiniteLimitsOverFunctor preservesFiniteColimitsOverFunctor
  preservesFiniteLimitsOverMap' preservesFiniteColimitsOverMap'

/-- The category of sheaves of modules over the restriction of the structure sheaf to an object
`V` of the site has a derived category. -/
local instance trianglesHasDerivedOver (V : X.C) :
    HasDerivedCategory (SheafOfModules.{0} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) :=
  HasDerivedCategory.standard _

end AlgebraicGeometry.RingedSite

end
