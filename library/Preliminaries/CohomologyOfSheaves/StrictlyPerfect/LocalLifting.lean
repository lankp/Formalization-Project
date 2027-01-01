/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectHomotopyGlobal.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectCone.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectLocalRep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
import Preliminaries.DerivedCategories.DerivedCategory.MappingConeApproximation
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Local lifts of morphisms from strictly perfect complexes

On a ringed space, a morphism from a direct summand of a finite free module lifts locally through an
epimorphism. A morphism from a strictly perfect complex lifts locally, up to homotopy, through a
morphism of complexes which is an isomorphism on cohomology in high degrees.

## Main results

* `AlgebraicGeometry.RingedSpace.exists_local_lift_over_of_isDirectSummandOfFiniteFree`: the lift
  for modules, for a morphism defined over an open.
* `AlgebraicGeometry.RingedSpace.exists_local_lift_homotopy` and
  `AlgebraicGeometry.RingedSpace.exists_local_lift_homotopy_restrictModules`: the lift for
  complexes, on the slice over an open and on the open subspace.

## References

* [Stacks Project, Tag 08C6](https://stacks.math.columbia.edu/tag/08C6)
* [Stacks Project, Tag 08C8](https://stacks.math.columbia.edu/tag/08C8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
  StrictlyPerfect

open SheafOfModules (overFunctor overFunctorMap overMap overRestrict)

namespace CochainComplex

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] {D' : Type u₃} [Category.{v₃} D'] [Preadditive D']

/-- Let `Φ` be an additive functor and let `α` and `f` be morphisms of complexes with the same
target. If the composite of `α` with the inclusion of `F` in the cone of `f` becomes null homotopic
under `Φ`, then `Φ(α)` lifts through `Φ(f)` up to homotopy. -/
theorem exists_lift_homotopy_of_homotopy_comp_inr (Φ : C ⥤ D) [Φ.Additive] [HasZeroObject D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    {E F G : CochainComplex C ℤ} (α : E ⟶ F) (f : G ⟶ F)
    (h : Nonempty (Homotopy ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (α ≫ mappingCone.inr f)) 0)) :
    ∃ β : (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
        (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj G,
      Nonempty (Homotopy (β ≫ (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map α)) := by
  let T := Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  let Q := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  have hcomp : Q.map (T.map α) ≫ Q.map (mappingCone.inr (T.map f)) = 0 := by
    have hinr : T.map α ≫ mappingCone.inr (T.map f) =
        T.map (α ≫ mappingCone.inr f) ≫ (mappingCone.mapHomologicalComplexIso f Φ).hom := by
      rw [T.map_comp, Category.assoc, mappingCone.map_inr]
    rw [← Q.map_comp, hinr, Q.map_comp, (HomotopyCategory.quotient_map_eq_zero_iff _).2 h,
      zero_comp]
  obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished (T.map f)) (Q.map (T.map α)) hcomp
  obtain ⟨β, rfl⟩ := Q.map_surjective β
  exact ⟨β, ⟨HomotopyCategory.homotopyOfEq _ _ ((Q.map_comp _ _).trans hβ.symm)⟩⟩

/-- Let `Φ`, `T` and `Ψ` be additive functors with `T ∘ Φ ≅ Ψ`. If `Φ(α)` lifts through `Φ(f)` up to
homotopy, then `Ψ(α)` lifts through `Ψ(f)` up to homotopy. -/
theorem exists_homotopy_lift_of_comp_natIso (Φ : C ⥤ D) (T : D ⥤ D') (Ψ : C ⥤ D') [Φ.Additive]
    [T.Additive] [Ψ.Additive] (ε : Φ ⋙ T ≅ Ψ) {E F G : CochainComplex C ℤ} (α : E ⟶ F)
    (f : G ⟶ F)
    (h : ∃ β : (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
        (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj G,
      Nonempty (Homotopy (β ≫ (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map α))) :
    ∃ β : (Ψ.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
        (Ψ.mapHomologicalComplex (ComplexShape.up ℤ)).obj G,
      Nonempty (Homotopy (β ≫ (Ψ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
        ((Ψ.mapHomologicalComplex (ComplexShape.up ℤ)).map α)) := by
  obtain ⟨β, ⟨h⟩⟩ := h
  let e := Functor.mapHomologicalComplexCompIso ε (ComplexShape.up ℤ)
  have hnat {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) ≫ e.hom.app L =
        e.hom.app K ≫ (Ψ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ :=
    e.hom.naturality φ
  refine ⟨e.inv.app E ≫ (T.mapHomologicalComplex (ComplexShape.up ℤ)).map β ≫ e.hom.app G,
    ⟨(Homotopy.ofEq ?_).trans ((((T.mapHomotopy h).compRight (e.hom.app F)).compLeft
      (e.inv.app E)).trans (Homotopy.ofEq ?_))⟩⟩
  · rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, hnat]
  · rw [hnat, Iso.inv_hom_id_app_assoc]

end CochainComplex

namespace AlgebraicGeometry.RingedSpace

universe u

variable {X : RingedSpace.{u, u}}

/-- Let `p : G ⟶ F` be an epimorphism of `O_X`-modules and let `E` be a direct summand of a finite
free `O_X`-module. Then every point of an open `W` has an open neighbourhood in `W` over which a
given morphism `γ : E|_W ⟶ F|_W` lifts through `p`. -/
@[stacks 08C6]
theorem exists_local_lift_over_of_isDirectSummandOfFiniteFree
    {E F G : OXMod.{u, u} X} (p : G ⟶ F) [Epi p] (hE : IsDirectSummandOfFiniteFree E)
    (W : Opens X.carrier) (γ : E.over W ⟶ F.over W) {x : X.carrier} (hx : x ∈ W) :
    ∃ W' : Opens X.carrier, ∃ hW' : W' ≤ W, x ∈ W' ∧
      ∃ l : E.over W' ⟶ G.over W', l ≫ (overFunctor (structureSheafOfRings X) W').map p =
        overRestrict (homOfLE hW') γ := by
  obtain ⟨n, ⟨ρ⟩⟩ := exists_retract_free_of_isDirectSummandOfFiniteFree hE W
  have : Epi ((overFunctor.{u} (structureSheafOfRings X) W).map p) := inferInstance
  obtain ⟨S, hS, hlift⟩ := DCAG.StrictlyPerfect.LocalLiftingOverSlice.exists_local_lift γ
    ((overFunctor.{u} (structureSheafOfRings X) W).map p) ρ
  obtain ⟨W', g, hg, hxW'⟩ := hS x hx
  obtain ⟨l, hl⟩ := hlift g hg
  let e := overFunctorMap.{u} (structureSheafOfRings X) g
  refine ⟨W', leOfHom g, hxW', e.inv.app E ≫ l ≫ e.hom.app G, ?_⟩
  have hp : e.hom.app G ≫ (overFunctor (structureSheafOfRings X) W').map p =
      (overMap.{u} (structureSheafOfRings X) g).map
        ((overFunctor (structureSheafOfRings X) W).map p) ≫ e.hom.app F :=
    (e.hom.naturality p).symm
  change _ = e.inv.app E ≫ (overMap.{u} (structureSheafOfRings X) g).map γ ≫ e.hom.app F
  rw [Category.assoc, Category.assoc, hp, reassoc_of% hl]

variable {E F G : CochainComplex (OXMod.{u, u} X) ℤ} (α : E ⟶ F) (f : G ⟶ F) (a : ℤ)
  (hE : IsStrictlyPerfect E) (hEa : ∀ j : ℤ, j < a → IsZero (E.X j))
  (hf_gt : ∀ j : ℤ, a < j → IsIso (HomologicalComplex.homologyMap f j))
  (hf_a : Epi (HomologicalComplex.homologyMap f a))

include hE hEa hf_gt hf_a

/-- Let `α : E ⟶ F` be a morphism of complexes of `O_X`-modules with `E` strictly perfect and
`Eʲ = 0` for `j < a`, and let `f : G ⟶ F` be a morphism which is an isomorphism on cohomology in
degrees above `a` and an epimorphism in degree `a`. Then every point of `X` has an open
neighbourhood on which `α` lifts through `f` up to homotopy. -/
@[stacks 08C8, sga "6 I 4.2" "ringed space case"]
theorem exists_local_lift_homotopy (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ β : ((overFunctor (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj E ⟶
          ((overFunctor (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj G,
        Nonempty (Homotopy
          (β ≫ ((overFunctor (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).map f)
          (((overFunctor (structureSheafOfRings X) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).map α)) := by
  let := HasDerivedCategory.standard (OXMod.{u, u} X)
  obtain ⟨U, hx, h⟩ := exists_local_homotopy_zero_of_isZero_homology
    (α ≫ CochainComplex.mappingCone.inr f) a hE hEa
    (CochainComplex.isZero_homology_mappingCone_of_approximation f a hf_gt hf_a) x
  exact ⟨U, hx, CochainComplex.exists_lift_homotopy_of_homotopy_comp_inr _ α f h⟩

/-- The lift of `AlgebraicGeometry.RingedSpace.exists_local_lift_homotopy`, as a morphism of
complexes of modules on the open subspace `U`. -/
theorem exists_local_lift_homotopy_restrictModules (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ β : restrictComplex E U ⟶ restrictComplex G U,
        Nonempty (Homotopy
          (β ≫ ((restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          (((restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ)).map α)) := by
  obtain ⟨U, hx, h⟩ := exists_local_lift_homotopy α f a hE hEa hf_gt hf_a x
  exact ⟨U, hx, CochainComplex.exists_homotopy_lift_of_comp_natIso _ _ _
    (restrictModulesIsoOverComp X U) α f h⟩

end AlgebraicGeometry.RingedSpace

end
