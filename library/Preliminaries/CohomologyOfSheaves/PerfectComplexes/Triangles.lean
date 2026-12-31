/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/Triangles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.MappingCone

/-!
# Perfect objects and distinguished triangles

If two of the three objects of a distinguished triangle in the derived category of modules on a
ringed space are perfect, then so is the third.

## Main definitions

* `DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryIsoOfNatIso`,
  `DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso`: isomorphisms and composites
  of exact functors on derived categories.

## Main results

* `DCAG.Cohomology.PerfectComplexTriangles.exists_mappingCone_iso_obj₃`: the third object of a
  distinguished triangle is the mapping cone of a map of complexes.
* `DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₁_of_distinguished`,
  `DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished`,
  `DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₃_of_distinguished`: the statement for each
  of the three objects.

## References

* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace.PseudoCoherence

universe u

/-- The restriction to an open subspace preserves finite limits. -/
instance instPreservesFiniteLimitsRestrictModules (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteLimits (restrictModules.{u, u, u} X U) :=
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits X U

/-- The restriction to an open subspace preserves finite colimits. -/
instance instPreservesFiniteColimitsRestrictModules (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteColimits (restrictModules.{u, u, u} X U) :=
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits X U

end AlgebraicGeometry.RingedSpace.PseudoCoherence

namespace DCAG.Cohomology.PerfectComplexTriangles

universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃

/-! ### Exact functors and derived categories -/

section Abstract

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- Isomorphic exact functors induce isomorphic functors on derived categories. -/
def mapDerivedCategoryIsoOfNatIso [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ _ _ _
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)) DerivedCategory.Q ≪≫
      G.mapDerivedCategoryFactors.symm)

/-- The functor on derived categories induced by a composite of exact functors is the composite of
the induced functors. -/
def mapDerivedCategoryCompIso [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    [HasDerivedCategory.{w₃} E] (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ _ _ _
    ((F ⋙ G).mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _)

/-- Let `E₁` and `E₂` represent the first two objects of a distinguished triangle of `D(C)`. The
third object is represented by the mapping cone of a map `γ : E₁ ⟶ G` to a complex `G` with a
quasi-isomorphism `E₂ ⟶ G`. -/
theorem exists_mappingCone_iso_obj₃ [HasDerivedCategory.{w₁} C]
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distinguishedTriangles)
    {E₁ E₂ : CochainComplex C ℤ} (e₁ : DerivedCategory.Q.obj E₁ ≅ T.obj₁)
    (e₂ : DerivedCategory.Q.obj E₂ ≅ T.obj₂) :
    ∃ (G : CochainComplex C ℤ) (γ : E₁ ⟶ G) (s : E₂ ⟶ G), QuasiIso s ∧
      Nonempty (DerivedCategory.Q.obj (CochainComplex.mappingCone γ) ≅ T.obj₃) := by
  obtain ⟨G, γ, s, hs, hfac⟩ := DerivedCategory.left_fac (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
  have hsq : e₁.hom ≫ T.mor₁ =
      DerivedCategory.Q.map γ ≫ ((asIso (DerivedCategory.Q.map s)).symm ≪≫ e₂).hom := by
    rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, ← Category.assoc, ← hfac]
    simp
  obtain ⟨e, -⟩ := exists_iso_of_arrow_iso
    (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle γ)) T
    (DerivedCategory.mappingCone_triangle_distinguished γ) hT
    (Arrow.isoMk e₁ ((asIso (DerivedCategory.Q.map s)).symm ≪≫ e₂) hsq)
  exact ⟨G, γ, s, (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := s)).1 hs,
    ⟨Triangle.π₃.mapIso e⟩⟩

end Abstract

/-! ### Perfectness is local, and two-out-of-three in distinguished triangles -/

section Ringed

universe u d d'

variable {X : RingedSpace.{u, u}}

/-- A shift of a strictly perfect complex is strictly perfect. -/
theorem isStrictlyPerfect_shift {P : CochainComplex (OXMod.{u} X) ℤ}
    (hP : IsStrictlyPerfect P) (n : ℤ) : IsStrictlyPerfect (P⟦n⟧) :=
  ⟨hP.bounded.preimage (add_left_injective n).injOn, fun i ↦ hP.directSummand (i + n)⟩

open AlgebraicGeometry.RingedSpace.PseudoCoherence in
/-- A shift of a perfect object is perfect. -/
theorem isPerfect_shift [HasDerivedCategory.{d} (OXMod.{u} X)]
    {K : DerivedCategory (OXMod.{u} X)} (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect K)
    (n : ℤ) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (K⟦n⟧) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hK
  refine ⟨E⟦n⟧, ?_, ⟨(DerivedCategory.Q.commShiftIso n).app E ≪≫
    (shiftFunctor _ n).mapIso e⟩⟩
  obtain ⟨I, U, hcover, hU⟩ := (DCAG.Cohomology.PerfectComplexes.isPerfectComplex_iff E).mp hE
  refine (DCAG.Cohomology.PerfectComplexes.isPerfectComplex_iff _).mpr ⟨I, U, hcover, fun i ↦ ?_⟩
  obtain ⟨P, hP, f, hf⟩ := hU i
  let F := (RingedSpace.restrictModules.{u, u, u} X (U i)).mapHomologicalComplex (ComplexShape.up ℤ)
  refine ⟨P⟦n⟧, isStrictlyPerfect_shift hP n, f⟦n⟧' ≫ ((F.commShiftIso n).app E).inv, ?_⟩
  infer_instance

/-- An object isomorphic to a perfect object is perfect. -/
theorem isPerfect_of_iso [HasDerivedCategory.{d} (OXMod.{u} X)]
    {K L : DerivedCategory (OXMod.{u} X)} (e : K ≅ L)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect L := by
  obtain ⟨E, hE, ⟨i⟩⟩ := hK
  exact ⟨E, hE, ⟨i ≪≫ e⟩⟩

/-- The third object of a distinguished triangle is perfect if the first two are. -/
@[stacks 08CR "third object"]
theorem isPerfect_obj₃_of_distinguished [HasDerivedCategory.{d} (OXMod.{u} X)]
    (T : Triangle (DerivedCategory (OXMod.{u} X))) (hT : T ∈ distinguishedTriangles)
    (h₁ : DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₁)
    (h₂ : DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₂) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₃ := by
  obtain ⟨E₁, hE₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨E₂, hE₂, ⟨e₂⟩⟩ := h₂
  obtain ⟨G, γ, s, hs, ⟨e⟩⟩ := exists_mappingCone_iso_obj₃ T hT e₁ e₂
  exact ⟨CochainComplex.mappingCone γ,
    AlgebraicGeometry.RingedSpace.isPerfectComplex_mappingCone γ hE₁
      (AlgebraicGeometry.RingedSpace.IsPerfectComplex.of_quasiIso hE₂ s hs), ⟨e⟩⟩

/-- The second object of a distinguished triangle is perfect if the first and the third are. -/
@[stacks 08CR "second object"]
theorem isPerfect_obj₂_of_distinguished [HasDerivedCategory.{d} (OXMod.{u} X)]
    (T : Triangle (DerivedCategory (OXMod.{u} X))) (hT : T ∈ distinguishedTriangles)
    (h₁ : DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₁)
    (h₃ : DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₃) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₂ :=
  isPerfect_obj₃_of_distinguished T.invRotate (inv_rot_of_distTriang T hT)
    (isPerfect_shift h₃ (-1)) h₁

/-- The first object of a distinguished triangle is perfect if the last two are. -/
@[stacks 08CR "first object"]
theorem isPerfect_obj₁_of_distinguished [HasDerivedCategory.{d} (OXMod.{u} X)]
    (T : Triangle (DerivedCategory (OXMod.{u} X))) (hT : T ∈ distinguishedTriangles)
    (h₂ : DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₂)
    (h₃ : DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₃) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect T.obj₁ :=
  isPerfect_of_iso (shiftShiftNeg T.obj₁ (1 : ℤ))
    (isPerfect_shift (isPerfect_obj₃_of_distinguished T.rotate (rot_of_distTriang T hT) h₂ h₃)
      (-1))

end Ringed

end DCAG.Cohomology.PerfectComplexTriangles

end
