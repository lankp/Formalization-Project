/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeComparison.lean,
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/DerivedPullbackTopDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom

/-!
# The top cohomology of a derived pullback

For a morphism `f` of ringed spaces and a complex `P` of modules with zero terms above `d`, the
comparison `Lf^* P ⟶ f^* P` is an isomorphism on cohomology in degree `d`.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology`: `τ^{≥d} K` is `H^d(K)` in
  degree `d` if `K` has no cohomology above `d`.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedToOrdinaryPullbackSingle`: the comparison for a
  module in degree `d`.

## Main results

* `DCAG.TopDegreeComparison.isIso_homologyMap_map_truncGEπ_app`: a right t-exact functor carries the
  truncation `K ⟶ τ^{≥d} K` to an isomorphism on cohomology in degree `d`.
-/

@[expose] public noncomputable section

universe v v' u u' w w'

section

open CategoryTheory Category Limits Pretriangulated Triangulated

namespace DCAG.TopDegreeComparison

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

/-- If the first term of a distinguished triangle has no cohomology in degrees `d` and `d + 1`, the
second map is an isomorphism on cohomology in degree `d`. -/
theorem isIso_homologyMap_mor₂
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (d : ℤ)
    (h₀ : IsZero ((homologyFunctor C d).obj T.obj₁))
    (h₁ : IsZero ((homologyFunctor C (d + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor C d).map T.mor₂) := by
  have : Mono ((homologyFunctor C d).map T.mor₂) := by
    rw [HomologySequence.mono_homologyMap_mor₂_iff T hT d]
    exact h₀.eq_of_src _ _
  have : Epi ((homologyFunctor C d).map T.mor₂) := by
    rw [HomologySequence.epi_homologyMap_mor₂_iff T hT d (d + 1) rfl]
    exact h₁.eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

/-- If a triangulated functor `L` of derived categories is right t-exact, then `K ⟶ τ^{≥d} K`
induces an isomorphism on the cohomology in degree `d` of the images under `L`. -/
theorem isIso_homologyMap_map_truncGEπ_app
    (L : DerivedCategory C ⥤ DerivedCategory D) [L.CommShift ℤ] [L.IsTriangulated]
    (hL : ∀ (X : DerivedCategory C) (n : ℤ), X.IsLE n → (L.obj X).IsLE n)
    (K : DerivedCategory C) (d i : ℤ) (hi : d ≤ i) :
    IsIso ((homologyFunctor D i).map (L.map ((TStructure.t.truncGEπ d).app K))) := by
  have hL1 : (L.obj ((TStructure.t.truncLT d).obj K)).IsLE (d - 1) :=
    hL _ (d - 1) inferInstance
  exact isIso_homologyMap_mor₂
    (L.mapTriangle.obj ((TStructure.t.triangleLTGE d).obj K))
    (L.map_distinguished _ (TStructure.t.triangleLTGE_distinguished d K)) i
    (isZero_of_isLE (hX := hL1) _ (d - 1) i (by lia))
    (isZero_of_isLE (hX := hL1) _ (d - 1) (i + 1) (by lia))

end DCAG.TopDegreeComparison

end

section

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

section Truncation

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- For `K` with no cohomology above `d`, the truncation `τ^{≥d} K` is `H^d(K)` placed in degree
`d`. -/
@[sga "4 XVIII 2.14.2" "more general"]
def truncGEIsoSingleHomology (K : DerivedCategory C) (d : ℤ)
    (hK : TStructure.t.IsLE K d) :
    (TStructure.t.truncGE d).obj K ≅ (singleFunctor C d).obj ((homologyFunctor C d).obj K) :=
  have : IsIso ((TStructure.t.truncLTι (d + 1)).app K) :=
    (TStructure.t.isLE_iff_isIso_truncLTι_app d (d + 1) rfl K).1 hK
  ((TStructure.t.truncGE d).mapIso
      (asIso ((TStructure.t.truncLTι (d + 1)).app K))).symm ≪≫
    (truncGELTIsoHomologyFunctorCompSingleFunctor d).app K

end Truncation

section RightExact

variable {A : Type*} [Category A] [Abelian A] {B : Type*} [Category B] [Abelian B]

/-- A functor preserving finite colimits commutes with opcycles. -/
def mapOpcyclesIso (G : A ⥤ B) [G.Additive] [PreservesFiniteColimits G]
    (K : CochainComplex A ℤ) (i j : ℤ) (hij : (ComplexShape.up ℤ).prev j = i) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).opcycles j ≅ G.obj (K.opcycles j) :=
  IsColimit.coconePointUniqueUpToIso
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).opcyclesIsCokernel i j hij)
    (isColimitCoforkMapOfIsColimit' G (K.d_pOpcycles i j) (K.opcyclesIsCokernel i j hij))

/-- An additive functor carries a complex with zero terms above `d` to one. -/
private theorem isStrictlyLE_map_obj (G : A ⥤ B) [G.Additive] (K : CochainComplex A ℤ) (d : ℤ)
    (hK : K.IsStrictlyLE d) :
    CochainComplex.IsStrictlyLE ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) d := by
  have := hK
  rw [CochainComplex.isStrictlyLE_iff]
  exact fun i hi ↦ Functor.map_isZero _ (K.isZero_of_isStrictlyLE d i hi)

/-- For a complex with zero terms above `d`, `homologyι` in degree `d` is invertible. -/
private theorem isIso_homologyι_of_isStrictlyLE (K : CochainComplex B ℤ) (d : ℤ)
    (hK : K.IsStrictlyLE d) : IsIso (K.homologyι d) := by
  have := hK
  exact K.isIso_homologyι d (d + 1) (by simp)
    ((K.isZero_of_isStrictlyLE d (d + 1) (by lia)).eq_of_tgt _ _)

variable (G : A ⥤ B) [G.Additive] [PreservesFiniteColimits G]

/-- `mapOpcyclesIso` is compatible with the projections to the opcycles. -/
theorem pOpcycles_comp_mapOpcyclesIso_hom (K : CochainComplex A ℤ) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).prev j = i) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).pOpcycles j ≫
        (mapOpcyclesIso G K i j hij).hom = G.map (K.pOpcycles j) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).opcyclesIsCokernel i j hij)
    (isColimitCoforkMapOfIsColimit' G (K.d_pOpcycles i j) (K.opcyclesIsCokernel i j hij))
    WalkingParallelPair.one
  simpa [mapOpcyclesIso, Cofork.π] using h

/-- `mapOpcyclesIso` is natural in the complex. -/
theorem mapOpcyclesIso_hom_naturality {K L : CochainComplex A ℤ} (φ : K ⟶ L) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).prev j = i) :
    HomologicalComplex.opcyclesMap ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) j ≫
        (mapOpcyclesIso G L i j hij).hom =
      (mapOpcyclesIso G K i j hij).hom ≫ G.map (HomologicalComplex.opcyclesMap φ j) := by
  rw [← cancel_epi (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).pOpcycles j)]
  rw [HomologicalComplex.p_opcyclesMap_assoc, pOpcycles_comp_mapOpcyclesIso_hom,
    ← Category.assoc, pOpcycles_comp_mapOpcyclesIso_hom, ← G.map_comp,
    HomologicalComplex.p_opcyclesMap]
  simp

/-- For complexes with zero terms above `d`, a morphism is an isomorphism on opcycles in degree `d`
if it is one on homology in degree `d`. -/
theorem isIso_opcyclesMap_of_isStrictlyLE {K L : CochainComplex A ℤ} (φ : K ⟶ L) (d : ℤ)
    (hK : K.IsStrictlyLE d) (hL : L.IsStrictlyLE d)
    (h : IsIso (HomologicalComplex.homologyMap φ d)) :
    IsIso (HomologicalComplex.opcyclesMap φ d) := by
  have := isIso_homologyι_of_isStrictlyLE K d hK
  have := isIso_homologyι_of_isStrictlyLE L d hL
  have : IsIso (K.homologyι d ≫ HomologicalComplex.opcyclesMap φ d) := by
    rw [← HomologicalComplex.homologyι_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (K.homologyι d) _

/-- A right exact additive functor preserves isomorphisms on homology in degree `d` between
complexes with zero terms above `d`. -/
theorem isIso_homologyMap_map_of_isStrictlyLE {K L : CochainComplex A ℤ} (φ : K ⟶ L) (d : ℤ)
    (hK : K.IsStrictlyLE d) (hL : L.IsStrictlyLE d)
    (h : IsIso (HomologicalComplex.homologyMap φ d)) :
    IsIso (HomologicalComplex.homologyMap
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) d) := by
  have := isIso_homologyι_of_isStrictlyLE _ d (isStrictlyLE_map_obj G K d hK)
  have h3 := isIso_opcyclesMap_of_isStrictlyLE φ d hK hL h
  have h4 : IsIso (HomologicalComplex.opcyclesMap
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) d) := by
    have key : HomologicalComplex.opcyclesMap
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) d =
        (mapOpcyclesIso G K (d - 1) d (by simp)).hom ≫
          G.map (HomologicalComplex.opcyclesMap φ d) ≫
            (mapOpcyclesIso G L (d - 1) d (by simp)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact mapOpcyclesIso_hom_naturality G φ (d - 1) d (by simp)
    rw [key]
    infer_instance
  have := isIso_homologyι_of_isStrictlyLE _ d (isStrictlyLE_map_obj G L d hL)
  have key : HomologicalComplex.homologyMap
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) d =
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyι d ≫
        HomologicalComplex.opcyclesMap
            ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) d ≫
          inv (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homologyι d) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact HomologicalComplex.homologyι_naturality _ _
  rw [key]
  infer_instance

end RightExact

section DerivedGeneric

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- A morphism of complexes that is an isomorphism on homology in degree `d` is one on `H^d` in the
derived category. -/
theorem isIso_homologyFunctor_map_Q_map_of_isIso_homologyMap {K L : CochainComplex C ℤ}
    (ψ : K ⟶ L) (d : ℤ) (h : IsIso (HomologicalComplex.homologyMap ψ d)) :
    IsIso ((homologyFunctor C d).map (Q.map ψ)) := by
  have h1 : IsIso ((homologyFunctorFactors C d).hom.app K) :=
    ((homologyFunctorFactors C d).app K).isIso_hom
  have h2 : IsIso ((homologyFunctorFactors C d).hom.app L) :=
    ((homologyFunctorFactors C d).app L).isIso_hom
  have h3 : IsIso ((homologyFunctor C d).map (Q.map ψ) ≫
      (homologyFunctorFactors C d).hom.app L) := by
    rw [homologyFunctorFactors_hom_naturality ψ d]
    exact (asIso ((homologyFunctorFactors C d).hom.app K) ≪≫ @asIso _ _ _ _ _ h).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((homologyFunctorFactors C d).hom.app L)

/-- `isIso_homologyFunctor_map_Q_map_of_isIso_homologyMap` through the homotopy category. -/
theorem isIso_homologyFunctor_map_Qh_map_quotient_map_of_isIso_homologyMap
    {K L : CochainComplex C ℤ} (ψ : K ⟶ L) (d : ℤ)
    (h : IsIso (HomologicalComplex.homologyMap ψ d)) :
    IsIso ((homologyFunctor C d).map
      (Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map ψ))) := by
  have h0 := isIso_homologyFunctor_map_Q_map_of_isIso_homologyMap ψ d h
  have h1 : IsIso ((quotientCompQhIso C).hom.app K) :=
    ((quotientCompQhIso C).app K).isIso_hom
  have h2 : IsIso ((quotientCompQhIso C).hom.app L) :=
    ((quotientCompQhIso C).app L).isIso_hom
  have h3 : IsIso ((homologyFunctor C d).map
      (Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map ψ) ≫
        (quotientCompQhIso C).hom.app L)) := by
    rw [quotientCompQhIso_hom_naturality ψ, Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at h3
  exact IsIso.of_isIso_comp_right _
    ((homologyFunctor C d).map ((quotientCompQhIso C).hom.app L))

/-- `Qh` inverts the class of a quasi-isomorphism. -/
theorem isIso_Qh_map_quotient_map {K L : CochainComplex C ℤ} (ψ : K ⟶ L) (h : QuasiIso ψ) :
    IsIso (Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map ψ)) :=
  have := h
  inferInstance

/-- `H^d` of a module placed in degree `d` is the module. -/
def homologySingleIso (N : C) (d : ℤ) :
    (homologyFunctor C d).obj ((singleFunctor C d).obj N) ≅ N :=
  (homologyFunctorFactors C d).app ((CochainComplex.singleFunctor C d).obj N) ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ _ _

end DerivedGeneric

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **A K-flat resolution with the same cohomological bound.** Stacks 05T7
(`CochainComplex.exists_quasiIso_prop`) applied to the flat modules, with Stacks 06YS'
consequence that a bounded-above complex of flat modules is K-flat.

Stated at the `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules` spelling, which is
where the `[IsStrictlyLE]` instance binder of 05T7 is synthesizable; consumers at the
`SheafOfModules.{u} (structureSheafRing _)` spelling cross it in argument position. -/
theorem exists_kFlat_isStrictlyLE_resolution
    (P : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) (d : ℤ)
      (hP : P.IsStrictlyLE d) :
    ∃ (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) (s : F ⟶
      P),
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y F ∧ F.IsStrictlyLE d ∧ QuasiIso s
        := by
  have := hP
  obtain ⟨F, s, -, hs, hFflat, hFLE⟩ := (CochainComplex.exists_quasiIso_prop
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.flatProperty Y)
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.exists_flat_epi Y) d).1 P
  exact ⟨F, s, AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_of_boundedAbove_of_flat Y F
    ⟨d, hFLE⟩ hFflat, hFLE, hs⟩

private theorem isIso_homologyFunctor_map_derivedPullbackComparison_app_aux {X Y : RingedSpace}
    {f : X ⟶ Y} {P : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ} {d : ℤ}
    {F : CochainComplex (Modules Y) ℤ} {s : F ⟶ P} [hcompF : IsIso
      ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
        ((HomotopyCategory.quotient (SheafOfModules (structureSheafRing Y))
              (ComplexShape.up ℤ)).obj
          F))] [hψ : IsIso ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f).map
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ)).map s)))]
    [IsIso ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DerivedCategory.Qh ⋙ DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      f).map
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ)).map s)))]
    (nat : (Qh ⋙ Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          ((HomotopyCategory.quotient (SheafOfModules (structureSheafRing Y))
                (ComplexShape.up ℤ)).map
            s) ≫
        (Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
          ((HomotopyCategory.quotient (SheafOfModules (structureSheafRing Y))
                (ComplexShape.up ℤ)).obj
            P) =
      (Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
          ((HomotopyCategory.quotient (SheafOfModules (structureSheafRing Y))
                (ComplexShape.up ℤ)).obj
            F) ≫
        (Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f).map
          ((HomotopyCategory.quotient (SheafOfModules (structureSheafRing Y))
                (ComplexShape.up ℤ)).map
            s)) :
    IsIso
      ((homologyFunctor (SheafOfModules (structureSheafRing X)) d).map
        ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
          ((HomotopyCategory.quotient (SheafOfModules (structureSheafRing Y))
                (ComplexShape.up ℤ)).obj
            P))) := by
  have hRHS : IsIso ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
          ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
            (ComplexShape.up ℤ)).obj F) ≫
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f).map
          ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
            (ComplexShape.up ℤ)).map s))) := by
    rw [Functor.map_comp]
    exact (@asIso _ _ _ _ _
        (((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).mapIso
          (@asIso _ _ _ _ _ hcompF)).isIso_hom) ≪≫ @asIso _ _ _ _ _ hψ).isIso_hom
  rw [← nat, Functor.map_comp] at hRHS
  exact IsIso.of_isIso_comp_left
    ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DerivedCategory.Qh ⋙ DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        f).map
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ)).map s))) _

/-- **The comparison `Lf^*(Q P) ⟶ Q(f^* P)` is invertible on degree-`d` cohomology for every
complex `P` with zero terms above `d`.**
`DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat` gives this
for `P` K-flat; the point here is that no flatness is needed once one looks only at the top
cohomology, and that is what makes the single complex reachable.

Take a quasi-isomorphism `s : F ⟶ P` with `F` K-flat and again zero above `d`. The naturality
square of `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison` at the
  class of `s` has an isomorphism for its
left-hand vertical (`Qh` inverts `s`) and for its top edge (`F` is K-flat), so the claim for `P`
becomes the claim that `H^d(f^* s)` is an isomorphism — and it is, because `f^*` preserves the
cokernel of the last differential of a complex with zero terms above `d`. -/
theorem isIso_homologyFunctor_map_derivedPullbackComparison_app
    (P : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) (d : ℤ)
    (hP : P.IsStrictlyLE d) :
    IsIso ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ)).obj P))) := by
  obtain ⟨F, s, hF, hFLE, hs⟩ := exists_kFlat_isStrictlyLE_resolution P d hP
  have hcompF :=
    DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat f F hF
  have hmap : IsIso (HomologicalComplex.homologyMap
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map s) d) := by
    have := RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback f
    exact isIso_homologyMap_map_of_isStrictlyLE (modulePullback f) s d hFLE hP
      ((quasiIsoAt_iff_isIso_homologyMap s d).1 (hs.quasiIsoAt d))
  have hψ : IsIso ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f).map
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ)).map s))) :=
    isIso_homologyFunctor_map_Qh_map_quotient_map_of_isIso_homologyMap
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map s) d hmap
  have hQs := isIso_Qh_map_quotient_map s hs
  have hLs : IsIso ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DerivedCategory.Qh ⋙ DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        f).map
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ)).map s))) :=
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ⋙
      homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).mapIso
        (@asIso _ _ _ _ _ hQs)).isIso_hom
  have nat := (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
    f).naturality
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)).map s)
  exact isIso_homologyFunctor_map_derivedPullbackComparison_app_aux nat

/-- The canonical map `Lf^*(M[-d]) ⟶ (f^* M)[-d]`. -/
def derivedToOrdinaryPullbackSingle (M : SheafOfModules.{u} (structureSheafRing Y)) (d : ℤ) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
        ((singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).obj M) ⟶
      (singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d).obj
        ((modulePullback f).obj M) :=
  (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
      ((singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing Y)) d).hom.app M) ≫
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
      ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).obj M) ≫
    DerivedCategory.Qh.map
      ((Functor.mapHomotopyCategorySingleFunctor (modulePullback f) d).hom.app M) ≫
    (singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing X)) d).inv.app
      ((modulePullback f).obj M)

/-- **The canonical map `H^d(Lf^*(M[-d])) ⟶ f^* M`**: `derivedToOrdinaryPullbackSingle` on
degree-`d` cohomology, followed by `homologySingleIso`. -/
def homologyDerivedPullbackSingleMap
    (M : SheafOfModules.{u} (structureSheafRing Y)) (d : ℤ) :
    (homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
          ((singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).obj M)) ⟶
      (modulePullback f).obj M :=
  (homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      (derivedToOrdinaryPullbackSingle f M d) ≫
    (homologySingleIso ((modulePullback f).obj M) d).hom

/-- **`H^d(Lf^*(M[-d])) = f^* M`**, the identification [Stacks, Tag 0EX3] uses silently when it
writes `H^d(Lh^* Rf'_* F') = h^* R^d f'_* F'`.

Three of the four factors of `derivedToOrdinaryPullbackSingle` are components of natural
isomorphisms; the fourth is the derived-pullback comparison at the single complex, which
`isIso_homologyFunctor_map_derivedPullbackComparison_app` inverts on degree-`d` cohomology because
the single complex has zero terms above `d`. -/
theorem isIso_homologyDerivedPullbackSingleMap
    (M : SheafOfModules.{u} (structureSheafRing Y)) (d : ℤ) :
    IsIso (homologyDerivedPullbackSingleMap f M d) := by
  have hcomp : IsIso ((homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f).app
        ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).obj M))) :=
    isIso_homologyFunctor_map_derivedPullbackComparison_app f
      ((CochainComplex.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).obj M) d
      inferInstance
  rw [homologyDerivedPullbackSingleMap, derivedToOrdinaryPullbackSingle,
    Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- **`H^d(Lf^*(M[-d])) ≅ f^* M`**, the canonical map
`homologyDerivedPullbackSingleMap` made an isomorphism. -/
def homologyDerivedPullbackSingleIso (M : SheafOfModules.{u} (structureSheafRing Y)) (d : ℤ) :
    (homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) d).obj
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
          ((singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).obj M)) ≅
      (modulePullback f).obj M :=
  @asIso _ _ _ _ _ (isIso_homologyDerivedPullbackSingleMap f M d)

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end
