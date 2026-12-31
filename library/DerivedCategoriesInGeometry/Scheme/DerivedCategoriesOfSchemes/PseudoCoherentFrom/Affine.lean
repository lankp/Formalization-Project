/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentFrom/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence on an affine scheme

Let `A` be a commutative ring and `M` a complex of `A`-modules. Then `M` is `m`-pseudo-coherent if
and only if the associated complex on `Spec A` is. For the converse, by induction on the range of
the cohomology of `M`, the top cohomology module is finite because the associated sheaf is of finite
type.

## Main definitions

* `CategoryTheory.mapDerivedCategoryHom`

## Main results

* `AlgebraicGeometry.RingedSpace.exists_isZero_homology_of_isPseudoCoherentFrom`
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_tilde_iff`
* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_tilde_iff`

## References

* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  TopologicalSpace
open StrictlyPerfect
open DCAG.PseudoCoherence

attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

universe v v' u u' d d'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{d} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{d'} D]

/-- The image under an exact functor of a morphism of the derived category, as a morphism between
the images of the complexes. -/
def mapDerivedCategoryHom (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {P M : CochainComplex C ℤ}
    (α : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj M) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) :=
  F.mapDerivedCategoryFactors.inv.app P ≫ F.mapDerivedCategory.map α ≫
    F.mapDerivedCategoryFactors.hom.app M

/-- If a morphism of the derived category is an isomorphism on `Hⁱ`, then so is its image under an
exact functor. -/
theorem isIso_homologyMap_mapDerivedCategoryHom (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P M : CochainComplex C ℤ}
    (α : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj M) (i : ℤ)
    (hα : IsIso ((DerivedCategory.homologyFunctor C i).map α)) :
    IsIso ((DerivedCategory.homologyFunctor D i).map (mapDerivedCategoryHom F α)) := by
  have hmap : IsIso ((DerivedCategory.homologyFunctor D i).map
      (F.mapDerivedCategory.map α)) :=
    (NatIso.isIso_map_iff
      (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F i) α).mpr
      (Functor.map_isIso F _)
  rw [mapDerivedCategoryHom, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- If a morphism of the derived category is an epimorphism on `Hⁱ`, then so is its image under an
exact functor. -/
theorem epi_homologyMap_mapDerivedCategoryHom (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P M : CochainComplex C ℤ}
    (α : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj M) (i : ℤ)
    (hα : Epi ((DerivedCategory.homologyFunctor C i).map α)) :
    Epi ((DerivedCategory.homologyFunctor D i).map (mapDerivedCategoryHom F α)) := by
  have hmap : Epi ((DerivedCategory.homologyFunctor D i).map
      (F.mapDerivedCategory.map α)) :=
    (NatIso.epi_map_iff
      (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F i) α).mpr
      (preserves_epi_of_preservesColimit F _)
  rw [mapDerivedCategoryHom, Functor.map_comp, Functor.map_comp]
  infer_instance

end CategoryTheory

namespace AlgebraicGeometry.RingedSpace

universe u d

/-! ### The functor `M ↦ M̃` -/

section Tilde

variable (A : Type u) [CommRing A]

/-- The functor `M ↦ M̃` is additive. -/
instance tilde_functor_additive :
    (tilde.functor (CommRingCat.of A) :
      ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace).Additive :=
  ⟨fun {_ _} f g ↦ tilde.map_add f g⟩

/-- The functor `M ↦ M̃` preserves zero morphisms. -/
instance tilde_functor_preservesZeroMorphisms :
    (tilde.functor (CommRingCat.of A) :
      ModuleCat.{u} A ⥤
        OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ tilde.map_zero (R := CommRingCat.of A)⟩

/-- The functor `M ↦ M̃` preserves finite limits. -/
instance tilde_functor_preservesFiniteLimits :
    PreservesFiniteLimits (tilde.functor (CommRingCat.of A) :
      ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace) :=
  AlgebraicGeometry.tilde.preservesFiniteLimits (CommRingCat.of A)

/-- The functor `M ↦ M̃` is a left adjoint. -/
instance tilde_functor_isLeftAdjoint :
    (tilde.functor (CommRingCat.of A) :
      ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace).IsLeftAdjoint :=
  tilde.adjunction.isLeftAdjoint

end Tilde

/-- A finite free module is isomorphic to `A^n`. -/
private theorem exists_nonempty_iso_finsupp {A : Type u} [CommRing A] (M : ModuleCat.{u} A)
    [Module.Finite A M] [Module.Free A M] :
    ∃ n : ℕ, Nonempty (M ≅ ModuleCat.of A (ULift.{u} (Fin n) →₀ A)) := by
  by_cases hA : Nontrivial A
  · let b := Module.Free.chooseBasis A M
    have : Finite (Module.Free.ChooseBasisIndex A M) := Module.Finite.finite_basis b
    let : Fintype (Module.Free.ChooseBasisIndex A M) := Fintype.ofFinite _
    exact ⟨Fintype.card (Module.Free.ChooseBasisIndex A M),
      ⟨(b.repr.trans (Finsupp.domLCongr
        ((Fintype.equivFin _).trans Equiv.ulift.symm))).toModuleIso⟩⟩
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    have : Subsingleton M := Module.subsingleton A M
    exact ⟨0, ⟨{
      hom := ModuleCat.ofHom (0 : M →ₗ[A] (ULift.{u} (Fin 0) →₀ A))
      inv := ModuleCat.ofHom (0 : (ULift.{u} (Fin 0) →₀ A) →ₗ[A] M)
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _) }⟩⟩

/-- The module on `Spec A` associated with a finite free `A`-module is a direct summand of a finite
free one. -/
public theorem isDirectSummandOfFiniteFree_tilde_of_finite_free {A : Type u} [CommRing A]
    (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Free A M] :
    IsDirectSummandOfFiniteFree
      ((tilde.functor (CommRingCat.of A) :
        ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace).obj M) := by
  let F : ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    tilde.functor (CommRingCat.of A)
  obtain ⟨n, ⟨eM⟩⟩ := exists_nonempty_iso_finsupp M
  let U₀ : ULift.{u} (Fin n) → OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    fun _ ↦ structureModule (Spec (CommRingCat.of A)).toRingedSpace
  let V₀ : Fin n → OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    fun _ ↦ structureModule (Spec (CommRingCat.of A)).toRingedSpace
  let eFree : SheafOfModules.free.{u} (ULift.{u} (Fin n)) ≅
      finiteFree (Spec (CommRingCat.of A)).toRingedSpace n := by
    change SheafOfModules.free.{u} (ULift.{u} (Fin n)) ≅ ⨁ V₀
    exact (biproduct.isoCoproduct U₀).symm ≪≫
      biproduct.whiskerEquiv (f := U₀) (g := V₀) Equiv.ulift (fun _ ↦ Iso.refl _)
  let e : F.obj M ≅ finiteFree (Spec (CommRingCat.of A)).toRingedSpace n :=
    F.mapIso eM ≪≫ AlgebraicGeometry.tildeFinsupp (R := CommRingCat.of A)
      (ULift.{u} (Fin n)) ≪≫ eFree
  exact (isDirectSummandOfFiniteFree_iff_retract (F.obj M)).2
    ⟨n, ⟨⟨e.hom, e.inv, e.hom_inv_id⟩⟩⟩

/-- The complex associated with a bounded complex of finite free modules is strictly perfect. -/
public theorem isStrictlyPerfect_tilde_of_isBoundedFiniteFree {A : Type u} [CommRing A]
    (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hP : DCAG.PseudoCoherence.IsBoundedFiniteFree P) :
    IsStrictlyPerfect
      (((tilde.functor (CommRingCat.of A) :
        ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace
        ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  let F : ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    tilde.functor (CommRingCat.of A)
  let : F.PreservesZeroMorphisms := tilde_functor_preservesZeroMorphisms A
  obtain ⟨a, ha⟩ := hP.lowerBound
  obtain ⟨b, hb⟩ := hP.upperBound
  refine ⟨(Set.finite_Icc a b).subset fun i hi ↦ ?_, fun i ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hi
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra hia
      exact hi (Functor.map_isZero F ((CochainComplex.isStrictlyGE_iff P a).mp ha i (by lia)))
    · by_contra hib
      exact hi (Functor.map_isZero F ((CochainComplex.isStrictlyLE_iff P b).mp hb i (by lia)))
  · obtain ⟨_, _⟩ := hP.finiteFree i
    exact isDirectSummandOfFiniteFree_tilde_of_finite_free (P.X i)

/-! ### From modules to sheaves -/

/-- If a complex of `A`-modules is `m`-pseudo-coherent, then so is the associated complex on
`Spec A`. -/
public theorem isPseudoCoherentFrom_tilde_of_module {A : Type u} [CommRing A]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (m : ℤ)
    (hM : DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m) :
    IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
      (DerivedCategory.Q.obj
        (((tilde.functor (CommRingCat.of A) :
          ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace
          ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) m := by
  obtain ⟨P, hP, α, hαgt, hαepi⟩ := hM
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let F : ModuleCat.{u} A ⥤ OXMod.{u, u} X := tilde.functor (CommRingCat.of A)
  let : F.Additive := tilde_functor_additive A
  let : PreservesFiniteLimits F := tilde_functor_preservesFiniteLimits A
  let : F.IsLeftAdjoint := tilde_functor_isLeftAdjoint A
  let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let R := restrictModules X ⊤
  let : R.Additive := restrictModules_additive X ⊤
  let : PreservesFiniteLimits R := restrictModules_preservesFiniteLimits X ⊤
  let : PreservesFiniteColimits R := restrictModules_preservesFiniteColimits X ⊤
  let αF := mapDerivedCategoryHom F α
  let αU := mapDerivedCategoryHom R αF
  exact RingedSpace.isPseudoCoherentFrom_of_local_derived_approximation
    (DerivedCategory.Q.obj (Fc.obj M)) m (Fc.obj M) (Iso.refl _) fun _ ↦
    ⟨⊤, trivial, restrictComplex (Fc.obj P) ⊤,
      isStrictlyPerfect_restrictComplex
        (isStrictlyPerfect_tilde_of_isBoundedFiniteFree P hP) ⊤, αU,
      fun i hi ↦ isIso_homologyMap_mapDerivedCategoryHom R αF i
        (isIso_homologyMap_mapDerivedCategoryHom F α i (hαgt i hi)),
      epi_homologyMap_mapDerivedCategoryHom R αF m
        (epi_homologyMap_mapDerivedCategoryHom F α m hαepi)⟩

/-! ### Cohomology of a sheaf-level pseudo-coherent object is bounded above -/

/-- Locally, the cohomology of an `m`-pseudo-coherent complex is zero in large degrees. -/
private theorem exists_isZero_restrictModules_homology {X : RingedSpace.{u, u}}
    {K : CochainComplex (OXMod.{u, u} X) ℤ} {m : ℤ} (hK : IsPseudoCoherentComplexFrom K m)
    (x : X.carrier) : ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ b : ℤ, ∀ i : ℤ, b ≤ i → IsZero ((restrictModules X U).obj (K.homology i)) := by
  obtain ⟨U, hx, P, hP, α, hα, -⟩ := hK x
  obtain ⟨b, hb⟩ := hP.bounded.bddAbove
  refine ⟨U, hx, max (m + 1) (b + 1), fun i hi ↦ ?_⟩
  have hPi : IsZero (P.X i) := by
    by_contra hn
    have := hb hn
    lia
  have hαi : IsIso (HomologicalComplex.homologyMap α i) := hα i (by lia)
  have htarget : IsZero ((restrictComplex K U).homology i) :=
    ((P.sc i).isZero_homology_of_isZero_X₂ hPi).of_iso
      (asIso (HomologicalComplex.homologyMap α i)).symm
  have := restrictModules_preservesFiniteLimits X U
  have := restrictModules_preservesFiniteColimits X U
  exact htarget.of_iso ((K.sc i).mapHomologyIso (restrictModules X U)).symm

/-- On a quasi-compact ringed space, an `m`-pseudo-coherent object is bounded above. -/
public theorem exists_isZero_homology_of_isPseudoCoherentFrom {X : RingedSpace.{u, u}}
    [CompactSpace X.carrier] [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ) (hE : IsPseudoCoherentFrom E m) :
    ∃ b : ℤ, ∀ i : ℤ, b ≤ i →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj E) := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := hE
  choose U hx b hb using exists_isZero_restrictModules_homology hK
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X.carrier ↦ (U x : Set X.carrier)) (fun x ↦ (U x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  obtain ⟨c, hc⟩ := (s.finite_toSet.image b).bddAbove
  refine ⟨c, fun i hi ↦ ?_⟩
  have hKH : IsZero (K.homology i) := by
    refine isZero_of_restrictModules X (K.homology i) (fun x : s ↦ U x) (fun x ↦ ?_)
      (fun x ↦ hb x i (le_trans (hc (Set.mem_image_of_mem b x.property)) hi))
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  exact hKH.of_iso (((DerivedCategory.homologyFunctorFactors _ i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso eK).symm

/-! ### From sheaves to modules -/

/-- Let the object associated with `K` in `D(A)` be `m`-pseudo-coherent, and let `n ≥ m` be such
that `K` has no cohomology in the degrees `> n`. Then `Hⁿ(K)` is a finite module. -/
private theorem finite_homology_of_isPseudoCoherentFrom_tilde {A : Type u} [CommRing A]
    (m n : ℤ) (hmn : m ≤ n) (K : DerivedCategory (ModuleCat.{u} A))
    (hvanish : ∀ j : ℤ, n < j →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj K))
    (hS : IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
      ((tilde.functor (CommRingCat.of A) :
        ModuleCat.{u} A ⥤
          OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace).mapDerivedCategory.obj K) m) :
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K) := by
  let F : ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    tilde.functor (CommRingCat.of A)
  let : F.Additive := tilde_functor_additive A
  let : PreservesFiniteLimits F := tilde_functor_preservesFiniteLimits A
  let : F.IsLeftAdjoint := tilde_functor_isLeftAdjoint A
  have htop : ((F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor
      (OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace)
        n).obj K).IsFiniteType := isFiniteType_homology_of_isPseudoCoherentFrom
    (X := (Spec (CommRingCat.of A)).toRingedSpace) (F.mapDerivedCategory.obj K) n
    (hS.mono hmn)
    (fun j hj ↦ (Functor.map_isZero F (hvanish j hj)).of_iso
      ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F j).app K))
  exact (AlgebraicGeometry.tilde_isFiniteType_iff _).mp
    (DCAG.SheafOfModules.isFiniteType_of_iso
      (N := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n ⋙ F).obj K)
      ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F
        n).app K))

/-- Let `P ⟶ K ⟶ C ⟶ P⟦1⟧` be a distinguished triangle in `D(A)`, `P` being `m + 1`-pseudo-coherent.
If the object associated with `K` is `m`-pseudo-coherent, then so is that associated with `C`. -/
private theorem isPseudoCoherentFrom_tilde_cone {A : Type u} [CommRing A] (m : ℤ)
    (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hP : DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj P) (m + 1))
    {K C : DerivedCategory (ModuleCat.{u} A)} {α : DerivedCategory.Q.obj P ⟶ K} {β : K ⟶ C}
    {γ : C ⟶ (DerivedCategory.Q.obj P)⟦(1 : ℤ)⟧}
    (hT : Pretriangulated.Triangle.mk α β γ ∈ Pretriangulated.distinguishedTriangles)
    (hS : IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
      ((tilde.functor (CommRingCat.of A) :
        ModuleCat.{u} A ⥤
          OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace).mapDerivedCategory.obj K) m) :
    IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
      ((tilde.functor (CommRingCat.of A) :
        ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace
        ).mapDerivedCategory.obj C) m := by
  let F : ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    tilde.functor (CommRingCat.of A)
  let : F.Additive := tilde_functor_additive A
  let : PreservesFiniteLimits F := tilde_functor_preservesFiniteLimits A
  let : F.IsLeftAdjoint := tilde_functor_isLeftAdjoint A
  exact isPseudoCoherentFrom_obj₃_of_distinguished m
    (F.mapDerivedCategory.mapTriangle.obj (Pretriangulated.Triangle.mk α β γ))
    (F.mapDerivedCategory.map_distinguished _ hT)
    ((isPseudoCoherentFrom_tilde_of_module P (m + 1) hP).of_iso
      (F.mapDerivedCategoryFactors.app P).symm) hS

/-- Let `K` in `D(A)` have no cohomology in degrees `≥ m + d`. If the associated object is
`m`-pseudo-coherent, then so is `K`. By induction on `d`. -/
private theorem module_isPseudoCoherentFrom_of_tilde_of_window {A : Type u} [CommRing A]
    (m : ℤ) (d : ℕ) (K : DerivedCategory (ModuleCat.{u} A))
    (hK : ∀ j : ℤ, m + d ≤ j →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj K))
    (hS : IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
      ((tilde.functor (CommRingCat.of A) :
        ModuleCat.{u} A ⥤
          OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace).mapDerivedCategory.obj K) m) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom K m := by
  induction d generalizing K with
  | zero =>
    exact DCAG.PseudoCoherence.isPseudoCoherentFrom_of_homology_isZero K m
      (by simpa using hK)
  | succ d ih =>
    have hvanish (j : ℤ) (hj : m + (d : ℤ) < j) :
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj K) :=
      hK j (by lia)
    have hfinite := finite_homology_of_isPseudoCoherentFrom_tilde m (m + (d : ℤ)) (by lia) K
      hvanish hS
    obtain ⟨P, hP, α, hα, hepi⟩ :=
      DCAG.PseudoCoherence.isPseudoCoherentFrom_of_finite_top_homology K
        (m + (d : ℤ)) hvanish
    obtain ⟨C, β, γ, hT⟩ := Pretriangulated.distinguished_cocone_triangle α
    let T := Pretriangulated.Triangle.mk α β γ
    have hC (j : ℤ) (hj : m + (d : ℤ) ≤ j) :
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj T.obj₃) :=
      (DerivedCategory.isLE_iff _ _).1
        (DerivedCategory.triangle_obj₃_isLE_of_approximation T hT (m + (d : ℤ)) hα hepi) j (by lia)
    have hP' : ∀ n, DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj P) n :=
      fun _ ↦ ⟨P, hP, 𝟙 _, fun _ _ ↦ inferInstance, inferInstance⟩
    exact _root_.PseudoCoherence.isPseudoCoherent_of_distinguished_two m T hT (hP' m)
      (ih C hC (isPseudoCoherentFrom_tilde_cone m P (hP' _) hT hS))

/-! ### The equivalence -/

/-- A complex of `A`-modules is `m`-pseudo-coherent if and only if the associated complex on
`Spec A` is. -/
@[stacks 08E7 "m-pseudo-coherent"]
public theorem isPseudoCoherentFrom_tilde_iff {A : Type u} [CommRing A]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (m : ℤ) :
    IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
        (DerivedCategory.Q.obj
          (((tilde.functor (CommRingCat.of A) :
            ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace
            ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj M) m := by
  refine ⟨fun hS ↦ ?_, isPseudoCoherentFrom_tilde_of_module M m⟩
  let F : ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    tilde.functor (CommRingCat.of A)
  let : F.Additive := tilde_functor_additive A
  let : PreservesFiniteLimits F := tilde_functor_preservesFiniteLimits A
  let : F.IsLeftAdjoint := tilde_functor_isLeftAdjoint A
  have hS' : IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
      (F.mapDerivedCategory.obj (DerivedCategory.Q.obj M)) m :=
    hS.of_iso (F.mapDerivedCategoryFactors.app M).symm
  obtain ⟨b, hb⟩ := exists_isZero_homology_of_isPseudoCoherentFrom _ m hS'
  have hbound : ∀ i : ℤ, b ≤ i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
        (DerivedCategory.Q.obj M)) := by
    intro i hi
    have : F.Faithful := tilde.fullyFaithfulFunctor.faithful
    have : F.Full := tilde.fullyFaithfulFunctor.full
    exact IsZero.of_full_of_faithful_of_isZero F _ ((hb i hi).of_iso
      ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F i).app
        (DerivedCategory.Q.obj M)).symm)
  exact module_isPseudoCoherentFrom_of_tilde_of_window m (b - m).toNat
    (DerivedCategory.Q.obj M) (fun i hi ↦ hbound i (by lia)) hS'

/-- A complex of `A`-modules is pseudo-coherent if and only if the associated complex on `Spec A`
is. -/
@[stacks 08E7 "pseudo-coherent"]
public theorem isPseudoCoherent_tilde_iff {A : Type u} [CommRing A]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsPseudoCoherent (X := (Spec (CommRingCat.of A)).toRingedSpace)
        (DerivedCategory.Q.obj
          (((tilde.functor (CommRingCat.of A) :
            ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace
            ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ↔
      DCAG.PseudoCoherence.IsPseudoCoherent (DerivedCategory.Q.obj M) := by
  let F : ModuleCat.{u} A ⥤ OXMod.{u, u} (Spec (CommRingCat.of A)).toRingedSpace :=
    tilde.functor (CommRingCat.of A)
  let : F.PreservesZeroMorphisms := tilde_functor_preservesZeroMorphisms A
  let E := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
  have hsheaf : IsPseudoCoherent (X := (Spec (CommRingCat.of A)).toRingedSpace)
      (DerivedCategory.Q.obj E) ↔
      ∀ m : ℤ, IsPseudoCoherentFrom (X := (Spec (CommRingCat.of A)).toRingedSpace)
        (DerivedCategory.Q.obj E) m :=
    ⟨fun h m ↦ h.isPseudoCoherentFrom m, fun h ↦ ⟨E, fun m ↦
      RingedSpace.isPseudoCoherentComplexFrom_of_iso
        (DerivedCategory.Q.obj E) m (h m) E (Iso.refl _), ⟨Iso.refl _⟩⟩⟩
  refine hsheaf.trans ?_
  rw [DCAG.PseudoCoherence.pseudoCoherent_iff_all]
  exact forall_congr' fun m ↦ isPseudoCoherentFrom_tilde_iff M m

end AlgebraicGeometry.RingedSpace

end
