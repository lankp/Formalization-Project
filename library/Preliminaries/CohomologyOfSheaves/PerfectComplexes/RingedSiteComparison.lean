/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RingedSiteComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectnessFromTheRingedSite
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjects
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Perfectness on a ringed space and on its ringed site of opens

A ringed space is a ringed site: its site of opens with the structure sheaf. Perfect complexes are
defined on the space by one open covering and restriction to open subspaces, and on the site by
coverings of every open and restriction to slices. The two notions agree.

## Main results

* `DCAG.Cohomology.PerfectComplexes.isPerfectComplex_iff_ringedSite`: the two notions agree for
  complexes.
* `DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSite`: they agree for objects of the derived
  category.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace DCAG.Cohomology.PerfectComplexes

variable (X : RingedSpace.{u, u})

/-! ### Quasi-isomorphisms -/

/-- The composite of a quasi-isomorphism and an isomorphism is a quasi-isomorphism. -/
theorem quasiIso_comp_iso_hom {A : Type*} [Category* A] [Abelian A]
    {P Q R : CochainComplex A ℤ} (f : P ⟶ Q) (hf : QuasiIso f) (e : Q ≅ R) :
    QuasiIso (f ≫ e.hom) := by
  have := hf
  infer_instance

/-- The composite of a quasi-isomorphism and the inverse of an isomorphism is a
quasi-isomorphism. -/
theorem quasiIso_comp_iso_inv {A : Type*} [Category* A] [Abelian A]
    {P Q R : CochainComplex A ℤ} (f : P ⟶ Q) (hf : QuasiIso f) (e : R ≅ Q) :
    QuasiIso (f ≫ e.inv) := by
  have := hf
  infer_instance

/-! ### Strictly perfect complexes -/

/-- The two definitions of a direct summand of a finite free module on a ringed space agree. -/
theorem isDirectSummandOfFiniteFree_iff_ringSheaf (M : StrictlyPerfect.OXMod.{u, u} X) :
    StrictlyPerfect.IsDirectSummandOfFiniteFree M ↔
      _root_.IsDirectSummandOfFiniteFree (StrictlyPerfect.structureSheafOfRings X) M := by
  rw [StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract,
    isDirectSummandOfFiniteFree_iff_free]
  constructor
  · rintro ⟨n, ⟨r⟩⟩
    refine ⟨n, r.i ≫ (StrictlyPerfect.finiteFreeIsoFree X n).hom,
      (StrictlyPerfect.finiteFreeIsoFree X n).inv ≫ r.r, ?_⟩
    rw [Category.assoc, Iso.hom_inv_id_assoc, r.retract]
  · rintro ⟨n, i, r, hir⟩
    exact ⟨n, ⟨⟨i ≫ (StrictlyPerfect.finiteFreeIsoFree X n).inv,
      (StrictlyPerfect.finiteFreeIsoFree X n).hom ≫ r, by
        rw [Category.assoc, Iso.inv_hom_id_assoc, hir]⟩⟩⟩

/-- The two definitions of a strictly perfect complex on a ringed space agree. -/
theorem isStrictlyPerfect_iff_ringSheaf
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) :
    StrictlyPerfect.IsStrictlyPerfect E ↔
      _root_.IsStrictlyPerfect (StrictlyPerfect.structureSheafOfRings X) E :=
  ⟨fun hE ↦ ⟨hE.bounded, fun i ↦
      (isDirectSummandOfFiniteFree_iff_ringSheaf X _).1 (hE.directSummand i)⟩,
    fun hE ↦ ⟨hE.bounded, fun i ↦
      (isDirectSummandOfFiniteFree_iff_ringSheaf X _).2 (hE.termDirectSummand i)⟩⟩

/-! ### Slices and open subspaces -/

section Restrict

variable (U : Opens X.carrier)

/-- The functor of `RingedSpace.sheafOfModulesEquivRestrict X U` is additive. -/
instance restrictEquivFunctorAdditive :
    (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).functor.Additive :=
  ⟨by intros; ext W x; rfl⟩

/-- The inverse functor of `RingedSpace.sheafOfModulesEquivRestrict X U` is additive. -/
instance restrictEquivInverseAdditive :
    (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).inverse.Additive :=
  ⟨by intros; ext W x; rfl⟩

/-- The functor of `RingedSpace.sheafOfModulesEquivRestrict X U` preserves homology. -/
instance restrictEquivFunctorPreservesHomology :
    (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).functor.PreservesHomology := inferInstance

/-- The inverse functor of `RingedSpace.sheafOfModulesEquivRestrict X U` preserves homology. -/
instance restrictEquivInversePreservesHomology :
    (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).inverse.PreservesHomology := inferInstance

/-- The equivalence between complexes on the slice over `U` and on the open subspace `U`. It is
reducible since it only abbreviates the equivalence on complexes. -/
abbrev restrictComplexEquiv :
    CochainComplex
        (SheafOfModules.{u} ((StrictlyPerfect.structureSheafOfRings X).over U)) ℤ ≌
      CochainComplex (StrictlyPerfect.OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ :=
  (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The equivalence from modules on the slice over `U` to modules on the open subspace `U` sends the
structure sheaf to the structure sheaf. -/
def restrictEquivUnitIso :
    (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).functor.obj
        (SheafOfModules.unit ((StrictlyPerfect.structureSheafOfRings X).over U)) ≅
      SheafOfModules.unit
        (StrictlyPerfect.structureSheafOfRings (X.restrict U.isOpenEmbedding)) :=
  Iso.refl _

/-- The equivalence from modules on the open subspace `U` to modules on the slice over `U` sends the
structure sheaf to the structure sheaf. -/
def restrictEquivInverseUnitIso :
    (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).inverse.obj
        (SheafOfModules.unit
          (StrictlyPerfect.structureSheafOfRings (X.restrict U.isOpenEmbedding))) ≅
      SheafOfModules.unit ((StrictlyPerfect.structureSheafOfRings X).over U) :=
  (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).inverse.mapIso
      (restrictEquivUnitIso X U).symm ≪≫
    ((RingedSpace.sheafOfModulesEquivRestrict.{u} X U).unitIso.app _).symm

/-- A strictly perfect complex on the open subspace `U` is strictly perfect on the slice over
`U`. -/
theorem isStrictlyPerfect_restrictComplexEquiv_inverse
    {P : CochainComplex (StrictlyPerfect.OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (hP : StrictlyPerfect.IsStrictlyPerfect P) :
    _root_.IsStrictlyPerfect ((StrictlyPerfect.structureSheafOfRings X).over U)
      ((restrictComplexEquiv X U).inverse.obj P) :=
  SheafOfModules.isStrictlyPerfect_map _ (restrictEquivInverseUnitIso X U)
    ((isStrictlyPerfect_iff_ringSheaf _ _).1 hP)

end Restrict

section Compare

/-! ### From the ringed space to the ringed site -/

/-- A complex on the slice over `U` is recovered from its image on the open subspace `U`. -/
def restrictComplexUnitIso (U : Opens X.carrier)
    (A : CochainComplex
      (SheafOfModules.{u} ((StrictlyPerfect.structureSheafOfRings X).over U)) ℤ) :
    A ≅ ((RingedSpace.sheafOfModulesEquivRestrict.{u} X U).inverse.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((RingedSpace.sheafOfModulesEquivRestrict.{u} X U).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj A) :=
  (NatIso.mapHomologicalComplex (RingedSpace.sheafOfModulesEquivRestrict.{u} X U).unitIso
    (ComplexShape.up ℤ)).app A

/-- The equivalence from complexes on the open subspace `U` to complexes on the slice over `U`
preserves quasi-isomorphisms. -/
theorem quasiIso_restrictComplexEquiv_inverse_map (U : Opens X.carrier)
    {A B : CochainComplex (StrictlyPerfect.OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (q : A ⟶ B) (hq : QuasiIso q) :
    QuasiIso (((RingedSpace.sheafOfModulesEquivRestrict.{u} X U).inverse.mapHomologicalComplex
      (ComplexShape.up ℤ)).map q) := by
  have := hq
  infer_instance

/-- A strictly perfect model of the restriction of `E` to the open subspace `U` gives one of its
restriction to the slice over `U`. -/
theorem exists_strictlyPerfect_restrictComplex_ringedSite (U : Opens X.carrier)
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ)
    (P : CochainComplex (StrictlyPerfect.OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ)
    (hP : StrictlyPerfect.IsStrictlyPerfect P)
    (q : P ⟶ RingedSpace.restrictComplex E U) (hq : QuasiIso q) :
    ∃ P' : CochainComplex
        (SheafOfModules.{u} ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over U)) ℤ,
      _root_.IsStrictlyPerfect
          ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over U) P' ∧
        ∃ f : P' ⟶ (DCAG.SheafOfModules.ringedSite X.sheaf).restrictComplex E U, QuasiIso f :=
  ⟨_, isStrictlyPerfect_restrictComplexEquiv_inverse X U hP, _,
    quasiIso_comp_iso_inv _ (quasiIso_restrictComplexEquiv_inverse_map X U q hq)
      (restrictComplexUnitIso X U
        ((DCAG.SheafOfModules.ringedSite X.sheaf).restrictComplex E U))⟩

/-- Restriction of complexes along `g : W ⟶ V`, from the slice over `V` to the slice over `W`,
preserves quasi-isomorphisms. -/
theorem quasiIso_overMap_map {V W : Opens X.carrier} (g : W ⟶ V)
    {A B : CochainComplex
      (SheafOfModules.{u} ((StrictlyPerfect.structureSheafOfRings X).over V)) ℤ}
    (q : A ⟶ B) (hq : QuasiIso q) :
    QuasiIso (((SheafOfModules.overMap.{u} (StrictlyPerfect.structureSheafOfRings X) g
      ).mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by
  have := hq
  let : PreservesFiniteLimits
      (SheafOfModules.overMap.{u} (StrictlyPerfect.structureSheafOfRings X) g) :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits g
  let : PreservesFiniteColimits
      (SheafOfModules.overMap.{u} (StrictlyPerfect.structureSheafOfRings X) g) :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g
  infer_instance

/-- A strictly perfect model of the restriction of `E` to the slice over `V` gives one over the
source of every arrow `W ⟶ V`. -/
theorem exists_strictlyPerfect_restrictComplex_of_hom {V W : Opens X.carrier} (g : W ⟶ V)
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ)
    (P : CochainComplex
      (SheafOfModules.{u} ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over V)) ℤ)
    (hP : _root_.IsStrictlyPerfect
      ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over V) P)
    (q : P ⟶ (DCAG.SheafOfModules.ringedSite X.sheaf).restrictComplex E V) (hq : QuasiIso q) :
    ∃ P' : CochainComplex
        (SheafOfModules.{u} ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over W)) ℤ,
      _root_.IsStrictlyPerfect
          ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over W) P' ∧
        ∃ f : P' ⟶ (DCAG.SheafOfModules.ringedSite X.sheaf).restrictComplex E W, QuasiIso f := by
  let : PreservesFiniteColimits
      (SheafOfModules.overMap.{u} (StrictlyPerfect.structureSheafOfRings X) g) :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g
  exact ⟨_, SheafOfModules.isStrictlyPerfect_map _ (SheafOfModules.overMapUnitIso g) hP, _,
    quasiIso_comp_iso_hom _ (quasiIso_overMap_map X g q hq)
      ((Functor.mapHomologicalComplexCompIso
        (SheafOfModules.overFunctorMap.{u} (StrictlyPerfect.structureSheafOfRings X) g)
        (ComplexShape.up ℤ)).app E)⟩

/-- The sieve of the arrows into `V` over whose source `E` has a strictly perfect model. -/
def quasiStrictlyPerfectSieve
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) (V : Opens X.carrier) :
    Sieve V where
  arrows W _ := ∃ P : CochainComplex
      (SheafOfModules.{u} ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over W)) ℤ,
    _root_.IsStrictlyPerfect
        ((ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).over W) P ∧
      ∃ q : P ⟶ (DCAG.SheafOfModules.ringedSite X.sheaf).restrictComplex E W, QuasiIso q
  downward_closed := by
    rintro W W' f ⟨P, hP, q, hq⟩ g
    exact exists_strictlyPerfect_restrictComplex_of_hom X g E P hP q hq

/-- A complex that is perfect on the ringed space is perfect on its ringed site of opens. -/
theorem isPerfectComplex_ringedSite_of_isPerfectComplex
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) (hE : IsPerfectComplex E) :
    (DCAG.SheafOfModules.ringedSite X.sheaf).IsPerfectComplex E := by
  obtain ⟨I, U, hU, hmodels⟩ := hE
  have htop : quasiStrictlyPerfectSieve X E ⊤ ∈ (Opens.grothendieckTopology X.carrier) ⊤ := by
    refine (Opens.mem_grothendieckTopology (T := (X.carrier : Type u))).2 fun x _ ↦ ?_
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 (hU ▸ (by trivial : x ∈ (⊤ : Opens X.carrier)))
    obtain ⟨P, hP, q, hq⟩ := hmodels i
    exact ⟨U i, homOfLE le_top,
      exists_strictlyPerfect_restrictComplex_ringedSite X (U i) E P hP q hq, hxi⟩
  intro V
  refine ⟨(quasiStrictlyPerfectSieve X E V).arrows, ?_, fun W f hf ↦ hf⟩
  rw [Sieve.generate_sieve]
  exact (Opens.grothendieckTopology X.carrier).pullback_stable
    (homOfLE le_top : V ⟶ (⊤ : Opens X.carrier)) htop

/-- A complex on a ringed space is perfect if and only if it is perfect on the ringed site of
opens. -/
theorem isPerfectComplex_iff_ringedSite
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) :
    IsPerfectComplex E ↔ (DCAG.SheafOfModules.ringedSite X.sheaf).IsPerfectComplex E :=
  ⟨isPerfectComplex_ringedSite_of_isPerfectComplex X E, isPerfectComplex_of_ringedSite X E⟩

section Derived

variable [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]

/-- The derived category of modules on a ringed space as that of the ringed site of opens. The two
categories agree only by unfolding. -/
local instance hasDerivedCategoryRingedSite : HasDerivedCategory.{d}
    (SheafOfModules.{u} (ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O)) :=
  inferInstanceAs (HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X))

/-- An object of `D(O_X)` is perfect on the ringed space if and only if it is perfect on the ringed
site of opens. -/
theorem isPerfect_iff_ringedSite (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X)) :
    IsPerfect K ↔ (DCAG.SheafOfModules.ringedSite X.sheaf).IsPerfect K :=
  ⟨fun ⟨E, hE, he⟩ ↦ ⟨E, (isPerfectComplex_iff_ringedSite X E).1 hE, he⟩,
    isPerfect_of_ringedSite X K⟩

end Derived

end Compare

end DCAG.Cohomology.PerfectComplexes

end
