/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/FreeModuleOfSectionsBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChangeSpec
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedObjectRestriction
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Uniqueness
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion

/-!
# Quasi-coherent modules with a basis of global sections

Let `G` be a quasi-coherent module on an affine scheme `T`. A finite basis of the module of global
sections of `G` gives an isomorphism of a free module with `G`.

## Main definitions

* `DCAG.RelativeProj.freeHomOfBasis`: the morphism from a free module to `G` given by a family of
  global sections.

## Main results

* `DCAG.RelativeProj.isIso_freeHomOfBasis`: it is an isomorphism if the family is a basis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable {T : Scheme.{u}} (G : T.Modules) {ι : Type u}

/-- The restriction from `⊤` to `⊤` is the identity. -/
private theorem presheaf_map_top_apply (M : T.Modules) (a : op (⊤ : T.Opens) ⟶ op (⊤ : T.Opens))
    (t : Γ(M, ⊤)) : M.presheaf.map a t = t := by
  rw [Subsingleton.elim a (𝟙 _), M.presheaf.map_id, ConcreteCategory.id_apply]

/-- The morphism `𝒪_T ⟶ M` given by a global section `a` sends `1` to `a`. -/
theorem unitHomEquivTop_app_top_one (M : T.Modules) (a : Γ(M, ⊤)) :
    (Scheme.Modules.unitHomEquivTop M a).app ⊤ (1 : Γ(T, ⊤)) = a := by
  have h : (Scheme.Modules.unitHomEquivTop M a).app ⊤ (1 : Γ(T, ⊤)) =
      (SheafOfModules.unitHomEquiv M (Scheme.Modules.unitHomEquivTop M a)).val (op ⊤) := rfl
  rw [h, Scheme.Modules.unitHomEquiv_unitHomEquivTop, Scheme.Modules.sectionsTopEquiv_val]
  exact presheaf_map_top_apply M _ _

/-- The free module on `T` with basis `ι`. -/
abbrev freeModule (ι : Type u) : T.Modules := SheafOfModules.free (R := T.ringCatSheaf) ι

/-- The morphism from the free module to `G` that sends the basis vectors to the sections `b j`. -/
def freeHomOfBasis (b : ι → Γ(G, ⊤)) : freeModule (T := T) ι ⟶ G :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan ι) fun j ↦
    Scheme.Modules.unitHomEquivTop G (b j)

/-- On the `j`-th summand this is the morphism `𝒪_T ⟶ G` given by the section `b j`. -/
theorem ιFree_freeHomOfBasis (b : ι → Γ(G, ⊤)) (j : ι) :
    SheafOfModules.ιFree j ≫ freeHomOfBasis G b = Scheme.Modules.unitHomEquivTop G (b j) :=
  Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan ι) _ j

/-- The `j`-th basis vector of the free module as a global section. -/
abbrev freeBasisSection (j : ι) : Γ(freeModule (T := T) ι, ⊤) :=
  Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := T.ringCatSheaf) j) ⊤ (1 : Γ(T, ⊤))

/-- On global sections the morphism sends the `j`-th basis vector to `b j`. -/
theorem freeHomOfBasis_app_freeBasisSection (b : ι → Γ(G, ⊤)) (j : ι) :
    Scheme.Modules.Hom.app (freeHomOfBasis G b) ⊤ (freeBasisSection j) = b j :=
  (congrArg (fun φ : (SheafOfModules.unit T.ringCatSheaf : T.Modules) ⟶ G ↦
    Scheme.Modules.Hom.app φ ⊤ (1 : Γ(T, ⊤))) (ιFree_freeHomOfBasis G b j)).trans
    (unitHomEquivTop_app_top_one G (b j))

variable [Fintype ι]

/-- Every global section of a free module of finite rank is a linear combination of the basis
vectors. -/
theorem exists_eq_sum_freeBasisSection
    (s : Γ(freeModule (T := T) ι, ⊤)) :
    ∃ c : ι → Γ(T, ⊤), s = ∑ j, c j • freeBasisSection j := by
  classical
  let π : ι → (SheafOfModules.free (R := T.ringCatSheaf) ι ⟶
      SheafOfModules.unit T.ringCatSheaf) :=
    fun i ↦ Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan ι) fun j ↦
      if i = j then 𝟙 _ else 0
  have hf : ∀ i j, SheafOfModules.ιFree j ≫ π i = if i = j then 𝟙 _ else 0 := fun i j ↦
    Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan ι) _ j
  have hsum : ∑ i, π i ≫ SheafOfModules.ιFree i = 𝟙 _ := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan ι) _ _ fun j ↦ ?_
    change SheafOfModules.ιFree j ≫ _ = SheafOfModules.ιFree j ≫ _
    rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j]
    · rw [← Category.assoc, hf, ite_eq_left rfl, Category.id_comp]
    · intro i _ hij
      rw [← Category.assoc, hf, ite_eq_right hij, zero_comp]
    · simp
  refine ⟨fun i ↦ Scheme.Modules.Hom.app (π i) ⊤ s, ?_⟩
  refine (congrArg (fun φ : freeModule (T := T) ι ⟶ freeModule (T := T) ι =>
      Scheme.Modules.Hom.app φ ⊤ s) hsum).symm.trans ?_
  let ev : (freeModule (T := T) ι ⟶ freeModule (T := T) ι) →+ Γ(freeModule (T := T) ι, ⊤) :=
    { toFun := fun φ ↦ Scheme.Modules.Hom.app φ ⊤ s
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  change Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := T.ringCatSheaf) i) ⊤
      (Scheme.Modules.Hom.app (π i) ⊤ s) = _
  have h2 : ∀ c : Γ(T, ⊤), c = c • (1 : Γ(T, ⊤)) := fun c ↦ (mul_one c).symm
  exact (congrArg (Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := T.ringCatSheaf) i) ⊤)
    (h2 (Scheme.Modules.Hom.app (π i) ⊤ s))).trans (Scheme.Modules.Hom.app_smul _ _ _)

variable [IsAffine T] [G.IsQuasicoherent] (b : Module.Basis ι Γ(T, ⊤) Γ(G, ⊤))

omit [IsAffine T] [G.IsQuasicoherent] in
/-- On global sections the morphism sends a linear combination of the basis vectors to that of the
sections `b j`. -/
theorem freeHomOfBasis_app_sum (c : ι → Γ(T, ⊤)) :
    Scheme.Modules.Hom.app (freeHomOfBasis G b) ⊤ (∑ j, c j • freeBasisSection j) =
      ∑ j, c j • b j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Scheme.Modules.Hom.app_smul, freeHomOfBasis_app_freeBasisSection]

omit [Fintype ι] in
/-- If the sections `b j` are a finite basis of the module of global sections, then the morphism
from the free module to `G` is an isomorphism. -/
instance isIso_freeHomOfBasis [Finite ι] : IsIso (freeHomOfBasis G b) := by
  have := Fintype.ofFinite ι
  have : (freeModule (T := T) ι).IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.free (R := T.ringCatSheaf) ι).IsQuasicoherent
  refine DCAG.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top _ ?_
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun s t hst ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := exists_eq_sum_freeBasisSection s
    obtain ⟨c', rfl⟩ := exists_eq_sum_freeBasisSection t
    have h : ∑ j, c j • b j = ∑ j, c' j • b j :=
      (freeHomOfBasis_app_sum G b c).symm.trans (hst.trans (freeHomOfBasis_app_sum G b c'))
    obtain rfl : c = c' := funext fun j ↦ by
      simpa only [Module.Basis.repr_sum_self] using congrArg (fun y ↦ b.repr y j) h
    rfl
  · exact ⟨∑ j, b.repr y j • freeBasisSection j,
      (freeHomOfBasis_app_sum G b _).trans (b.sum_repr y)⟩

end DCAG.RelativeProj

end
