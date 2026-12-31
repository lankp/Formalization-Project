/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily

/-!
# Quasi-compact objects of the small étale site and the unit at free modules

An object of the small étale site of a scheme `S` with quasi-compact underlying scheme is a
quasi-compact object of the site. Hence the unit `𝓕 ⟶ (𝓕^a)|_{S_Zar}` of the adjunction of the
associated module is an isomorphism at every free `𝒪_S`-module `𝓕`.

## Main results

* `AlgebraicGeometry.SmallEtale.presieve₀_mem_precoverage_of_jointlySurjective`: a jointly
  surjective family of morphisms of the small étale site is a covering family.
* `AlgebraicGeometry.SmallEtale.isQuasiCompactObject_of_compactSpace`: an object with quasi-compact
  underlying scheme is a quasi-compact object of the small étale site.
* `AlgebraicGeometry.SmallEtale.isIso_unit_app_free`: the unit is an isomorphism at a free module.
* `AlgebraicGeometry.SmallEtale.bijective_associatedModule_map_free`: `Hom(𝓕, ⊕_I 𝒪_S)` is
  `Hom(𝓕^a, ⊕_I 𝒪)` for every `𝒪_S`-module `𝓕`.

## References

* [Stacks Project, Tag 06VE](https://stacks.math.columbia.edu/tag/06VE)
* [Stacks Project, Tag 090H](https://stacks.math.columbia.edu/tag/090H)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Quasi-compact objects of the small étale site -/

/-- A jointly surjective family of morphisms of the small étale site of `S` is a covering family. -/
theorem presieve₀_mem_precoverage_of_jointlySurjective {X : SmallEtale B S hS}
    (E : PreZeroHypercover.{u + 1} X)
    (hsurj : ∀ x : ↥((toScheme B S hS).obj X),
      ∃ i, x ∈ Set.range ⇑((E.map (toScheme B S hS)).f i)) :
    E.presieve₀ ∈ precoverage B S hS X :=
  presieve₀_mem_precoverage_of_etale B S hS E hsurj fun i ↦ etale_toScheme_map (E.f i)

/-- A covering sieve of the small étale site of `S` contains the sieve of a covering family. -/
theorem exists_isCovering_sieve₀_le {X : SmallEtale B S hS} {R : Sieve X}
    (hR : R ∈ topology B S hS X) :
    ∃ E : PreZeroHypercover.{u + 1} X, IsCovering B S hS ⟨X, E⟩ ∧ E.sieve₀ ≤ R :=
  _root_.exists_isCovering_sieve₀_le (SmallEtale.isSite B S hS) (fun _ _ ↦ Iff.rfl) hR

/-- The morphisms of a covering family of the small étale site of `S` are jointly surjective. -/
theorem jointlySurjective_of_isCovering {X : SmallEtale B S hS}
    {E : PreZeroHypercover.{u + 1} X} (hE : IsCovering B S hS ⟨X, E⟩) :
    ∀ x : ↥((toScheme B S hS).obj X),
      ∃ i, x ∈ Set.range ⇑((E.map (toScheme B S hS)).f i) :=
  ((Scheme.presieve₀_mem_precoverage_iff _).mp hE.1).1

/-- An object of the small étale site of `S` with quasi-compact underlying scheme is a
quasi-compact object of the site. -/
theorem isQuasiCompactObject_of_compactSpace (X : SmallEtale B S hS)
    (hX : CompactSpace ((toScheme B S hS).obj X)) :
    (topology B S hS).IsQuasiCompactObject X := by
  classical
  intro 𝒰 h𝒰
  obtain ⟨E, hE, hle⟩ := exists_isCovering_sieve₀_le B S hS h𝒰
  have hsurj := jointlySurjective_of_isCovering B S hS hE
  obtain ⟨T, hT⟩ := (@isCompact_univ _ _ hX).elim_finite_subcover
    (fun i : E.I₀ ↦ Set.range ⇑((toScheme B S hS).map (E.f i)))
    (fun i ↦ (Scheme.Hom.isOpenMap ((toScheme B S hS).map (E.f i))).isOpen_range)
    (fun x _ ↦ Set.mem_iUnion.mpr (hsurj x))
  choose s α hα using fun c : ↥T ↦
    (Sieve.mem_ofArrows_iff _ _ _).1 (hle _ (E.sieve₀_f ↑c))
  refine ⟨{ I₀ := ↥T, X := fun i ↦ E.X ↑i, f := fun i ↦ E.f ↑i },
    { s₀ := s, h₀ := α, w₀ := fun c ↦ (hα c).symm }, ?_, Set.finite_range s⟩
  refine Precoverage.generate_mem_toGrothendieck
    (presieve₀_mem_precoverage_of_jointlySurjective B S hS _ (fun x ↦ ?_))
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, hx⟩

/-- An affine open of `S` is a quasi-compact object of the small étale site of `S`. -/
theorem isQuasiCompactObject_opensObj_affineOpen (U : S.affineOpens) :
    (topology B S hS).IsQuasiCompactObject ((opensToSmallEtale B S hS).obj U.1) :=
  isQuasiCompactObject_of_compactSpace B S hS _
    (inferInstanceAs (CompactSpace ↥((U.1 : Scheme.{u}))))

/-! ### The unit at a free module -/

/-- The comparison of the structure sheaves of the small Zariski site and the small étale site of
`S` is an isomorphism over every open of `S`. -/
theorem isIso_structureMap_hom_app (U : (S.Opens)ᵒᵖ) :
    IsIso ((structureMap B S hS).hom.app U) := by
  rw [structureMap_hom_app]
  exact Functor.map_isIso _ _

/-- The unit of the adjunction of the associated module on the small étale site is an isomorphism
at a free `𝒪_S`-module. -/
theorem isIso_unit_app_free (I : Type u) :
    IsIso ((associatedModuleAdjunction B S hS).unit.app
      (SheafOfModules.free (R := S.ringCatSheaf) I)) :=
  Scheme.Modules.isIso_of_isIso_app_affineOpens _ fun U ↦
    SheafOfModules.isIso_toSheaf_map_unit_app_free_app (structureMap B S hS) U.1
      (DCAG.SheafOfModules.isQuasiCompactObject_of_isCompact (X := TopCat.of ↥S) U.1
        (by simpa using U.2.isCompact))
      (isQuasiCompactObject_opensObj_affineOpen B S hS U)
      (isIso_structureMap_hom_app B S hS (op U.1)) I

/-- For every `𝒪_S`-module `𝓕` and every type `I`, the map `Hom(𝓕, ⊕_I 𝒪_S) ⟶ Hom(𝓕^a, ⊕_I 𝒪)` is
bijective. -/
theorem bijective_associatedModule_map_free (M : S.Modules) (I : Type u) :
    Function.Bijective (fun β : M ⟶ SheafOfModules.free (R := S.ringCatSheaf) I ↦
      (associatedModule B S hS).map β) :=
  (associatedModuleAdjunction B S hS).bijective_map_of_isIso_unit_app M
    (isIso_unit_app_free B S hS I)

end AlgebraicGeometry.SmallEtale

end
