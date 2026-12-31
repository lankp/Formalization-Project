/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/RankFromBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# The rank of a finite locally free morphism from a basis

## Main results

* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free`: a free sheaf of modules on `r`
  elements is finite locally free of rank `r`.
* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_of_basis`: an affine morphism to the spectrum of a ring
  whose global sections have a basis of `r` elements is finite locally free of rank `r`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v u₁

namespace AlgebraicGeometry.SheafOfModules

/-- The free sheaf of modules on `r` elements is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_free
    {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}] [HasBinaryProducts C]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (r : ℕ) :
    IsFiniteLocallyFreeOfRank (_root_.SheafOfModules.free (R := R) (ULift.{u} (Fin r))) r :=
  ⟨(_root_.SheafOfModules.free.generatingSections (R := R)
      (ULift.{u} (Fin r))).localGeneratorsData,
    inferInstance, fun _ ↦ ⟨Equiv.ulift⟩⟩

end AlgebraicGeometry.SheafOfModules

namespace DCAG.Morphisms

open _root_.AlgebraicGeometry

/-- An affine morphism to the spectrum of a ring `R` whose global sections have a basis of `r`
elements over `R` is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_of_basis {R : CommRingCat.{u}} {Z : Scheme.{u}}
    (p : Z ⟶ Spec R) [IsAffineHom p] (r : ℕ)
    (hb : Nonempty (@Module.Basis (Fin r) ↑R ↑Γ(Z, ⊤) _ _
      ((Scheme.ΓSpecIso R).inv ≫ p.appTop).hom.toAlgebra.toModule)) :
    IsFiniteLocallyFreeOfRank p r := by
  let : Algebra ↑R ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ p.appTop).hom.toAlgebra
  let M : (Spec R).Modules := pushforwardStructureSheaf p
  let : SheafOfModules.IsQuasicoherent.{u, u, u} (SheafOfModules.unit Z.ringCatSheaf) :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit Z
  let : M.IsQuasicoherent := pushforward_isQuasicoherent p (SheafOfModules.unit Z.ringCatSheaf)
  have hIso : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  obtain ⟨b⟩ := hb
  obtain ⟨eFree⟩ := (AlgebraicGeometry.nonempty_tilde_iso_free_iff_basis ↑R
    (moduleSpecΓFunctor.obj M)
    (ULift.{u} (Fin r))).2 ⟨b.reindex Equiv.ulift.symm⟩
  exact .mk (toIsAffineHom := inferInstance) (toIsFiniteLocallyFreeOfRank :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
      (eFree.symm ≪≫ @asIso _ _ _ _ _ hIso)
      (SheafOfModules.isFiniteLocallyFreeOfRank_free (R := (Spec R).ringCatSheaf) r))

end DCAG.Morphisms

end
