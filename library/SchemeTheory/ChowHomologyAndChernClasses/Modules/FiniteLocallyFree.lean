/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernClassArbitraryRank/RankLoci.lean
StacksFrontier/AlgebraicGeometry/Chow/GenuineChern/BundleEmbedding.lean
StacksFrontier/AlgebraicGeometry/Modules/DualFiniteLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.SheafInternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RankDecomposition
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.InternalHomLocalKernel.Basic
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE

/-!
# Finite locally free modules on a scheme

A finite locally free module on a scheme is quasi-coherent, its rank is a locally constant function,
and its dual is finite locally free.

## Main definitions

* `DCAG.Chow.moduleRank`: the rank of a finite locally free module on a scheme, as a locally
  constant `ℕ`-valued function.
* `DCAG.AlgebraicGeometry.ReflexiveModules.freeIsoDualSheafOver`: a trivialization of a module over
  an open `U` by a finite free module gives one of its dual.

## Main results

* `DCAG.Chow.fiberRank_eq_moduleRank`: the rank of a finite locally free module at a point is the
  dimension of its fibre.
* `DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf`: the dual of a finite
  locally free module on a scheme is finite locally free.
* `DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf`: it has the same
  rank.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 0FA7](https://stacks.math.columbia.edu/tag/0FA7)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  DCAG.AlgebraicGeometry.InternalHomLocalKernel DCAG.SheafOfModules.InternalHom Opposite
  TopologicalSpace

namespace DCAG.Chow

variable {X : Scheme.{u}} (E : X.Modules)
  [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- The rank of a finite locally free module on a scheme, as a locally constant `ℕ`-valued
function. -/
def moduleRank : LocallyConstant X ℕ :=
  @DCAG.SheafOfModules.finiteLocallyFreeRank X.toTopCat X.sheaf E
    (LocallyFreeRank.scheme_stalksNontrivial X) hE

/-- The rank of a finite locally free module at a point is the dimension of its fibre. -/
theorem fiberRank_eq_moduleRank (x : X) :
    AlgebraicGeometry.Scheme.Modules.fiberRank E x = moduleRank E x := by
  obtain ⟨q, hq, hfin⟩ := hE.exists_isFiniteLocallyFreeData
  have hxcover : x ∈ ⨆ i, q.X i := by
    rw [(Opens.coversTop_iff X.toTopCat q.X).mp q.coversTop]
    exact Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxcover
  have : Finite (q.generators i).I := (hfin.isFiniteType i).finite
  rw [DCAG.FiniteLocallyFree.ModuleTFAE.fiberRank_eq_card_of_trivialization E q hq i x hi]
  exact (@DCAG.SheafOfModules.finiteLocallyFreeRank_eq_card X.toTopCat X.sheaf E
    (LocallyFreeRank.scheme_stalksNontrivial X) hE q hq i x hi).symm

end DCAG.Chow

namespace DCAG.Chow.GenuineChern

variable {X : Scheme.{u}}

/-- A finite locally free module is quasi-coherent. -/
instance (E : X.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] :
    E.IsQuasicoherent :=
  DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E

end DCAG.Chow.GenuineChern

namespace DCAG.AlgebraicGeometry.ReflexiveModules

/-- A trivialization of a module over an open `U` by a finite free module gives one of its dual. -/
def freeIsoDualSheafOver (X : Scheme.{u}) (U : X.Opens) (E : X.Modules)
    {I : Type u} [Finite I]
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) I ≅ E.over U) :
    SheafOfModules.free (R := X.ringCatSheaf.over U) I ≅ (dualSheaf E).over U :=
  (InternalHomLocalKernel.sheafInternalHomOverIso (schemeRingedSite X) U E
  (SheafOfModules.unit X.ringCatSheaf) ≪≫
    ((sheafInternalHomFunctor ((Opens.grothendieckTopology ↥X).over U) (X.sheaf.over U)
        (SheafOfModules.unit (X.ringCatSheaf.over U))).mapIso e).unop ≪≫
      freeSheafInternalHomIso (X.sheaf.over U)
        (SheafOfModules.unit (X.ringCatSheaf.over U)) I).symm

/-- The dual of a finite locally free module on a scheme is finite locally free. -/
@[stacks 0FA7 "dual_nonconstant_rank"]
theorem isFiniteLocallyFree_dualSheaf {X : Scheme.{u}} (E : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) (dualSheaf E) := by
  apply SheafOfModules.isFiniteLocallyFree_of_forall_exists_iso_free_over
  intro x
  obtain ⟨q, hq, hqf⟩ := hE.exists_isFiniteLocallyFreeData
  obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff _ q.X).1 q.coversTop).exists_mem x
  have hiso : IsIso (q.generators i).π := hq.isIso i
  have hfin : Finite (q.generators i).I := (hqf.isFiniteType i).finite
  exact ⟨q.X i, hxi, (q.generators i).I, hfin,
    ⟨freeIsoDualSheafOver X (q.X i) E (asIso (q.generators i).π)⟩⟩

/-- The dual of a finite locally free module of rank `r` on a scheme is finite locally free of rank
`r`. -/
theorem isFiniteLocallyFreeOfRank_dualSheaf {X : Scheme.{u}} (E : X.Modules) (r : ℕ)
    (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf) E r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf) (dualSheaf E) r := by
  obtain ⟨q, hq, hr⟩ := hE.exists_isFiniteLocallyFreeOfRankData
  have hfin : ∀ i, Finite (q.generators i).I := fun i => Finite.of_equiv _ (hr i).some.symm
  have hiso : ∀ i, IsIso (q.generators i).π := hq.isIso
  let e : ∀ i, _root_.SheafOfModules.free (R := X.ringCatSheaf.over (q.X i))
      (q.generators i).I ≅
        (dualSheaf E : _root_.SheafOfModules.{u} X.ringCatSheaf).over (q.X i) := fun i =>
    freeIsoDualSheafOver X (q.X i) E (asIso (q.generators i).π)
  refine ⟨⟨{ I := q.I
             X := q.X
             coversTop := q.coversTop
             generators := fun i => (_root_.SheafOfModules.free.generatingSections
               (R := X.ringCatSheaf.over (q.X i)) (q.generators i).I).ofEpi (e i).hom },
           ?_, fun i => ⟨(hr i).some⟩⟩⟩
  constructor
  intro i
  exact _root_.AlgebraicGeometry.SheafOfModules.isIso_free_generatingSections_ofEpi_π
    (q.generators i).I (e i)

end DCAG.AlgebraicGeometry.ReflexiveModules
