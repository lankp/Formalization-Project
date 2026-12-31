/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/Coherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Coherence of the cohomology of a strictly perfect complex

On a locally Noetherian scheme, the terms of a strictly perfect complex are coherent, as direct
summands of finite free modules. So its cohomology is coherent.

## Main results

* `CategoryTheory.ObjectProperty.prop_homology`
* `DCAG.AlgebraicGeometry.PerfectCohomology.isCoherent_homology_of_isStrictlyPerfect`

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SheafOfModules

universe u

/-! ### The cohomology of a complex with terms in a weak Serre subcategory -/

/-- The cohomology of a complex whose terms are in a weak Serre subcategory is in this subcategory.
-/
theorem CategoryTheory.ObjectProperty.prop_homology {A : Type*} [Category A] [Abelian A]
    (P : ObjectProperty A) [P.IsWeakSerreClass] {ι : Type*} {c : ComplexShape ι}
    (L : HomologicalComplex A c) (j : ι) [L.HasHomology j] (hL : ∀ m, P (L.X m)) :
    P (L.homology j) :=
  P.prop_of_isColimit_cokernelCofork (L.homologyIsCokernel (c.prev j) j rfl) (hL _)
    (P.prop_of_isLimit_kernelFork (L.cyclesIsKernel j (c.next j) rfl) (hL j) (hL _))

namespace DCAG.AlgebraicGeometry.PerfectCohomology

/-! ### Coherence of finite free modules and of their direct summands -/

/-- A finite free module on a locally Noetherian scheme is coherent. -/
theorem isCoherent_finiteFree (X : Scheme.{u}) [IsLocallyNoetherian X] (n : ℕ) :
    SheafOfModules.IsCoherent (StrictlyPerfect.finiteFree X.toRingedSpace n) := by
  have hu : SheafOfModules.IsCoherent
      (unit (StrictlyPerfect.structureSheafOfRings X.toRingedSpace)) :=
    (CoherenceCriteria.structureSheaf_isCoherent X)
  have hc := DCAG.SheafOfModules.isCoherent_sigma
    (fun _ : ULift.{u} (Fin n) ↦ unit (StrictlyPerfect.structureSheafOfRings X.toRingedSpace))
    fun _ ↦ hu
  refine (DCAG.SheafOfModules.coherentModules
      (StrictlyPerfect.structureSheafOfRings X.toRingedSpace)).prop_of_iso
    (StrictlyPerfect.finiteFreeIsoFree X.toRingedSpace n ≪≫ ?_).symm hc
  exact IsColimit.coconePointUniqueUpToIso
    (isColimitFreeCofan (R := StrictlyPerfect.structureSheafOfRings X.toRingedSpace)
      (ULift.{u} (Fin n)))
    (coproductIsCoproduct
      fun _ : ULift.{u} (Fin n) ↦ unit (StrictlyPerfect.structureSheafOfRings X.toRingedSpace))

/-- A direct summand of a finite free module on a locally Noetherian scheme is coherent. -/
theorem isCoherent_of_isDirectSummandOfFiniteFree (X : Scheme.{u}) [IsLocallyNoetherian X]
    (E : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)
    (hE : StrictlyPerfect.IsDirectSummandOfFiniteFree E) :
    SheafOfModules.IsCoherent E := by
  obtain ⟨n, ⟨ρ⟩⟩ := (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract E).mp hE
  have hfree := isCoherent_finiteFree X n
  have hsm : IsSplitMono ρ.i := IsSplitMono.mk' ⟨ρ.r, ρ.retract⟩
  have hse : IsSplitEpi ρ.r := IsSplitEpi.mk' ⟨ρ.i, ρ.retract⟩
  have : Mono ρ.i := IsSplitMono.mono ρ.i (hf := hsm)
  have : Epi ρ.r := IsSplitEpi.epi ρ.r (hf := hse)
  have : E.IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_epi
      (R := StrictlyPerfect.structureSheafOfRings X.toRingedSpace) ρ.r hfree.isFiniteType
  exact DCAG.SheafOfModules.isCoherent_of_mono
    (M := StrictlyPerfect.finiteFree X.toRingedSpace n) ρ.i

/-- A module isomorphic to a coherent one is coherent. -/
theorem isCoherentStacks_of_iso {Y : Type u} [TopologicalSpace Y]
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {M N : SheafOfModules.{u} R}
    (e : M ≅ N) (h : SheafOfModules.IsCoherent M) :
    SheafOfModules.IsCoherent N :=
  (DCAG.SheafOfModules.coherentModules R).prop_of_iso e h

/-! ### Coherence of the cohomology of a strictly perfect complex -/

/-- On a locally Noetherian scheme, the cohomology of a strictly perfect complex is coherent. -/
theorem isCoherent_homology_of_isStrictlyPerfect (X : Scheme.{u}) [IsLocallyNoetherian X]
    (P : CochainComplex (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) ℤ)
    (hP : StrictlyPerfect.IsStrictlyPerfect P) (n : ℤ) :
    SheafOfModules.IsCoherent (P.homology n) :=
  ObjectProperty.prop_homology
    (fun M : SheafOfModules.{u} (StrictlyPerfect.structureSheafOfRings X.toRingedSpace) ↦
      SheafOfModules.IsCoherent M) P n fun m ↦
      isCoherent_of_isDirectSummandOfFiniteFree X (P.X m) (hP.directSummand m)

end DCAG.AlgebraicGeometry.PerfectCohomology

end
