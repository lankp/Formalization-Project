/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/CohenMacaulayRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.MoreOnAlgebra.Reflexive
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth

/-!
# The stalks of a quasi-coherent module with full support

Let `F` be a quasi-coherent module on a scheme `X` whose support is `X`. Then the support of each
stalk `F_x` is the whole of `Spec 𝒪_{X,x}`: a prime `q` of `𝒪_{X,x}` is the image of a point `y ⤳ x`
under `Spec 𝒪_{X,x} ⟶ X`, the localization of `F_x` at `q` is the stalk `F_y`, and `F_y ≠ 0`.

## Main results

* `AlgebraicGeometry.support_stalk_eq_univ_of_supp_eq_univ`: a module with full support has stalks
  whose support is the whole spectrum of the local ring.

## References

* [Stacks Project, Tag 0B3K](https://stacks.math.columbia.edu/tag/0B3K)
* [Stacks Project, Tag 01J7](https://stacks.math.columbia.edu/tag/01J7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry

/-! ### Support of the stalks of a module with full support -/

variable {X : Scheme.{u}}

/-- **The stalks of a module with full support have full support.** If every stalk of `F` is
nonzero then, at each point `x`, every prime of `𝒪_{X,x}` lies in the support of `F_x`: the
prime is the image of a point `y ⤳ x` under `Spec 𝒪_{X,x} ⟶ X` ([Stacks, Tag 01J7]) and the
localization of `F_x` at it is the stalk `F_y`, which is nonzero. -/
public theorem support_stalk_eq_univ_of_supp_eq_univ (F : X.Modules) [F.IsQuasicoherent]
    (hsupp : _root_.SheafOfModules.supp F = Set.univ) (x : X) :
    Module.support (X.presheaf.stalk x) (F.presheaf.stalk x) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro q
  obtain ⟨y, hyx, rfl⟩ : ∃ (y : X) (hyx : y ⤳ x),
      PrimeSpectrum.comap (X.presheaf.stalkSpecializes hyx).hom
        (IsLocalRing.closedPoint (X.presheaf.stalk y)) = q := by
    have hyx : X.fromSpecStalk x q ⤳ x := by
      have hmem : X.fromSpecStalk x q ∈ Set.range (X.fromSpecStalk x) := ⟨q, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at hmem
    refine ⟨X.fromSpecStalk x q, hyx, (X.fromSpecStalk x).isEmbedding.injective ?_⟩
    change (Spec.map (X.presheaf.stalkSpecializes hyx) ≫ X.fromSpecStalk x)
      (IsLocalRing.closedPoint (X.presheaf.stalk (X.fromSpecStalk x q))) = _
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.fromSpecStalk_closedPoint
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    (X.presheaf.stalkSpecializes hyx).hom.toAlgebra
  let := DCAG.ModuleStalkSpecialization.stalkModule F x
  let := DCAG.ModuleStalkSpecialization.stalkModule F y
  let := DCAG.ModuleStalkSpecialization.stalkSpecializesModule F hyx
  have hloc : IsLocalizedModule
      (PrimeSpectrum.comap (X.presheaf.stalkSpecializes hyx).hom
        (IsLocalRing.closedPoint (X.presheaf.stalk y))).asIdeal.primeCompl
      (DCAG.ModuleStalkSpecialization.stalkSpecializesₗ F hyx) :=
    DCAG.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes F hyx
  exact Module.mem_support_iff.mpr ((IsLocalizedModule.iso _
    (DCAG.ModuleStalkSpecialization.stalkSpecializesₗ F hyx)).toEquiv.nontrivial_congr.mpr
      ((_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk F y).mp (hsupp ▸ Set.mem_univ y)))

end AlgebraicGeometry

end
