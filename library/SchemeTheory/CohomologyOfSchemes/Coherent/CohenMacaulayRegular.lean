/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/CohenMacaulayRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.MoreOnAlgebra.Reflexive
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MaximalCohenMacaulay
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact

/-!
# Cohen–Macaulay coherent modules on a regular scheme

On a regular scheme a coherent module is Cohen–Macaulay with support the whole space exactly
when it is finite locally free of positive rank at every point.  This is
[Stacks, Tag 0B3K].

Both directions are stalkwise, and over a regular local ring `R` they are the two halves of the
relation between maximal Cohen–Macaulayness and freeness.  If every Serre condition holds at a
point and the support of the stalk is the whole of `Spec R`, then the support dimension of the
stalk is `dim R`, so its depth is `dim R` as well and the stalk is maximal Cohen–Macaulay, hence
free ([Stacks, Tag 00NT]).  Conversely a finite free module has the depth of the ring, which for
a regular local ring is `dim R` ([Stacks, Tag 00NQ]), and that dominates the support dimension,
so every Serre condition holds.

## Main results

* `AlgebraicGeometry.support_stalk_eq_univ_of_supp_eq_univ`: a module with full support has
  stalks whose support is the whole spectrum of the local ring.

## Implementation notes

The support of the sheaf is `SheafOfModules.supp`, the set of points with nonzero stalk; full
support is therefore the statement that every stalk is nonzero.  Passing from that to
`Module.support R_x F_x = Set.univ` is the one genuinely geometric step: a prime `q` of `𝒪_{X,x}`
is the image of a point `y ⤳ x` under `Spec 𝒪_{X,x} ⟶ X`, the localization of `F_x` at `q` is
the stalk `F_y`, and `F_y ≠ 0`.

Positivity of the fibre rank is read off the stalk: for a module of finite type with free stalk
the fibre rank is the rank of the stalk
(`AlgebraicGeometry.Scheme.Modules.fiberRank_eq_finrank_stalk`), so it is positive exactly when
the stalk is nonzero.

Serre's condition is `AlgebraicGeometry.SheafHasPropertySk`, which is stated in the stalk module
structure of [Stacks, Tag 01CB]; the pointwise work happens in the structure instance search
finds, and the two transports are
`DCAG.AlgebraicGeometry.ReflexiveModules.sheafHasPropertySk_of_forall` and
`min_supportDim_le_depth_of_sheafHasPropertySk`.

## References

* [Stacks Project, Tag 0B3K](https://stacks.math.columbia.edu/tag/0B3K)
* [Stacks Project, Tag 0343](https://stacks.math.columbia.edu/tag/0343)
* [Stacks Project, Tag 00NQ](https://stacks.math.columbia.edu/tag/00NQ)
* [Stacks Project, Tag 00NT](https://stacks.math.columbia.edu/tag/00NT)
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
