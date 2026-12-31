/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Noetherian/CoherentModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.Coherence
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Coherent modules on a locally Noetherian scheme are pseudo-coherent

Let `X` be a locally Noetherian scheme and `ℱ` a coherent `𝒪_X`-module. Then `ℱ[0]` is
`m`-pseudo-coherent for every `m`. The proof is by induction on syzygies: locally, `ℱ` is a quotient
of a finite free module with coherent kernel.

## Main results

* `AlgebraicGeometry.isPseudoCoherentFrom_singleFunctor_zero_finiteFree`
* `AlgebraicGeometry.isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent`

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01Y0](https://stacks.math.columbia.edu/tag/01Y0)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08CD](https://stacks.math.columbia.edu/tag/08CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

namespace AlgebraicGeometry

universe d u

/-- A finite free module in degree zero is `m`-pseudo-coherent for every `m`. -/
public theorem isPseudoCoherentFrom_singleFunctor_zero_finiteFree {Y : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} Y)] (n : ℕ) (m : ℤ) :
    RingedSpace.IsPseudoCoherentFrom
      ((DerivedCategory.singleFunctor (OXMod.{u, u} Y) 0).obj (finiteFree Y n)) m :=
  ((RingedSpace.isPseudoCoherent_Q_obj_of_isStrictlyPerfect
      (isStrictlyPerfect_single
        ((isDirectSummandOfFiniteFree_iff_retract (finiteFree Y n)).mpr
          ⟨n, ⟨Retract.refl _⟩⟩) 0)).isPseudoCoherentFrom m).of_iso
    ((DerivedCategory.singleFunctorIsoCompQ (OXMod.{u, u} Y) 0).app (finiteFree Y n)).symm

attribute [local instance] HasDerivedCategory.standard

/-- Let `q : 𝒪_Y^n ⟶ G` be an epimorphism. If the kernel of `q` is `m + 1`-pseudo-coherent, then `G`
is `m`-pseudo-coherent. -/
private theorem isPseudoCoherentFrom_singleFunctor_zero_of_epi_finiteFree {Y : RingedSpace.{u, u}}
    {G : OXMod.{u, u} Y} {n : ℕ} (q : finiteFree Y n ⟶ G) [hq : Epi q] (m : ℤ)
    (hk : RingedSpace.IsPseudoCoherentFrom (X := Y)
      ((DerivedCategory.singleFunctor (OXMod.{u, u} Y) 0).obj (kernel q)) (m + 1)) :
    RingedSpace.IsPseudoCoherentFrom (X := Y)
      ((DerivedCategory.singleFunctor (OXMod.{u, u} Y) 0).obj G) m := by
  have hSE : (ShortComplex.kernelSequence q).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact q
      mono_f := inferInstance
      epi_g := hq }
  exact RingedSpace.isPseudoCoherentFrom_obj₃_of_distinguished m hSE.singleTriangle
    hSE.singleTriangle_distinguished hk
    (isPseudoCoherentFrom_singleFunctor_zero_finiteFree (Y := Y) n m)

/-- Let `F` be a coherent module on a locally Noetherian scheme. The kernel of a morphism from a
finite free module to the restriction of `F` to an open subscheme is coherent. -/
private theorem isCoherent_kernel_of_finiteFree {X : Scheme.{u}} [IsLocallyNoetherian X]
    {F : OXMod.{u, u} X.toRingedSpace} (hF : SheafOfModules.IsCoherent F)
    (W : Opens X.toRingedSpace.carrier) {n : ℕ}
    (q : finiteFree (X.toRingedSpace.restrict W.isOpenEmbedding) n ⟶
      (RingedSpace.restrictModules X.toRingedSpace W).obj F) :
    SheafOfModules.IsCoherent (kernel q) := by
  have hNW : IsLocallyNoetherian (Scheme.Opens.toScheme (X := X) W) :=
    isLocallyNoetherian_of_isOpenImmersion (Scheme.Opens.ι (X := X) W)
  have hGc : SheafOfModules.IsCoherent
      ((RingedSpace.restrictModules X.toRingedSpace W).obj F) :=
    DCAG.AlgebraicGeometry.PerfectCohomology.isCoherentStacks_of_iso
      ((AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X W).app F).symm
      (Modules.isCoherent_restrict (M := F) (hM := hF) W)
  have hff : SheafOfModules.IsCoherent
      (finiteFree (X.toRingedSpace.restrict W.isOpenEmbedding) n) :=
    DCAG.AlgebraicGeometry.PerfectCohomology.isCoherent_finiteFree
      (Scheme.Opens.toScheme (X := X) W) n
  exact DCAG.SheafOfModules.isCoherent_kernel q

/-- The induction in the proof of `isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent`: a
coherent module is `-k`-pseudo-coherent for all `k`. -/
private theorem isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent_aux :
    ∀ (k : ℕ) (X : Scheme.{u}) (_ : IsLocallyNoetherian X)
      (F : OXMod.{u, u} X.toRingedSpace), SheafOfModules.IsCoherent F →
      RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace)
        ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F)
        (-(k : ℤ)) := by
  intro k
  induction k with
  | zero =>
    intro X hX F hF
    simp only [Nat.cast_zero, neg_zero]
    exact RingedSpace.isPseudoCoherentFrom_singleFunctor_zero_of_isFiniteType
      (X := X.toRingedSpace) F hF.isFiniteType
  | succ k ih =>
    intro X hX F hF
    refine RingedSpace.isPseudoCoherentFrom_of_local_restrict (X := X.toRingedSpace) _ _
      fun x ↦ ?_
    obtain ⟨W, hxW, n, q, hq⟩ :=
      RingedSpace.exists_epi_finiteFree_of_isFiniteType (X := X.toRingedSpace) F
        hF.isFiniteType x
    refine ⟨W, hxW, ?_⟩
    have hNW : IsLocallyNoetherian (Scheme.Opens.toScheme (X := X) W) :=
      isLocallyNoetherian_of_isOpenImmersion (Scheme.Opens.ι (X := X) W)
    have hmain := isPseudoCoherentFrom_singleFunctor_zero_of_epi_finiteFree q (hq := hq)
      (-(k : ℤ) - 1) (by
        rw [sub_add_cancel]
        exact ih (Scheme.Opens.toScheme (X := X) W) hNW (kernel q)
          (isCoherent_kernel_of_finiteFree hF W q))
    refine (hmain.of_iso
      (RingedSpace.derivedRestrictSingleFunctorIso (X := X.toRingedSpace) W 0 F).symm).mono ?_
    push_cast
    lia

/-- On a locally Noetherian scheme, a coherent module in degree zero is `m`-pseudo-coherent for
every `m`. -/
public theorem isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent (X : Scheme.{u})
    [IsLocallyNoetherian X] (F : OXMod.{u, u} X.toRingedSpace)
    (hF : SheafOfModules.IsCoherent F) (m : ℤ) :
    RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F) m :=
  (isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent_aux (-m).toNat X inferInstance F
    hF).mono (by lia)

end AlgebraicGeometry

end
