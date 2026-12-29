/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/VanishingAlongAFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongAFunctor
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOnSites.Cech.ComplexOfAFamily
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplex
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
import Preliminaries.Tags.StacksAttribute

/-!
# Vanishing of the cohomology of a pullback of an injective sheaf along a functor of sites

Let `u : C ⥤ D` be a continuous functor of sites and let `g : Sh(C) → Sh(D)` be the
corresponding morphism of topoi, so that `g⁻¹` is restriction along `u` — this is Sites, Lemma
00XR, which also needs `u` cocontinuous; the statements below are about restriction along `u`
itself and so do not use cocontinuity. Stacks 0D6X asserts that for an injective module `I` on
`D` the pullback `g⁻¹I` has no higher cohomology on any object of `C`.

The proof is the one in the source. For a covering `𝒰 = {U_i → U}` of `C` the image
`u(𝒰) = {u(U_i) → u(U)}` is a covering of `D`, and when `u` preserves the iterated fibre
products of `𝒰` — condition (2) of the definition of a continuous functor of sites, Sites,
Definition 00WV — the two Čech complexes agree, so
`Ȟ^p(𝒰, g⁻¹I) = Ȟ^p(u(𝒰), I)`; this is
`DCAG.CechSite.cechCohomology_isZero_of_isZero_of_functor`. The right-hand side vanishes in
positive degrees because `I` is injective: by Stacks 03FC for a module over a sheaf of rings,
and by Stacks 03AW for an abelian sheaf. Vanishing of the higher Čech cohomology on a cofinal
system of coverings gives vanishing of the higher sheaf cohomology, by Stacks 03F9.

## Main results

* `DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_functor_of_enoughInjectives`:
  the transfer along `u` of the Čech-vanishing criterion of Stacks 03F9 — higher sheaf
  cohomology of a restriction vanishes as soon as the higher Čech cohomology of the *image*
  coverings does.

## Implementation notes

The hypotheses on the system of coverings are those of Stacks 03F9,
`DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero`: a collection `B` of objects
and, for each object, a collection `Cov` of coverings whose iterated fibre products exist and
lie in `B`, cofinal on the objects of `B`. Two hypotheses are added, both of them the content
of condition (2) of Sites, Definition 00WV for the selected coverings: the iterated fibre
products of each image covering exist in `D`, and the comparison maps to them from the images
of the iterated fibre products in `C` are invertible. Nothing is assumed about coverings
outside `Cov`, so `u` is not required to be continuous in the sense of Sites, Definition 00WV
— only Mathlib's `CategoryTheory.Functor.IsContinuous`, which is the conclusion of Sites,
Lemma 00WW, in order for restriction along `u` to land in sheaves at all.

The coefficient universe contains the object and morphism universes of `D`, the morphism
universe of `C` and the covering-index universe, which is the small-site convention of the
source: it is forced by Stacks 03F9 and by Stacks 03AW, each of which needs enough injective
abelian sheaves at the coefficient universe. The object universe of `C` and the universe of
`Ext` remain independent.

## References

* [Stacks Project, Tag 0D6X](https://stacks.math.columbia.edu/tag/0D6X)
* [Stacks Project, Tag 03F9](https://stacks.math.columbia.edu/tag/03F9)
* [Stacks Project, Tag 03AW](https://stacks.math.columbia.edu/tag/03AW)
* [Stacks Project, Tag 03FC](https://stacks.math.columbia.edu/tag/03FC)
* [Stacks Project, Tag 00WV](https://stacks.math.columbia.edu/tag/00WV)
* [Stacks Project, Tag 00XR](https://stacks.math.columbia.edu/tag/00XR)
-/

@[expose] public section

universe a w v v₂ u u₂ x

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

section

variable {C : Type u} [Category.{max v w} C]
  {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [HasSheafify J AddCommGrpCat.{max v w}]
  [HasExt.{x} (Sheaf J AddCommGrpCat.{max v w})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max v w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v w}]
  (u : C ⥤ D) [u.IsContinuous J K]
  (B : Set C)
  (Cov : ∀ U : C, Set { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U })
  (hProducts : ∀ {U : C}
    (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
    E ∈ Cov U → ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
      HasProduct (fun a ↦ Over.mk (E.1.f (i a))))
  (hImageProducts : ∀ {U : C}
    (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
    E ∈ Cov U → ∀ (p : ℕ) (i : Fin (p + 1) → (E.1.map u).I₀),
      HasProduct (fun a ↦ Over.mk ((E.1.map u).f (i a))))

/-- **Stacks 03F9 transported along a functor of sites, without a smallness assumption on
the source site.** This is `sheafCohomology_isZero_of_cechCohomology_isZero_of_functor` resting
on `sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives` instead of on
`sheafCohomology_isZero_of_cechCohomology_isZero`: the homological inputs that smallness of `C`
would supply are hypotheses here. The small étale site of a scheme needs this form, being not
essentially small at the morphism universe of the site. -/
theorem sheafCohomology_isZero_of_cechCohomology_isZero_of_functor_of_enoughInjectives
    (hCovObjects : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U),
      U ∈ B ∧ (∀ i, E.1.X i ∈ B) ∧
        ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
          letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.1.I₀),
            HasProduct (fun a ↦ Over.mk (E.1.f (j a))) := hProducts E hE
          (∏ᶜ (fun a ↦ Over.mk (E.1.f (i a)))).left ∈ B)
    (hCovCofinal : ∀ U ∈ B, ∀ R ∈ J U,
      ∃ (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
        E ∈ Cov U ∧ E.1.sieve₀ ≤ R)
    (hComparison : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U)
      (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
        letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.1.I₀),
          HasProduct (fun a ↦ Over.mk (E.1.f (j a))) := hProducts E hE
        letI : ∀ (q : ℕ) (j : Fin (q + 1) → (E.1.map u).I₀),
          HasProduct (fun a ↦ Over.mk ((E.1.map u).f (j a))) := hImageProducts E hE
        IsIso (cechProductMapOfFunctor u E.1 p i))
    (F : Sheaf K AddCommGrpCat.{max v w})
    (hCech : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U)
      (p : ℕ), 0 < p →
        letI : ∀ (q : ℕ) (j : Fin (q + 1) → (E.1.map u).I₀),
          HasProduct (fun a ↦ Over.mk ((E.1.map u).f (j a))) := hImageProducts E hE
        IsZero (cechCohomology (E.1.map u) F.obj p))
    (U : C) (hU : U ∈ B) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H' ((u.sheafPushforwardContinuous AddCommGrpCat.{max v w} J K).obj F)
      p U) := by
  refine sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives J B Cov
    hProducts hCovObjects hCovCofinal
    ((u.sheafPushforwardContinuous AddCommGrpCat.{max v w} J K).obj F) ?_ U hU p hp
  intro V E hE q hq
  let := hProducts E hE
  let := hImageProducts E hE
  exact cechCohomology_isZero_of_isZero_of_functor u E.1 F.obj
    (fun n i ↦ hComparison E hE n i) q (hCech E hE q hq)

end

/-! ### Coefficients in a sheaf of rings, not assumed commutative

The same vanishing for an arbitrary site `(D, K)` with a sheaf of rings `O : Sheaf K RingCat`,
not assumed commutative; a ringed site is the case
`O = DCAG.SheafOfModules.Tensor.ringSheaf Y.O`. -/

end DCAG.CechSite
