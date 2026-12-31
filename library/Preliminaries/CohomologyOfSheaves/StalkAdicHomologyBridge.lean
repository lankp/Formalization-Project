/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StalkAdicHomologyBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Mathlib.RingTheory.Finiteness.Quotient
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Mathlib.Tactic
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.RightKanExtension
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Killing the homology of a complex at a point from its adic reductions

Let `A` be a Noetherian local ring, `I ⊆ A` a proper ideal and `K` a pseudo-coherent object of
`D(A)`. If `Hⁱ(K ⊗ᴸ_A A/I^t)` vanishes for every `t`, then `Hⁱ(K)` vanishes: the Mittag--Leffler
and completion theorem identifies `AdicCompletion I (Hⁱ(K))` with the inverse limit of those
modules, and a finite module over a Noetherian local ring with vanishing `I`-adic completion is
zero.

For a point `z` of a scheme `W` the same conclusion is reached from vanishing of the
*cohomology sheaves* of the sheaf-level derived tensor products `K ⊗ᴸ_{𝒪_W} 𝓖_t`, once the
stalk at `z` of the sheaf-level derived tensor product is identified with the derived tensor
product over `𝒪_{W,z}`, and once the stalks of the `𝓖_t` are identified with the `𝒪_{W,z}/I^t`.

## Main results

* `AlgebraicGeometry.isZero_homology_derivedStalk_of_isZero_homology`: the stalk at `z` of a
  vanishing cohomology sheaf vanishes.
* `AlgebraicGeometry.isPseudoCoherent_derivedStalk_of_finite_stalk_homology`: over a Noetherian
  stalk ring, `K_z` is pseudo-coherent as soon as the cohomology sheaves of `K` vanish in large
  degrees and all have finite stalks at `z`.

## Implementation notes

*The model of the derived categories.* Everything is read at `HasDerivedCategory.standard`,
activated as a local instance. That is forced on the ring side: both
`CochainComplex.DerivedTensor.DerivedTensorProduct` and
`DCAG.PseudoCoherence.IsPseudoCoherent` are stated at that model, and a statement proved
for one model says nothing about another. On the sheaf side it is the model
`AlgebraicGeometry.fourierMukai` and the bands of [Stacks, Tag 0FZ9] are stated at, so no
comparison of models is needed anywhere below.

*The two derived tensor products, and the hypothesis relating them.* Neither derived tensor
product is canonical in the statements below: the ring-level one is the structure
`CochainComplex.DerivedTensor.DerivedTensorProduct 𝒪_{W,z}` that the Mittag--Leffler and
completion theorem consumes, and the sheaf-level one is an arbitrary bifunctor `T` on
`D(𝒪_W)` — the shape in which [Stacks, Tag 06YU] supplies it, and the shape
`AlgebraicGeometry.SheafOfModules.hasTorAmplitudeIn_iff_forall_stalk` already takes it. The
isomorphism

`((T.obj E).obj F)_z ≅ E_z ⊗ᴸ_{𝒪_{W,z}} F_z`

between the stalk of the sheaf-level derived tensor product and the ring-level one is therefore
a hypothesis, the derived form of [Stacks, Tag 01CB]; it is quantified over both of its
arguments and mentions no interval, no vanishing and no particular complex. It is the same
hypothesis `AlgebraicGeometry.SheafOfModules.hasTorAmplitudeIn_iff_forall_stalk` carries, with
the stalk-level bifunctor pinned to the one of the `DerivedTensorProduct` structure rather than
left arbitrary.

*How much of that hypothesis is genuinely needed.* Only its underived form. If `P` is a K-flat
complex of `𝒪_W`-modules and `Tot` computes the sheaf-level derived tensor product of `P` with
an arbitrary complex `L` — which is what [Stacks, Tag 06YU] provides, the left factor alone
being K-flat — then the derived comparison follows from the single isomorphism of complexes of
`𝒪_{W,z}`-modules

`Tot_z ≅ Tot(P_z ⊗_{𝒪_{W,z}} L_z)`.

The two remaining ingredients are discharged: the stalk of a K-flat complex is K-flat
(`AlgebraicGeometry.kFlat_modulesStalkFunctor`, the stalk criterion of [Stacks, Tag 06YB]), and
a K-flat left factor computes a packaged ring-level derived tensor product against an arbitrary
right factor (`CochainComplex.DerivedTensor.OneSided.nonempty_comparisonLeft_of_kFlat`), which
is what allows the right factor `𝒪_{W,z}/I^t` — not flat — to be fed to the comparison.

*What is proved outright.* The ring-level statement, which is where the mathematics is: the
limit of a pointwise zero inverse system is zero, so the completion of `Hⁱ(K)` vanishes, and a
finite module over a Noetherian local ring is Hausdorff for any proper ideal
(`IsHausdorff.of_isLocalRing`), so it injects into its completion. Finiteness of `Hⁱ(K)` is the
Noetherian characterisation of pseudo-coherence. On the sheaf side what is proved outright is
the passage between the cohomology sheaves of `K` and the homology of `K_z`, which is the
comparison `CategoryTheory.Functor.mapDerivedCategoryHomologyIso` for the exact stalk functor.

## References

* [Stacks Project, Tag 0EGV](https://stacks.math.columbia.edu/tag/0EGV)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {W : Scheme.{u}} (z : W)

/-- **The stalk of a vanishing cohomology sheaf vanishes.** If the `i`-th cohomology sheaf of an
object `X` of `D(𝒪_W)` is zero, then the `i`-th homology of its stalk `X_z` over `𝒪_{W,z}` is
zero. -/
theorem isZero_homology_derivedStalk_of_isZero_homology
    (X : DerivedCategory W.Modules) (i : ℤ)
    (hX : IsZero ((DerivedCategory.homologyFunctor W.Modules i).obj X)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (W.presheaf.stalk z)) i).obj
      ((derivedStalkFunctor z).obj X)) :=
  (Functor.map_isZero (DCAG.ModuleSkyscraper.modulesStalkFunctor W z) hX).of_iso
    (((DCAG.ModuleSkyscraper.modulesStalkFunctor W z).mapDerivedCategoryHomologyIso i).app X)

/-- **Pseudo-coherence of a stalk from finiteness of the stalks of the cohomology sheaves.** If
the cohomology sheaves of `K` vanish in all large degrees and each has a finite stalk at `z`
over the Noetherian ring `𝒪_{W,z}`, then `K_z` is a pseudo-coherent object of
`D(𝒪_{W,z})`. -/
theorem isPseudoCoherent_derivedStalk_of_finite_stalk_homology
    [IsNoetherianRing (W.presheaf.stalk z)] (K : DerivedCategory W.Modules)
    (hbdd : ∃ b : ℤ, ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor W.Modules i).obj K))
    (hfin : ∀ i : ℤ, Module.Finite (W.presheaf.stalk z)
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor W z).obj
        ((DerivedCategory.homologyFunctor W.Modules i).obj K))) :
    DCAG.PseudoCoherence.IsPseudoCoherent ((derivedStalkFunctor z).obj K) := by
  refine ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    ((derivedStalkFunctor z).obj K) 0 (W.presheaf.stalk z)).2.1).mpr ⟨?_, fun i => ?_⟩
  · obtain ⟨b, hb⟩ := hbdd
    exact ⟨b, fun i hi => isZero_homology_derivedStalk_of_isZero_homology z K i (hb i hi)⟩
  · have : Module.Finite (W.presheaf.stalk z)
        ((DerivedCategory.homologyFunctor W.Modules i ⋙
          DCAG.ModuleSkyscraper.modulesStalkFunctor W z).obj K) := hfin i
    exact Module.Finite.equiv
      (((DCAG.ModuleSkyscraper.modulesStalkFunctor W z).mapDerivedCategoryHomologyIso
        i).app K).toLinearEquiv.symm

end AlgebraicGeometry

end
