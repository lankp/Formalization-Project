/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Degrees/DimensionLayerStructureSheafClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Multiplicity
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import Preliminaries.SheavesOfModules.Colimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.GenericStalk
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.SubobjectChains
public import SchemeTheory.CohomologyOfSchemes.FullSupport.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The class of a coherent module in a dimension layer is the class of a sum of structure sheaves

Let `(S, δ)` be a base situation with a dimension function, let `X` be a scheme locally of finite
type over `S`, and let `k ∈ ℤ`. Tag 02S9 asserts that the two homomorphisms

`Z_k(X) ⟶ K₀(Coh_{≤k}(X)/Coh_{≤k-1}(X))` and `K₀(Coh_{≤k}(X)/Coh_{≤k-1}(X)) ⟶ Z_k(X)`

are mutually inverse. One composite is the identity unconditionally
(`DCAG.Chow.dimensionLayerCycleHom_comp_cycleDimensionLayerHom`); the remaining content is that
for a coherent module `F` of support dimension at most `k` the class of `F` in the layer is the
class of the locally finite direct sum `⨁_ξ 𝒪_{Z_ξ}^{⊕ m_ξ}` attached to the cycle
`[F]_k = ∑ m_ξ [Z_ξ]`. That assertion is
`DCAG.Chow.DimensionLayerClassIsStructureSheafSum`, and it is proved here for a Noetherian
scheme.

It is an assertion about *classes in the Grothendieck group*, not about objects. The stronger
assertion `DCAG.Chow.DimensionLayerIsStructureSheafSum`, that `F` and that direct sum become
isomorphic in the layer, is false: on `X = Spec k[t]` over `S = Spec k` with `δ = dim` and `k = 0`
every nonzero coherent module has support of delta-dimension `0`, so `Coh_{≤-1}(X) = 0` and the
localization functor onto the layer is an equivalence; for `F = 𝒪_X/(t²)` the cycle is `2[(t)]`
and the direct sum is `(𝒪_X/(t))^{⊕2}`, and a module of length two over a discrete valuation ring
is not the square of the residue field. The two classes in `K₀` agree all the same, which is all
the two homomorphisms of Tag 02S9 see.

## Implementation notes

An object of `Coh_{≤k}(X)` is determined by its underlying `𝒪_X`-module, the coherence and the
dimension bound being propositions; `DCAG.Chow.dimLE_ext` records that, so a statement about
objects of the layer can be made into a statement about `𝒪_X`-modules, which is the shape the
dévissage engine of Stacks 01YG consumes.

The dimension bound on an object of `Coh_{≤k}(X)` is equivalent to the pointwise bound
`relativeDimension ≤ k` on the support, by
`DCAG.Chow.schemeDeltaDimension_reducedSupport_le_iff`, and in that form it is inherited by sub-
and quotient modules from the containment of supports. The bound itself is read off as
`(DCAG.Chow.dimLEObj C f k M hc h).property`, which carries the coherence witness it was built
from and therefore needs no instance to be found again.

Short exactness is transported between `Coh_{≤k}(X)` and all `𝒪_X`-modules along the two
inclusions, which are fully faithful: forwards by exactness of the inclusion of a Serre
subcategory, backwards by `CategoryTheory.ShortExact.reflects_shortExact_of_faithful`.

The comparison of `i_*𝒪_Z` with the structure sheaf of the integral closed subscheme attached to
`ξ` goes through the ideal sheaves: `Scheme.Hom.ker i` has support the closure of `ξ`, and its
subscheme is reduced because it is isomorphic to the integral scheme `Z`, so
`Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme` identifies it with
`DCAG.Chow.integralComponentAt ξ`; the two closed immersions with equal ideal sheaf differ by an
isomorphism, along which the structure sheaf is carried to the structure sheaf.

## What is not proved

`DCAG.Chow.DimensionLayerClassIsStructureSheafSum` is proved here only for a Noetherian
scheme, and the five declarations of this file that register Tag 02S9 carry `[IsNoetherian X]`
accordingly: that is an *added hypothesis*, since the tag asks only that `X` be locally of finite
type over the base. Over such a scheme the filtration of Stacks 01YF is unavailable, and the
source argues instead with the locally finite direct sum `⨁_{p ≥ 0} F^p` of the terms of a
filtration spread out from the stalks at the generic points of the support.

**All but one step of that argument is proved, with no Noetherian hypothesis.**

* `DCAG.Chow.of_eq_natCoproduct_cokernel_of_filtration`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerTelescope`, is the telescope: for a
  decreasing sequence of coherent modules with locally finite supports of delta-dimension at most
  `k`, the class of the zeroth term is the class of the direct sum of the successive quotients.
* `DCAG.Chow.of_eq_natCoproduct_adicGraded`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerAdicFiltration`, feeds the ideal-adic
  filtration `F ⊇ J·F ⊇ J²·F ⊇ …` of the ideal sheaf `J` of the support into it and concludes
  `[F] = [⨁_{p ≥ 0} J^p·F / J^{p+1}·F]`.
* `DCAG.Chow.exists_free_comparison_near_genericPoint`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.GenericFreeComparison`, is **Stacks 01YE over a
  locally Noetherian scheme**: the source's choice of a power of an ideal sheaf needs one
  exponent valid over the whole of `Z`, hence `Z` quasi-compact, and is replaced by Stacks 0FD0,
  which holds over a locally Noetherian scheme. The two comparison maps it produces are not
  claimed to be monomorphisms, which the dévissage of a layer does not need.
* `DCAG.Chow.dimensionLayerClassMemRange_of_stalkKilled`, in
  `StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerGenericDevissage`, is the dévissage
  itself: **a coherent module whose stalk at every point of delta-dimension `k` in its support is
  annihilated by the maximal ideal there has its class in the image of `Z_k(X) → K₀`**, over a
  scheme merely locally of finite type over the base. The locally finite direct sums of the
  comparison modules and of the structure sheaves are assembled, and the two induced morphisms
  are invertible near every point of delta-dimension `k` because near such a point only one
  summand survives (`DCAG.Chow.exists_isIso_restrict_sigmaι`); their kernels and cokernels
  therefore lie in `Coh_{≤k-1}(X)`.

**What is left is one implication.** The graded pieces of the ideal-adic filtration are annihilated
by `J`, with no quasi-compactness (`smul_top_cokernel_idealPowStep_of_isLocallyNoetherian` in
`DCAG.AlgebraicGeometry.IrreducibleDevissage`), so their direct sum is annihilated by `J` as
well. Turning that into the hypothesis of `DCAG.Chow.dimensionLayerClassMemRange_of_stalkKilled`
needs the stalk of `J` at a point `ξ` of delta-dimension `k` of `supp F` to be the *whole* maximal
ideal of `𝒪_{X, ξ}` — equivalently that the local ring at `ξ` of the reduced induced structure on
`supp F` is a field, which it is, `ξ` being the generic point of an irreducible component of a
reduced scheme. The field statement itself is available as
`AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents`; what is absent is the
identification of the stalk of the ideal sheaf of a closed subscheme with the kernel of the stalk
map of its closed immersion, which is what carries a section-level annihilation to a germ-level
one. For that reason the five declarations below carry the Noetherian hypothesis.

## References

* [Stacks Project, Tag 02S9](https://stacks.math.columbia.edu/tag/02S9)
* [Stacks Project, Tag 02MU](https://stacks.math.columbia.edu/tag/02MU)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02QX](https://stacks.math.columbia.edu/tag/02QX)
* [Stacks Project, Tag 02S8](https://stacks.math.columbia.edu/tag/02S8)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Supports along monomorphisms and epimorphisms -/

variable {X : Scheme.{u}}

/-- **A monomorphism of `𝒪_X`-modules does not enlarge the support.** A monomorphism of sheaves of
modules is injective on every stalk, so a nonzero element of a stalk of the source gives a nonzero
element of the corresponding stalk of the target. -/
theorem supp_subset_of_mono {F G : X.Modules} (u : F ⟶ G) [Mono u] :
    SheafOfModules.supp F ⊆ SheafOfModules.supp G := by
  have hm : @Mono (_root_.SheafOfModules.{u} X.ringCatSheaf) inferInstance F G u :=
    ⟨fun g h hcomp => (‹Mono u›).right_cancellation g h hcomp⟩
  have hms : Mono ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map u) :=
    CategoryTheory.preserves_mono_of_preservesLimit
      (_root_.SheafOfModules.toSheaf X.ringCatSheaf) u
  have hst := (TopCat.Presheaf.mono_iff_stalk_mono
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map u)).mp hms
  intro x hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map u).hom) a, fun hz => ha ?_⟩
  exact ((AddCommGrpCat.mono_iff_injective _).mp (hst x)) (hz.trans (map_zero _).symm)

/-- An epimorphism of `𝒪_X`-modules is surjective on every stalk: an epimorphism of sheaves of
modules is locally surjective on the underlying abelian sheaves, which is surjectivity on
stalks. -/
private theorem epi_stalk_surjective {F G : X.Modules} (u : F ⟶ G) [Epi u] (x : X) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf u))) := by
  have hloc : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of X))
      ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map u).hom :=
    @_root_.SheafOfModules.isLocallySurjective_toSheaf_of_epi (Opens (TopCat.of X)) _
      (Opens.grothendieckTopology (TopCat.of X)) X.ringCatSheaf _ _ F G u ‹Epi u›
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hloc x

/-- **An epimorphism of `𝒪_X`-modules does not enlarge the support.** It is surjective on every
stalk, so a stalk of the target is a quotient of the corresponding stalk of the source and is zero
as soon as that one is. -/
theorem supp_subset_of_epi {F G : X.Modules} (u : F ⟶ G) [Epi u] :
    SheafOfModules.supp G ⊆ SheafOfModules.supp F := by
  intro x hx
  have hG : Nontrivial (G.presheaf.stalk x) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk G x).mp hx
  by_contra hF
  have hF' : ¬ Nontrivial (F.presheaf.stalk x) := fun h =>
    hF ((SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mpr h)
  have hFsub : Subsingleton (F.presheaf.stalk x) := not_nontrivial_iff_subsingleton.mp hF'
  have hsurj := epi_stalk_surjective u x
  have hGsub : Subsingleton (G.presheaf.stalk x) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨c, hc⟩ := hsurj (a - b)
    have hc0 : c = 0 := hFsub.elim c 0
    rw [hc0] at hc
    have hdiff : (0 : G.presheaf.stalk x) = a - b := by
      rw [← hc]
      exact (map_zero _).symm
    exact sub_eq_zero.mp hdiff.symm
  exact (not_nontrivial_iff_subsingleton.mpr hGsub) hG

/-! ### The structure sheaf of an integral closed subscheme -/

/-- The comparison map from the structure sheaf of the target to the direct image of the structure
sheaf of the source is an isomorphism for an isomorphism of schemes: it is an isomorphism on
sections over every open. -/
theorem isIso_unitToPushforwardObjUnit_of_isIso {Z W : Scheme.{u}} (e : Z ⟶ W) [IsIso e] :
    IsIso (_root_.SheafOfModules.unitToPushforwardObjUnit e.toRingCatSheafHom) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  change IsIso (((forget₂ CommRingCat RingCat) ⋙ forget₂ RingCat Ab).map (e.app U))
  infer_instance

end DCAG.Chow

end
