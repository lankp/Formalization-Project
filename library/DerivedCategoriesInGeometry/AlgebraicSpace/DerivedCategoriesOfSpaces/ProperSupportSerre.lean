/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperSupportSerre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentAdicSystem
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteEpi
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentCompletionFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse

/-!
# Extensions, images, cokernels and the Serre subcategory of modules with proper support

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type.  **Stacks 0CZK** collects the closure properties of the condition "the support is proper
over `Y`" of Stacks 0CZD: part (1) says that the condition passes to a direct sum, to an
extension, to the image and the cokernel of a map, and to a quotient; part (2) says that the
coherent `𝒪_X`-modules satisfying it form a Serre subcategory of `Coh(𝒪_X)`.

The direct sum clause is
`AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_sectionwiseSplit` and the quotient clause
is `AlgebraicGeometry.Space.hasProperSupport_of_epi`.  This file supplies the three remaining
clauses of part (1) and the whole of part (2).

## Main results

* `AlgebraicGeometry.Space.isProperOver_empty`: the empty subset of the point set is proper
  over the base.

## Implementation notes

**The extension clause needs no finiteness at all.**  `HasProperSupport` carries closedness of
the support as an existential witness, and closedness is the one thing a containment of
supports does not give; that is why the clauses of part (1) were held up on the finite type
closure of Properties of Spaces, Section 66.30 (Stacks 05VR).  For an extension the obstruction
disappears, exactly as it does for a direct sum: the support of the middle term of a short exact
sequence is *contained* in the union of the supports of the outer terms
(`AlgebraicGeometry.Space.supportOfSheaf_middle_subset_union`) and *contains* each of them, the
first inclusion of the outer terms being a monomorphism and the second projection a local
surjection (both halves of Stacks 04KB).  So the support of the extension is the union of two
supports already known to be closed, and Stacks 0CZH finishes.

**The cokernel and the image are quotients.**  The cokernel of `u : F ⟶ G` is a quotient of `G`
and the image of `u` is a quotient of `F` — the latter through
`CategoryTheory.Abelian.coimage`, which is literally `cokernel (kernel.ι u)`, and the canonical
isomorphism `CategoryTheory.Abelian.coimageIsoImage`.  Both clauses are therefore the quotient
clause `AlgebraicGeometry.Space.hasProperSupport_of_epi`, which asks finite type of the module
being divided and nothing of the other one.  Accordingly the cokernel clause hypothesizes
proper support of `G` only and the image clause proper support of `F` only, where Stacks 0CZK
assumes it of both; each is the source's statement with the unused half of its hypothesis
dropped.

**Part (2) is stated without the locally Noetherian hypothesis on `Y`.**  In the source that
hypothesis is what makes `Coh(𝒪_X)` abelian — Stacks 07UC, reached through the identification
of coherence with quasi-coherence plus finite type over a locally Noetherian space.  In this
tree `AlgebraicGeometry.Space.IsCoherent` carries the sectionwise coherence condition of
Stacks 03DL(8) directly, so the abelian structure is available with no hypothesis at all:
see the module documentation of
`AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian`, which
lands Stacks 07UC in that generality.  Carrying the hypothesis here would therefore be dead
weight, and the statement below specializes to Stacks 0CZK part (2) when `Y` is locally
Noetherian.

The abelian structure is introduced by a `let` in the statement, since
`CategoryTheory.ObjectProperty.IsSerreClass` is stated for an abelian ambient category and
`AlgebraicGeometry.Space.coherentModules_abelian_of_closure` is deliberately not an instance.
The Serre class itself is the object property
`AlgebraicGeometry.Space.isCoherentProperOver` already used to cut out the source of equation
76.42.5.1 in `StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicSystemProperSupport`; no new
predicate is introduced.

Part (2) is proved through Stacks 02MP,
`CategoryTheory.ObjectProperty.isSerreClass_iff_prop_X₂_of_exact`, which reduces a Serre class
to one exactness condition together with nonemptiness.  The nonempty witness is the zero
module, whose support is empty; the exactness condition is run in the ambient category of all
`𝒪_X`-modules, where the kernel of `T.X₂ ⟶ T.X₃` is a quotient of `T.X₁` by exactness, has
proper support by the quotient clause, and bounds the support of `T.X₂` together with the support
of `T.X₃` by
`AlgebraicGeometry.Space.supportOfSheaf_subset_union_kernel`.  Closedness of the support of
`T.X₂` is free there because a coherent module is of finite type.

## References

* [Stacks Project, Tag 0CZK](https://stacks.math.columbia.edu/tag/0CZK)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZE](https://stacks.math.columbia.edu/tag/0CZE)
* [Stacks Project, Tag 0CZH](https://stacks.math.columbia.edu/tag/0CZH)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 07UC](https://stacks.math.columbia.edu/tag/07UC)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks Project, Tag 02MP](https://stacks.math.columbia.edu/tag/02MP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The empty support -/

/-- **The empty subset of the point set of `X` is proper over `Y`.**  It is the union of the
empty family of closed subsets proper over `Y`, so Stacks 0CZH applies to it; the comparison
with that union is Stacks 0CZE. -/
theorem isProperOver_empty (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f) :
    IsProperOver B S hS hX hY f hf (∅ : Set (points B S hS X)) isClosed_empty := by
  refine isProperOver_of_subset B S hS hX hY f hf ∅
    (⋃ _ : Fin 0, (∅ : Set (points B S hS X))) isClosed_empty
    (isClosed_iUnion_of_finite fun _ => isClosed_empty) (Set.empty_subset _) ?_
  exact isProperOver_iUnion B S hS hX hY f hf (fun _ : Fin 0 => ∅)
    (fun _ => isClosed_empty) (fun i => i.elim0)

/-- **A zero `𝒪_X`-module has support proper over `Y`.**  Its support is empty, by
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`, and the empty set is proper over
`Y`. -/
theorem hasProperSupport_of_isZero (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    {M : Modules.{u, u} B S hS X hX} (hM : IsZero M) :
    HasProperSupport B S hS hX hY f hf ((SheafOfModules.toSheaf _).obj M) := by
  have hsupp : supportOfSheaf B S hS X ((SheafOfModules.toSheaf _).obj M) = ∅ :=
    (supportOfSheaf_eq_empty_iff_isZero B S hS ⟨X, hX⟩ M).2 hM
  have hcl : IsClosed (supportOfSheaf B S hS X ((SheafOfModules.toSheaf _).obj M)) := by
    rw [hsupp]; exact isClosed_empty
  exact ⟨hcl, isProperOver_of_subset B S hS hX hY f hf _ ∅ hcl isClosed_empty hsupp.subset
    (isProperOver_empty B S hS hX hY f hf)⟩

end AlgebraicGeometry.Space

end
