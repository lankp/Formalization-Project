/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StrictlyPerfectApproximationLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Local strictly perfect approximations concentrated in degrees at most `r`

Let `(X, O_X)` be a ringed space and let `K` be an `m`-pseudo-coherent object of `D(O_X)` whose
cohomology sheaves vanish in degrees `> r`, with `m ≤ r`. This file proves that `K` is
represented by a complex `C` such that every point of `X` has an open neighbourhood on which
`C` receives a map from a strictly perfect complex *with no terms above degree `r`* which is an
isomorphism on cohomology in degrees `> m` and an epimorphism in degree `m`.

This is the local shrinking step that the Stacks proof of Tag 08DN performs inline — "the map
`E^{n-1} ⟶ E^n` is surjective as `H^n(E) = 0`; by Lemma 08C6 we can locally find a section of
this surjection and write `E^{n-1} = E' ⊕ E^n`" — stated once and for all, and run as a
downward induction over the finitely many degrees between `r` and the top nonzero degree.

`library/Preliminaries/DerivedCategories/StrictlyPerfectApproximation.lean` carries the purely
homological
half (truncate at `r`, given that the degree-`r` cycles are a direct summand of a finite free
module) and records the local half as deliberately absent: the shrinking "needs the restriction
functors for module sheaves on open subspaces and is deliberately kept out". Those functors are
`library/Preliminaries/DerivedCategories/StrictlyPerfectRestrictionOfLE.lean`; this file is the
shrinking.

## Main results

* `DCAG.SheafOfModules.isIso_unitToPushforwardObjUnit`: the pushforward of sheaves of modules
  along an *invertible* comparison of sheaves of rings preserves the unit object.
* `StrictlyPerfect.isDirectSummandOfFiniteFree_map`, `StrictlyPerfect.isStrictlyPerfect_map`,
  and their specializations `..._restrictModulesOfLE`, `..._restrictComplexOfLE`,
  `..._restrictComplex`: restriction preserves "direct summand of a finite free module" and
  strict perfection.

## Implementation notes

**Universes are the ring universe `u`, the carrier universe `v`, and the derived-category
universe `d`, with `u` and `v` independent.** The module universe is kept equal to the ring
universe throughout. `StrictlyPerfect.IsDirectSummandOfFiniteFree` is now stated at an
arbitrary module universe (it lifts its argument along `StrictlyPerfect.moduleULift` and asks
for a retract of the lifted `StrictlyPerfect.finiteFree` in the common universe), but nothing
in this file profits from that: `StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract` —
the only way to recover retract *data* from the predicate, and what several proofs below need
— holds exactly when the module universe is the ring universe. So every `OXMod` below is
spelled `OXMod.{u, u, v}` in full. Note two spelling pitfalls: `RingedSpace.{u, v}` is ring
universe *first* and carrier universe second, the reverse of how the abbreviation reads; and
`OXMod.{u, w, v}` takes the ring universe first, then the module universe and the
carrier universe.

**The sheafification instances are hypotheses, not instance-search results.** `SheafOfModules`
over the structure sheaf of rings is abelian once
`HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u}` and
`WEqualsLocallyBijective` hold, and Mathlib supplies those only after the ring, carrier and
module universes have collapsed. Assuming them keeps `u` and `v` independent. This is why the
section `StrictlyPerfect.Truncation` restates four lemmas of
`library/Preliminaries/DerivedCategories/StrictlyPerfectApproximation.lean`: there the homology
instances
were discharged by search, so `isStrictlyPerfect_truncLE` and
`exists_isStrictlyPerfect_boundedAbove_of_approximation` have **empty** `levelParams` and
`isZero_truncLE_X`, `epi_toCycles_of_isZero_homology`, `retractCyclesOfSection` and
`isLE_of_isIso_homologyMap` a single one, none of them applicable at `RingedSpace.{u, v}`. The
proofs are the ones in that file; only the statements change, and they strictly generalize it.

**Why Stacks 08C6 had to be reproved along an inclusion of opens.** The library's
`StrictlyPerfect.exists_local_lift_of_isDirectSummandOfFiniteFree` produces an open `W` of the
*subspace* `U` and a lift over `restrictModules (X|_U) W`, which lands in modules on
`(X|_U)|_W`. A downward induction applies it once per degree, and `(X|_U)|_W` is not `X|_V` for
any open `V` of `X` — only homeomorphic to it. The version proved here produces an open `V ≤ U`
of `X` itself and a lift over `restrictModulesOfLE`, so the steps compose through
`restrictSheafOfModulesOfLETrans` and no transport through a homeomorphism of subspaces occurs.
The invertibility of the ring-sheaf comparison `restrictSheafOfRingsHomOfLE` is what makes this
possible: it is needed exactly once, to turn a section into a morphism out of
`(restrictModulesOfLE h).obj O_{X|U}`, via Mathlib's `SheafOfModules.unitToPushforwardObjUnit`
and `SheafOfModules.pushforwardSections_unitHomEquiv`.

**Two spellings of one complex, and where they must not meet.** `restrictComplexOfLE h P` and
`((restrictModulesOfLE h).mapHomologicalComplex (ComplexShape.up ℤ)).obj P` are definitionally
equal and not syntactically equal, and likewise `(restrictComplexOfLE h P).X i` and
`(restrictModulesOfLE h).obj (P.X i)`. A composite that mixes them *elaborates*, because defeq
is checked, and is then not type-correct at `implicit` transparency, after which `rw` refuses
with a message naming a pattern. Mixing at the outermost type of an equation is harmless;
mixing at an intermediate object of a composition is not. Hence `restrictCyclesOfLEIso` and
`toCycles_comp_restrictCyclesOfLEIso_hom`, which repackage the generic `mapCyclesIso` in the
`restrictComplexOfLE` spelling, and hence the two places below where a morphism is re-ascribed
through `obtain ⟨_, _⟩ : ∃ _, _` or `Nonempty` before being composed. No `erw` and no
`set_option` is used.

## References

* [Stacks Project, Tag 08C6](https://stacks.math.columbia.edu/tag/08C6)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08DN](https://stacks.math.columbia.edu/tag/08DN)
* [Stacks Project, Cohomology, Section 46](https://stacks.math.columbia.edu/tag/08C3)
* [Stacks Project, Cohomology, Section 47](https://stacks.math.columbia.edu/tag/08CA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Opposite

universe u v d w r t v₁ v₂ u₁ u₂

namespace DCAG.SheafOfModules

/-! ### The unit object under a pushforward along an invertible map of sheaves of rings -/

section Unit

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {Fun : C ⥤ D}
  {S : Sheaf J RingCat.{r}} {Rg : Sheaf K RingCat.{r}} [Functor.IsContinuous Fun J K]

/-- If `φ` is an isomorphism of sheaves of rings, then the canonical morphism
`unit S ⟶ (pushforward φ).obj (unit Rg)` is an isomorphism: on underlying presheaves of
abelian groups it is `φ` itself. -/
theorem isIso_unitToPushforwardObjUnit
    (φ : S ⟶ (Fun.sheafPushforwardContinuous RingCat.{r} J K).obj Rg) [IsIso φ] :
    IsIso (_root_.SheafOfModules.unitToPushforwardObjUnit φ) := by
  rw [← isIso_iff_of_reflects_iso _ (_root_.SheafOfModules.forget.{r} S ⋙
    PresheafOfModules.toPresheaf S.obj), NatTrans.isIso_iff_isIso_app]
  intro X
  have h0 : IsIso ((sheafToPresheaf J RingCat.{r}).map φ) := inferInstance
  have h1 : IsIso (φ.hom.app X) := NatIso.isIso_app_of_isIso φ.hom X
  rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{r}), isIso_iff_bijective]
  have h2 : (forget AddCommGrpCat.{r}).map (((_root_.SheafOfModules.forget.{r} S ⋙
      PresheafOfModules.toPresheaf S.obj).map
      (_root_.SheafOfModules.unitToPushforwardObjUnit φ)).app X) =
      (forget RingCat.{r}).map (φ.hom.app X) := by
    ext x
    exact _root_.SheafOfModules.unitToPushforwardObjUnit_val_app_apply φ x
  rw [h2]
  exact ConcreteCategory.bijective_of_isIso (φ.hom.app X)

/-- The pushforward of sheaves of modules along `φ` is an additive functor. -/
instance additive_pushforward
    (φ : S ⟶ (Fun.sheafPushforwardContinuous RingCat.{r} J K).obj Rg) :
    (_root_.SheafOfModules.pushforward.{w} φ).Additive where
  map_add := by intros; ext; rfl

end Unit

end DCAG.SheafOfModules

namespace StrictlyPerfect

open DCAG.SheafOfModules

/-! ### What an exact functor of `O_X`-module categories preserves -/

section Preservation

variable {X Y : RingedSpace.{u, v}} (F : OXMod.{u, u, v} X ⥤ OXMod.{u, u, v} Y) [F.Additive]

/-- A merely *additive* functor of `O_X`-module categories which takes the structure sheaf to
the structure sheaf preserves the property of being a direct summand of a finite free module.

No preservation of biproducts — hence no exactness — is needed: for an additive `F` the object
`F(O_X^{⊕n})` is always a *retract* of `⨁ⁿ F(O_X)`, because the two biproduct comparison
morphisms compose to the identity (`CategoryTheory.Functor.retractMapBiproduct`), and a retract
of a retract is a retract. When `F` is moreover exact the comparison is an isomorphism, which is
`mapFiniteFreeIso`.

The module universe is the ring universe on both sides, so
`isDirectSummandOfFiniteFree_iff_retract` converts the predicate to retract data and back and
the universe-lifting functor of the definition never meets `F`. -/
theorem isDirectSummandOfFiniteFree_map (e : F.obj (structureModule X) ≅ structureModule Y)
    {E : OXMod.{u, u, v} X} (hE : IsDirectSummandOfFiniteFree E) :
    IsDirectSummandOfFiniteFree (F.obj E) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract E).mp hE
  exact (isDirectSummandOfFiniteFree_iff_retract _).mpr
    ⟨n, ⟨(ρ.map F).trans ((F.retractMapBiproduct fun _ : Fin n => structureModule X).trans
      (Retract.ofIso (biproduct.mapIso fun _ : Fin n => e)))⟩⟩

/-- Hence it preserves strict perfection of a complex: it takes a zero term to a zero term, so
the complex stays bounded. -/
theorem isStrictlyPerfect_map (e : F.obj (structureModule X) ≅ structureModule Y)
    {P : CochainComplex (OXMod.{u, u, v} X) ℤ} (hP : IsStrictlyPerfect P) :
    IsStrictlyPerfect ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) where
  bounded := hP.bounded.subset (fun i hi => by
    simp only [Set.mem_ofPred_eq] at hi ⊢
    exact fun hz => hi (F.map_isZero hz))
  directSummand i := isDirectSummandOfFiniteFree_map F e (hP.directSummand i)

end Preservation

/-! ### Truncating an approximation, at independent ring and carrier universes

The four statements below are the universe-polymorphic forms of
`StrictlyPerfect.isZero_truncLE_X`, `StrictlyPerfect.isLE_of_isIso_homologyMap`,
`StrictlyPerfect.isStrictlyPerfect_truncLE` and
`StrictlyPerfect.exists_isStrictlyPerfect_boundedAbove_of_approximation` of
`library/Preliminaries/DerivedCategories/StrictlyPerfectApproximation.lean`. The latter two have
*empty*
`levelParams` there, and the former two a single one, because the homology instances were
discharged by instance search rather than assumed: that search supplies
`HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{a}` only once the ring, carrier and
module universes have collapsed. Taking `CategoryWithHomology` as a hypothesis instead keeps
the ring universe `u` and the carrier universe `v` independent, which is what a statement
about an open subspace of a ringed space needs. The proofs are those of the cited file. -/

/-! ### The shrinking induction -/

section Shrink

variable {X : RingedSpace.{u, v}}
  [∀ U : Opens X.carrier,
    HasSheafify (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      AddCommGrpCat.{u}]
  [∀ U : Opens X.carrier,
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u}]

/-- Sheafification of abelian presheaves exists on the open subspace `X.restrict U`. -/
local instance hasSheafifyRestrict (U : Opens X.carrier) :
    HasSheafify (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      AddCommGrpCat.{u} :=
  (inferInstance : ∀ U : Opens X.carrier,
    HasSheafify (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      AddCommGrpCat.{u}) U

/-- On the open subspace `X.restrict U`, the morphisms of abelian presheaves inverted by
sheafification are exactly the locally bijective ones. -/
local instance wEqualsLocallyBijectiveRestrict (U : Opens X.carrier) :
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  (inferInstance : ∀ U : Opens X.carrier,
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u}) U

/-- Sheafification of abelian presheaves exists on the open `U`, regarded as a topological
space. -/
local instance hasSheafifyOpen (U : Opens X.carrier) :
    HasSheafify (Opens.grothendieckTopology ((Opens.toTopCat X.carrier).obj U))
      AddCommGrpCat.{u} :=
  hasSheafifyRestrict U

/-- On the open `U`, regarded as a topological space, the morphisms of abelian presheaves
inverted by sheafification are exactly the locally bijective ones. -/
local instance wEqualsLocallyBijectiveOpen (U : Opens X.carrier) :
    (Opens.grothendieckTopology ((Opens.toTopCat X.carrier).obj U)).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  wEqualsLocallyBijectiveRestrict U

/-- Modules over the restriction of the structure sheaf to `U` have finite biproducts. -/
local instance hasFiniteBiproductsRestrictSheafOfRings (U : Opens X.carrier) :
    HasFiniteBiproducts (_root_.SheafOfModules.{u}
      (restrictSheafOfRings U.isOpenEmbedding (structureSheafOfRings X))) :=
  inferInstanceAs (HasFiniteBiproducts (OXMod.{u, u, v} (X.restrict U.isOpenEmbedding)))

end Shrink

/-! ### Pseudo-coherence on a ringed space, and the bounded-above local approximation -/

section PseudoCoherent

variable {X : RingedSpace.{u, v}}
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U : Opens X.carrier,
    HasSheafify (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      AddCommGrpCat.{u}]
  [∀ U : Opens X.carrier,
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u}]

/-- Sheafification of abelian presheaves exists on the open subspace `X.restrict U`. -/
local instance hasSheafifyRestrict' (U : Opens X.carrier) :
    HasSheafify (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      AddCommGrpCat.{u} :=
  (inferInstance : ∀ U : Opens X.carrier,
    HasSheafify (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      AddCommGrpCat.{u}) U

/-- On the open subspace `X.restrict U`, the morphisms of abelian presheaves inverted by
sheafification are exactly the locally bijective ones. -/
local instance wEqualsLocallyBijectiveRestrict' (U : Opens X.carrier) :
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  (inferInstance : ∀ U : Opens X.carrier,
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u}) U

end PseudoCoherent

end StrictlyPerfect

end
