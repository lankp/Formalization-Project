/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ModuleTypesUnderEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackLocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
import Preliminaries.Tags.StacksAttribute

/-!
# Local conditions on sheaves of modules are intrinsic

Stacks 03DM asserts that each of the local conditions of Stacks 03DL on a sheaf of modules on a
ringed site depends only on the associated ringed topos: an equivalence of ringed topoi both
preserves and reflects it.  This file proves that for local generation by `r` sections
(03DL (4)), for being of finite type (03DL (5)) and for finite presentation (03DL (7)).

The three clauses here are the ones whose 03DO — the forward implication both directions are
built from — needs no replacement of the sites, so the two ringed topoi may live in independent
universes.  Local freeness (03DL (1)), finite local freeness (03DL (2)), local generation by
sections (03DL (3)) and quasi-coherence (03DL (6)) are proved in the same form, but only for
ringed topoi on Stacks sites, in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalTypesUnderEquivalence`: their 03DO goes
through the factorization of Stacks 03CR, which fixes the universes.  Coherence (03DL (8)) has
no 03DO at all and is proved by the route of Section 03DG, along a special cocontinuous functor
of sites, in `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalTypesUnderSpecialCocontinuous`.

Each statement is an `iff`.  The forward implication is Stacks 03DO, which holds for an
arbitrary morphism of ringed topoi.  The reverse implication applies 03DO to the inverse
morphism `AlgebraicGeometry.RingedToposHom.inverse` and then transports the condition back
along `AlgebraicGeometry.RingedToposHom.pullbackModulesInverseObjIso`, the identification of
the round trip with the identity: it is the comparison of Stacks 03D8 for the composite,
followed by `AlgebraicGeometry.RingedToposHom.pullbackModulesCompInverseIso`.

## Main results

* `DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso`,
  `DCAG.SheafOfModules.Intrinsic.isFiniteType_of_iso` and
  `DCAG.SheafOfModules.Intrinsic.isLocallyGeneratedByOnSite_of_iso`: the three conditions are
  invariant under isomorphism of sheaves of modules.

## Implementation notes

The three isomorphism-invariance statements are in the namespace
`DCAG.SheafOfModules.Intrinsic` because `DCAG.SheafOfModules.isFiniteType_of_iso` is already
taken, by a statement that assumes `HasBinaryProducts` on the site and the object, morphism and
module universes to agree; the statements here assume none of that, as the ringed-topoi
statements below cannot.

The sheafification hypotheses are asked of the *slice* sites only, for both ringed topoi, and
of the whole site only for the source.  The missing two for the target —
`HasWeakSheafify Y.J AddCommGrpCat` and `Y.J.WEqualsLocallyBijective AddCommGrpCat`, which the
reverse implication needs in order to pull back along the inverse morphism — are derived inside
the proofs from the slice ones by
`CategoryTheory.GrothendieckTopology.hasWeakSheafify_addCommGrpCat_of_over` and its companion,
so they are not assumed.  They cannot be derived for the source as well, because the pullback
functor appearing in the statement already needs them.

## References

* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules

namespace DCAG.SheafOfModules.Intrinsic

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **Finite presentation is invariant under isomorphism of sheaves of modules.**  A
quasicoherent datum witnessing finite presentation is carried across by restricting the
isomorphism to each member of its covering and applying
`SheafOfModules.Presentation.ofIsIso`, which leaves the index types of the generators and of
the relations unchanged. -/
theorem isFinitePresentation_of_iso {M N : _root_.SheafOfModules.{w} R} (e : M ≅ N)
    (hM : M.IsFinitePresentation) : N.IsFinitePresentation := by
  let _ : ∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w} :=
    fun _ ↦ AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  obtain ⟨q, hq⟩ := hM.exists_quasicoherentData
  have hfin : ∀ i, ((q.presentation i).ofIsIso
      ((_root_.SheafOfModules.overFunctor R (q.X i)).mapIso e).hom).IsFinite := fun i ↦ by
    have := hq.isFinite_presentation i
    infer_instance
  exact ⟨⟨{
    I := q.I
    X := q.X
    coversTop := q.coversTop
    presentation := fun i ↦ (q.presentation i).ofIsIso
      ((_root_.SheafOfModules.overFunctor R (q.X i)).mapIso e).hom }, ⟨hfin⟩⟩⟩

/-- **Being of finite type is invariant under isomorphism of sheaves of modules.**  The local
generators data is carried across by restricting the isomorphism to each member of its
covering; `SheafOfModules.GeneratingSections.ofEpi` leaves the index type unchanged, so the
finiteness is preserved. -/
theorem isFiniteType_of_iso {M N : _root_.SheafOfModules.{w} R} (e : M ≅ N)
    (hM : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  have hfin : ∀ i : σ.I, ((σ.generators i).ofEpi
      ((_root_.SheafOfModules.overFunctor R (σ.X i)).map e.hom)).IsFiniteType := fun i ↦ by
    have := hσ.isFiniteType i
    infer_instance
  exact ⟨⟨{
    I := σ.I
    X := σ.X
    coversTop := σ.coversTop
    generators := fun i ↦
      (σ.generators i).ofEpi ((_root_.SheafOfModules.overFunctor R (σ.X i)).map e.hom) },
    ⟨hfin⟩⟩⟩

end DCAG.SheafOfModules.Intrinsic

end
