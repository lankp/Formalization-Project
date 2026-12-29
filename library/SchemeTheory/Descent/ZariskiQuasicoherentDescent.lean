/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ZariskiQuasicoherentDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Descent.ZariskiHomAmalgamation
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic

/-!
# Descent of quasi-coherent sheaves along an open covering

Stacks 023E is the Zariski case of Stacks 023T: for an open covering `S = ⋃ U i` every descent
datum on quasi-coherent sheaves for the family `U i → S` is effective, and *moreover* the functor
from the quasi-coherent `𝒪_S`-modules to the descent data for that family is fully faithful.

The `moreover` half is proved here with no hypothesis, for an arbitrary Zariski covering family.
It is the Zariski prestack property of the pullback pseudofunctor,
`AlgebraicGeometry.isPrestackFor_zariski`, carried across the two inclusions of full
subcategories by `DCAG.Descent.nonempty_fullyFaithful_canonicalDescentFunctor_of_fullyFaithful`.

The effectivity half is reduced to a single statement about *arbitrary* sheaves of modules, named
`AlgebraicGeometry.ZariskiEssSurjToDescentDataOpens`: that
`CategoryTheory.Pseudofunctor.toDescentData` of the pullback pseudofunctor is essentially
surjective for every covering by open subschemes.  The reduction needs the other input of the
source's proof — that being quasi-coherent is a local property, Modules Definition 01BE — which
is proved here as `AlgebraicGeometry.isQuasicoherent_of_zariskiCovering`.  The named statement
`AlgebraicGeometry.ZariskiEssSurjToDescentDataOpens` is proved, by gluing, in
`StacksFrontier/AlgebraicGeometry/Descent/ZariskiModuleDescentEffective.lean`, which also carries
the resulting unconditional effectivity assertion.

## Main results

* `AlgebraicGeometry.isQuasicoherent_of_restrict_openCover`: a sheaf of modules whose restrictions
  to the members of an open covering by open subschemes are quasi-coherent is quasi-coherent.

## Implementation notes

Locality of quasi-coherence is proved through
`DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_of_presentations`, which wants an open
covering of `S` whose members carry a global presentation of the restricted module.  The covering
used is the family of affine opens of `S` that are contained in some member of the given covering;
these cover `S` because the affine opens are a basis, and on each of them the restriction of the
module is a restriction of an already quasi-coherent restriction, so
`DCAG.AlgebraicGeometry.AffinePushforward.nonempty_presentation_of_isoSpec` manufactures the
presentation.

A general Zariski covering family is reduced to a covering by open subschemes through
`AlgebraicGeometry.Scheme.Hom.isoOpensRange`: the pullback of a module along `f i` and along the
inclusion of the open range of `f i` differ by pullback along an isomorphism, and pullback
preserves quasi-coherence (Stacks 01BG, `DCAG.Modules.isQuasicoherent_pullback`).

## References

* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe v u

namespace AlgebraicGeometry

/-- Open subsets of a scheme such that every point lies in one of them have supremum `⊤`. -/
private theorem iSup_eq_top_of_forall_exists_mem {S : Scheme.{u}} {ι : Sort*} (W : ι → S.Opens)
    (h : ∀ x : S, ∃ i, x ∈ W i) : ⨆ i, W i = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr (h x)

/-- **Quasi-coherence is a local property, Modules Definition 01BE.**  A sheaf of modules on a
scheme whose restrictions to the members of a covering by open subschemes are quasi-coherent is
quasi-coherent.

The covering fed to `DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_of_presentations`
is the family of affine opens contained in some member, which covers because the affine opens are
a basis. -/
public theorem isQuasicoherent_of_restrict_openCover {S : Scheme.{u}} (M : S.Modules)
    {ι : Type*} (W : ι → S.Opens) (hW : ⨆ i, W i = ⊤)
    (h : ∀ i, (M.restrict (W i).ι).IsQuasicoherent) : M.IsQuasicoherent := by
  refine DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_of_presentations M
    (fun V : {U : S.Opens // IsAffineOpen U ∧ ∃ i, U ≤ W i} ↦ (V : S.Opens)) ?_ fun V ↦ ?_
  · refine iSup_eq_top_of_forall_exists_mem _ fun x ↦ ?_
    have hx : x ∈ (⨆ i, W i) := hW ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens hi
    exact ⟨⟨U, hU, i, hUW⟩, hxU⟩
  · obtain ⟨U, hU, hiW⟩ := V
    have hq : (M.restrict U.ι).IsQuasicoherent := by
      obtain ⟨i, hUi⟩ := hiW
      have h2 : ((M.restrict (W i).ι).restrict (S.homOfLE hUi)).IsQuasicoherent :=
        have := h i; inferInstance
      exact DCAG.Descent.isQuasicoherent_of_iso
        (((Scheme.Modules.restrictFunctorComp (S.homOfLE hUi) (W i).ι).app M).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr (S.homOfLE_ι hUi)).app M) h2
    exact (DCAG.AlgebraicGeometry.AffinePushforward.nonempty_presentation_of_isoSpec
      hU.isoSpec _).some

end AlgebraicGeometry

end
