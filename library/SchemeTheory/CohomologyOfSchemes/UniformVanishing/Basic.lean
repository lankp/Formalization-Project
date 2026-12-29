/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/UniformVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageAffine.AffineMorphismVanishing
public import Preliminaries.CohomologyOfSheaves.ProjectiveCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic

/-!
# Uniform vanishing of the higher direct images of a quasi-coherent module

[Stacks, Tag 01XJ] part (2) asserts that for `f : X ⟶ S` quasi-compact and quasi-separated with
`S` quasi-compact there is an integer `n`, depending only on `f`, such that `R ᵖ f_* F = 0` for
all `p ≥ n` and **every** quasi-coherent `𝒪_X`-module `F`.  This file proves it as
`DCAG.AlgebraicGeometry.UniformVanishing.exists_isZero_rightDerived_pushforward`.

## The cohomological-dimension bound, as it is stated here

The bound is not produced as an explicit number.  It is carried by the induction predicate
`VanishImage`, which has the existential quantifier *inside*:

`VanishImage f U` says that there is **one** integer `n` such that for every open immersion `j`
with image `U`, every quasi-coherent `F` on `X` and every `p ≥ n`, the higher direct image
`R ᵖ (j ≫ f)_* (j^* F)` vanishes.

The induction of [Stacks, Tag 08DR] then produces the bound for `U = ⊤` by the same recursion
that produces the vanishing: the affine base case gives the bound `1`, and the Mayer–Vietoris
step for `U ⊔ V` gives `max (max n_U n_V) n_W + 1`.  Unwinding the recursion, the bound obtained
for `⊤` over an affine base is one more than the number of affine opens the induction consumes,
i.e. the length of a finite affine cover of `X` — which is exactly where the source gets it.  For
a general quasi-compact base it is the maximum of the bounds of the finitely many affine opens of
a cover of `S`.  Making the number explicit is *not* needed for the statement, and the existential
form is what makes the induction principle of [Stacks, Tag 08DR] applicable unchanged: the
principle quantifies over a property of opens, and "there is a bound" is such a property while
"the bound is `n`" is not.

Uniformity in `F` is likewise free: `VanishImage` quantifies over every quasi-coherent `F` on `X`
inside the existential, so no step of the induction may choose a bound depending on `F`.

## Main results

* `DCAG.AlgebraicGeometry.UniformVanishing`'s
  `exists_isZero_rightDerived_pushforward_of_isAffine`: the same over an affine base, which is
  what the induction proves.
* `DCAG.AlgebraicGeometry.UniformVanishing.isZero_of_isZero_restrict`: a sheaf of
  modules on a scheme which restricts to zero on each member of an open cover is zero.

## Implementation notes

The skeleton is the one the sibling assertion of this tag uses
(`library/SchemeTheory/CohomologyOfSchemes/QcohInduction/Basic.lean`), with quasi-coherence of the
middle term of the Mayer–Vietoris sequence replaced by its vanishing and with a degree bound
threaded through:

* the base case is [Stacks, Tag 01XC] in the vanishing form
  `DCAG.AlgebraicGeometry.HigherDirectImageAffine.isZero_higherDirectImage_of_pos`;
* the inductive step reads vanishing of `R ᵐ⁺¹ (j ≫ f)_*` off exactness at that term of the
  relative Mayer–Vietoris sequence of [Stacks, Tag 01EC], which needs only **two** of the four
  neighbours (the incoming `R ᵐ|_{U ⊓ V}` and the outgoing `R ᵐ⁺¹|_U ⊕ R ᵐ⁺¹|_V`) rather than all
  four, since a monomorphism out of an object which is itself zero forces the object to vanish;
* the induction over the quasi-compact opens of the source is
  `DCAG.AlgebraicGeometry.CompactOpenInduction.top_of_qcqs_over_affine`, [Stacks, Tag 08DR];
* the predicate is phrased over **every** open immersion with a given image, not over `U.ι`, for
  the reason recorded in the sibling file: the library's Mayer–Vietoris sequence covers the *whole*
  of its source, and a `j` with image `U ⊔ V` has `j ⁻¹ᵁ U` and `j ⁻¹ᵁ V` covering all of its
  source.  `range_preimage_ι_comp` and `preimage_inf` are reused from the sibling file.

**Locality on the base is at `IsZero`, not at quasi-coherence, so [Stacks, Tag 01E5] is used
differently.** The sibling assertion is a property local on `S`, and
`isQuasicoherent_rightDerivedPlus_of_affineOpens` quantifies over *all* affine opens of `S`.  A
*bound* cannot be assembled from an infinite family, so here `S` is covered by **finitely many**
affine opens — which is what `[CompactSpace S]` supplies — the bound is the maximum of their
bounds, and the vanishing is glued by `isZero_of_isZero_restrict`, a stalkwise argument over
`CategoryTheory.Limits.IsZero` on `AlgebraicGeometry.Scheme.Modules.restrictFunctor`.  The
comparison of the restriction of a higher direct image with the higher direct image of the
restriction is [Stacks, Tag 01E5] for schemes, in the form
`AlgebraicGeometry.ProjectiveCoherentImage.higherDirectImageRestrictObjIso`.

Quasi-coherence of the higher direct images is **not** used anywhere: the only place
quasi-coherence of a module enters is the affine base case, where it is quasi-coherence of the
inverse image of `F`.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
* [Stacks Project, Tag 01EC](https://stacks.math.columbia.edu/tag/01EC)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.RelativeMayerVietoris

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.UniformVanishing

variable {X S : Scheme.{u}}

/-! ### A finite affine cover of a quasi-compact scheme -/

/-- A quasi-compact scheme is covered by a finite family of affine opens, indexed by `Fin m`.
The `Fin` indexing is what lets the bound of [Stacks, Tag 01XJ] be taken as a `Finset.sup`. -/
theorem exists_fin_affineOpen_cover (T : Scheme.{u}) [CompactSpace T] :
    ∃ (m : ℕ) (B : Fin m → T.Opens), (∀ j, IsAffineOpen (B j)) ∧ iSup B = ⊤ := by
  classical
  have htop : IsCompact ((⊤ : T.Opens) : Set T) := by
    simpa using (isCompact_univ : IsCompact (Set.univ : Set T))
  obtain ⟨Us, hUs, hUsfin, hUssup⟩ :=
    T.isBasis_affineOpens.exists_finite_of_isCompact (U := ⊤) htop
  have : Fintype Us := hUsfin.fintype
  let e := Fintype.equivFin Us
  refine ⟨Fintype.card Us, fun i => (e.symm i).val, fun i => hUs (e.symm i).property,
    le_antisymm le_top ?_⟩
  rw [hUssup, sSup_eq_iSup]
  refine iSup_le fun U' => iSup_le fun hU' => ?_
  exact le_iSup_of_le (e ⟨U', hU'⟩) (by simp)

/-! ### Vanishing of a sheaf of modules is local on the scheme -/

/-- **Vanishing of a sheaf of modules is local.** If a scheme `T` is covered by opens `U i` and
the restriction of `M` to each `U i` is a zero object, then `M` is a zero object.

The argument is stalkwise: `AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso` identifies the
stalk at a point of `U i` of the restriction with the stalk of `M`,
`TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero` detects vanishing of the underlying sheaf of
abelian groups from its stalks, and `AlgebraicGeometry.Scheme.Modules.toPresheaf` is faithful. -/
@[sga "4 IV 8.5.1" "partial"]
theorem isZero_of_isZero_restrict {T : Scheme.{u}} {I : Type*} (U : I → T.Opens)
    (hU : iSup U = ⊤) (M : T.Modules)
    (hrest : ∀ i, IsZero ((Scheme.Modules.restrictFunctor (U i).ι).obj M)) : IsZero M := by
  have hstalk (x : T) : IsZero (M.presheaf.stalk x) := by
    have hxcover : x ∈ ⋃ i, (U i : Set T) := by
      have hx : x ∈ (iSup U : T.Opens) := by rw [hU]; simp
      simpa using hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxcover
    let y : (U i : Scheme) := ⟨x, hxi⟩
    have hz : IsZero
        (((Scheme.Modules.restrictFunctor (U i).ι).obj M).presheaf.stalk y) :=
      Functor.map_isZero
        (Scheme.Modules.toPresheaf (U i : Scheme) ⋙
          TopCat.Presheaf.stalkFunctor.{u} Ab (y : TopCat.of (U i : Scheme))) (hrest i)
    exact IsZero.of_iso hz
      ((Scheme.Modules.restrictStalkNatIso (U i).ι y).app M).symm
  have hF := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} _)).mpr hstalk
  have hP : IsZero ((Scheme.Modules.toPresheaf T).obj M) :=
    Functor.map_isZero (TopCat.Sheaf.forget Ab.{u} _) hF
  exact (IsZero.iff_id_eq_zero M).mpr
    ((Scheme.Modules.toPresheaf T).map_injective (hP.eq_of_src _ _))

end DCAG.AlgebraicGeometry.UniformVanishing

end
