/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/FpqcAffineOpenRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.FpqcAffineOpenBase

/-!
# The affine-open refinement of an fpqc covering, and what the gluing of Stacks 023T still needs

`library/SchemeTheory/Descent/QuasiCoherent/FpqcAffineOpenBase.lean` leaves the
effectivity half of Stacks 023T resting on the Zariski locality of effectivity,
`AlgebraicGeometry.QuasicoherentDescentData.EffectiveGluesOverAffineOpens`: a quasi-coherent
descent datum whose restriction to each member of the affine open covering of the base is
effective is effective.  Its fpqc input is discharged unconditionally there, so what is left is
the gluing, and the gluing has two halves — produce the quasi-coherent sheaves over the affine
opens, and glue them.  **The first half is already a theorem**
(`…isEffective_pullFunctor_homOverPullback₁`), so only the second can be missing.

This file isolates the second half as a statement about the *affine-open refinement*

`𝒲 = {X i ×_S U a ⟶ S}`,

the family obtained by binding the affine open covering of `S` with the base changes of the given
family `𝒰` along its members.  Three facts about it are proved here, all unconditional:

* `𝒲` is itself an fpqc covering of `S`, and it refines both `𝒰` and the affine open covering;
* consequently a quasi-coherent descent datum `D` for `𝒰` is effective **if and only if** there
  is a quasi-coherent descent datum `E` for the affine open covering of `S` whose restriction to
  `𝒲` is isomorphic to the restriction of `D` to `𝒲`;
* the components of such an `E`, and the components of such an isomorphism, are *already
  available*: they are the quasi-coherent sheaves and the isomorphisms that
  `…isEffective_pullFunctor_homOverPullback₁` produces over the affine opens.

So nothing remains to be constructed over the affine opens, and nothing remains of the fpqc
descent: what the gluing of Stacks 023T still needs is exactly the *transition isomorphisms* of a
Zariski descent datum on the affine open covering, together with their cocycle condition.

Along the way the coproduct collapse is generalized off the affine base.  `Stacks 022F`'s
collapse `…presieve₀_sigmaFamily_mem_fpqcPrecoverage` asks the base to be affine and the family
to be finite and affine; `presieve₀_sigmaFamily_mem_fpqcPrecoverage_of_mem` below asks only that
the family be an fpqc covering, because the fpqc quasi-compactness condition is a condition on
the *family* — `AlgebraicGeometry.QuasiCompactCover` — which passes from a family to the
one-element family of its coproduct along `AlgebraicGeometry.QuasiCompactCover.of_hom`.  That
yields the first effective descent along a single faithfully flat morphism over a base which is
not assumed affine: `isEquivalence_canonicalDescentFunctor_sigmaFamily_openCover`.

## Main definitions

* `AlgebraicGeometry.QuasicoherentDescentData.affineOpenRefinement`: the affine-open refinement
  `{X i ×_S U a ⟶ S}` of an fpqc covering family, as an fpqc `0`-hypercover.
* `AlgebraicGeometry.QuasicoherentDescentData.affineOpenRefinementToFamily` and
  `…affineOpenRefinementToAffineCover`: its two refinement morphisms, to the given family and to
  the affine open covering of the base.
* `AlgebraicGeometry.QuasicoherentDescentData.ZariskiDescentDatumOverAffineCover`: the existence,
  for every fpqc covering family of every scheme and every quasi-coherent descent datum for it,
  of a quasi-coherent descent datum on the affine open covering of the base restricting to it.

## Main results

* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_sigmaFamily_openCover` and
  `…isEquivalence_canonicalDescentFunctor_sigmaFamily_openCover`: **descent along the single
  morphism `∐ U a ⟶ S` out of the coproduct of a Zariski open covering is effective over an
  arbitrary base**, and the canonical descent functor for it is an equivalence.
* `AlgebraicGeometry.QuasicoherentDescentData.isEffective_of_iso_pullFunctor_affineOpenRefinement`
  and `…isEffective_iff_exists_iso_pullFunctor_affineOpenRefinement`: **a quasi-coherent descent
  datum is effective exactly when it comes, over the affine-open refinement, from a quasi-coherent
  descent datum on the affine open covering of the base.**
* `AlgebraicGeometry.QuasicoherentDescentData.exists_iso_canonicalDescentFunctor_affineOpen`:
  **the components of that datum, and of that isomorphism, exist unconditionally.**
* `AlgebraicGeometry.QuasicoherentDescentData.effectiveGluesOverAffineOpens_of_zariskiDatum`,
  `…effectiveSigmaFamilyOverAnyBase_of_zariskiDatum` and
  `…isEffective_fpqcPrecoverage_of_zariskiDatum`: the chain from the remaining statement to the
  effectivity half of Stacks 023T, and
  `…zariskiDescentDatumOverAffineCover_iff`, which shows that statement is *equivalent* to it, so
  nothing has been strengthened.

## Implementation notes

The affine-open refinement is `CategoryTheory.Precoverage.ZeroHypercover.bind` of
`AlgebraicGeometry.affineZeroHypercover` with the base changes
`CategoryTheory.Precoverage.ZeroHypercover.pullback₁`, so its fpqc covering condition is
`bind`'s.  Its member above `(a, i)` is `pullback (U a ⟶ S) (X i ⟶ S)`, and the two refinement
morphisms are the two projections of that pullback; that is why the components of a datum
restricted along them are *equal*, not merely isomorphic, to the components of the datum
restricted to the affine open `U a` in the sense of `…homOverPullback₁`, and why the isomorphisms
of `…isEffective_pullFunctor_homOverPullback₁` are componentwise exactly what the missing
isomorphism needs.

Both directions of the main equivalence are refinement transport.  Forward: the affine open
covering is a Zariski covering, so a datum on it is effective by Stacks 023E
(`DCAG.Descent.isEffective_openCover`), effectivity passes to the refinement
(`…isEffective_pullFunctor_obj`), and it descends back along the refinement because the
refinement is an fpqc covering
(`…isEffective_of_isEffective_pullFunctor_obj_of_mem_fpqcPrecoverage`).  Backward: the canonical
datum of the module witnessing effectivity restricts to the canonical datum on each of the three
families, by `…canonicalDescentFunctorCompPullFunctorIso`.

No `stacks` attribute is placed: the unconditional results here are about one particular
covering family, which is less than Stacks 023T asserts, and the general statements carry a
hypothesis.

## References

* [Stacks Project, Tag 022F](https://stacks.math.columbia.edu/tag/022F)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w'' w' w v u

namespace AlgebraicGeometry

namespace QuasicoherentDescentData

/-! ### The affine-open refinement -/

variable {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S)
  (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S)

/-- **The affine-open refinement of an fpqc covering family**: the family
`{X i ×_S U a ⟶ S}` indexed by pairs of a member `U a` of the affine open covering of `S` and a
member `X i` of the given family, as an fpqc `0`-hypercover of `S`.

It is the bind of `AlgebraicGeometry.affineZeroHypercover` with the base changes of `𝒰` along its
members, so its fpqc covering condition is supplied by
`CategoryTheory.Precoverage.ZeroHypercover.bind`. -/
public noncomputable def affineOpenRefinement :
    Scheme.fpqcPrecoverage.ZeroHypercover.{max u v} S :=
  (affineZeroHypercover S).bind
    fun a ↦ (⟨𝒰, h𝒰⟩ : Scheme.fpqcPrecoverage.ZeroHypercover.{v} S).pullback₁ (S.affineCover.f a)

/-- **The affine-open refinement refines the given family**, by the second projection of the
pullback. -/
public noncomputable def affineOpenRefinementToFamily :
    (affineOpenRefinement 𝒰 h𝒰).toPreZeroHypercover.HomOver 𝒰 (𝟙 S) where
  s₀ p := p.2
  h₀ p := pullback.snd (S.affineCover.f p.1) (𝒰.f p.2)
  w₀ p := by
    rw [Category.comp_id]
    exact pullback.condition.symm

/-- **The affine-open refinement refines the affine open covering of the base**, by the first
projection of the pullback. -/
public noncomputable def affineOpenRefinementToAffineCover :
    (affineOpenRefinement 𝒰 h𝒰).toPreZeroHypercover.HomOver
      (affineZeroHypercover S).toPreZeroHypercover (𝟙 S) where
  s₀ p := p.1
  h₀ p := pullback.fst (S.affineCover.f p.1) (𝒰.f p.2)
  w₀ _ := (Category.comp_id _).symm

/-! ### What the gluing still needs -/

/-- **A quasi-coherent descent datum is effective as soon as it comes, over the affine-open
refinement, from a quasi-coherent descent datum on the affine open covering of the base.**

The datum `E` on the affine open covering is effective by the Zariski half of Stacks 023E, so its
restriction to the affine-open refinement is effective; the given isomorphism transports that to
the restriction of `D`; and the restriction functor along the affine-open refinement is fully
faithful, that refinement being an fpqc covering, so effectivity descends back to `D`.

No hypothesis on `D` and none on `E`: the whole of the remaining gluing is the production of `E`
and of the isomorphism. -/
public theorem isEffective_of_iso_pullFunctor_affineOpenRefinement
    (D : QuasicoherentDescentData 𝒰.f)
    (E : QuasicoherentDescentData (affineZeroHypercover S).f)
    (e : (pullFunctor (affineOpenRefinementToAffineCover 𝒰 h𝒰)).obj E ≅
      (pullFunctor (affineOpenRefinementToFamily 𝒰 h𝒰)).obj D) :
    D.IsEffective :=
  isEffective_of_isEffective_pullFunctor_obj_of_mem_fpqcPrecoverage
    (affineOpenRefinementToFamily 𝒰 h𝒰) (affineOpenRefinement 𝒰 h𝒰).mem₀
    (isEffective_of_iso_pullFunctor_obj (affineOpenRefinementToAffineCover 𝒰 h𝒰)
      (DCAG.Descent.isEffective_openCover S.affineCover E) e)

/-- **An effective quasi-coherent descent datum does come from a quasi-coherent descent datum on
the affine open covering of the base**, namely from the canonical datum of the module witnessing
its effectivity.

Both restrictions of that canonical datum are the canonical datum of the same module relative to
the affine-open refinement, by `…canonicalDescentFunctorCompPullFunctorIso`.  So the hypothesis of
`isEffective_of_iso_pullFunctor_affineOpenRefinement` is not a strengthening of its
conclusion. -/
public theorem exists_iso_pullFunctor_affineOpenRefinement_of_isEffective
    {D : QuasicoherentDescentData 𝒰.f} (hD : D.IsEffective) :
    ∃ E : QuasicoherentDescentData (affineZeroHypercover S).f,
      Nonempty ((pullFunctor (affineOpenRefinementToAffineCover 𝒰 h𝒰)).obj E ≅
        (pullFunctor (affineOpenRefinementToFamily 𝒰 h𝒰)).obj D) := by
  obtain ⟨M, ⟨eM⟩⟩ := hD
  exact ⟨(canonicalDescentFunctor (affineZeroHypercover S).f).obj M,
    ⟨(canonicalDescentFunctorCompPullFunctorIso (affineOpenRefinementToAffineCover 𝒰 h𝒰)).app M ≪≫
      ((canonicalDescentFunctorCompPullFunctorIso
        (affineOpenRefinementToFamily 𝒰 h𝒰)).app M).symm ≪≫
      (pullFunctor (affineOpenRefinementToFamily 𝒰 h𝒰)).mapIso eM⟩⟩

/-- **Effectivity *is* descending from the affine open covering of the base.**  A quasi-coherent
descent datum for an fpqc covering family is effective if and only if there is a quasi-coherent
descent datum on the affine open covering of the base whose restriction to the affine-open
refinement is isomorphic to its own.

So the remaining content of the gluing of Stacks 023T is exactly the production of that datum:
neither more nor less. -/
public theorem isEffective_iff_exists_iso_pullFunctor_affineOpenRefinement
    (D : QuasicoherentDescentData 𝒰.f) :
    D.IsEffective ↔ ∃ E : QuasicoherentDescentData (affineZeroHypercover S).f,
      Nonempty ((pullFunctor (affineOpenRefinementToAffineCover 𝒰 h𝒰)).obj E ≅
        (pullFunctor (affineOpenRefinementToFamily 𝒰 h𝒰)).obj D) :=
  ⟨exists_iso_pullFunctor_affineOpenRefinement_of_isEffective 𝒰 h𝒰,
    fun ⟨E, ⟨e⟩⟩ ↦ isEffective_of_iso_pullFunctor_affineOpenRefinement 𝒰 h𝒰 D E e⟩

include h𝒰 in
/-- **The components of the missing datum, and of the missing isomorphism, exist
unconditionally.**  For every member `U a` of the affine open covering of the base there is a
quasi-coherent module on `U a` whose canonical descent datum relative to the base change of `𝒰`
to `U a` is isomorphic to the restriction of `D` there.

This is `…isEffective_pullFunctor_homOverPullback₁` read as an existence statement.  The members
of the base-changed family are the members `pullback (U a ⟶ S) (X i ⟶ S)` of the affine-open
refinement above `a`, so these modules are the components of the datum `E` that
`isEffective_iff_exists_iso_pullFunctor_affineOpenRefinement` asks for, and the components of
these isomorphisms are the components of the isomorphism it asks for.  What is missing is
therefore neither a sheaf nor a componentwise comparison, but the transition isomorphisms of `E`
and their cocycle condition. -/
public theorem exists_iso_canonicalDescentFunctor_affineOpen
    (D : QuasicoherentDescentData 𝒰.f) (a : S.affineCover.I₀) :
    ∃ M : (SheafOfModules.isQuasicoherent (S.affineCover.X a).ringCatSheaf).FullSubcategory,
      Nonempty ((canonicalDescentFunctor (𝒰.pullback₁ (S.affineCover.f a)).f).obj M ≅
        (pullFunctor (homOverPullback₁ 𝒰 (S.affineCover.f a))).obj D) :=
  isEffective_pullFunctor_homOverPullback₁ 𝒰 h𝒰 (S.affineCover.f a) D

/-! ### The chain to the effectivity half of Stacks 023T -/

/-- **What the gluing of Stacks 023T still needs**: for every fpqc covering family of every
scheme and every quasi-coherent descent datum for it, a quasi-coherent descent datum on the
affine open covering of the base whose restriction to the affine-open refinement is isomorphic to
its own.

Its components are supplied by `exists_iso_canonicalDescentFunctor_affineOpen`, and
`zariskiDescentDatumOverAffineCover_iff` shows it is equivalent to the effectivity half of Stacks
023T, so nothing is being smuggled in. -/
public abbrev ZariskiDescentDatumOverAffineCover : Prop :=
  ∀ {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{v} S)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S) (D : QuasicoherentDescentData 𝒰.f),
      ∃ E : QuasicoherentDescentData (affineZeroHypercover S).f,
        Nonempty ((pullFunctor (affineOpenRefinementToAffineCover 𝒰 h𝒰)).obj E ≅
          (pullFunctor (affineOpenRefinementToFamily 𝒰 h𝒰)).obj D)

/-- **The effectivity half of [Stacks, Tag 023T] over the Zariski descent datum alone**, for an
arbitrary fpqc covering family of an arbitrary scheme at an arbitrary index universe. -/
public theorem isEffective_fpqcPrecoverage_of_zariskiDatum
    (h : ZariskiDescentDatumOverAffineCover.{v, u}) {S : Scheme.{u}}
    (𝒰 : PreZeroHypercover.{v} S) (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S)
    (D : QuasicoherentDescentData 𝒰.f) : D.IsEffective :=
  (isEffective_iff_exists_iso_pullFunctor_affineOpenRefinement 𝒰 h𝒰 D).2 (h 𝒰 h𝒰 D)

end QuasicoherentDescentData

end AlgebraicGeometry

end
