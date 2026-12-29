/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineMemberBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineCechSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import SchemeTheory.Descent.BigSiteColimits.AffineGeneratedRelations

/-!
# The sections over an affine object are a base change of the sections over a member it lies over

The two base-change comparisons a family descent datum consumes are *member-wise*: the sections
over the double overlap of the `i`-th and the `j`-th member of a covering family are the base
change of the sections over the `j`-th member, and the sections over a triple overlap are the base
change of the sections over a double overlap.  Neither compares the sections over an overlap with
the sections over the object covered, so neither follows from a presentation of the module on the
site the covering lives in: what they need is a presentation on the slice at the *member*, which
is exactly what quasi-coherence supplies.

A global presentation on the slice at a member `V` is a presentation of the restricted module on
the *iterated* slice at `V`, while every statement about affine objects of a slice of an fppf site
is about a slice at an object of the fibred category.  The two sites are equivalent
(`CategoryTheory.Over.iteratedSliceEquiv`) and
`DCAG.SheafOfModules.hasGlobalPresentation_iteratedSliceLeft` carries the presentation across;
on the slice at the underlying object the base change is then
`SheafOfModules.bijective_liftBaseChange_of_exact_sections`, whose four exactness conditions are
discharged with no open hypothesis by
`AlgebraicGeometry.FibredSite.surjective_val_app_of_isColimit_of_isAffineOver` and
`AlgebraicGeometry.FibredSite.mem_range_val_app_of_isColimit_cokernelCofork_of_isAffineOver`.

Reading the result back is not an identity.  The object of the ambient slice which
`CategoryTheory.Over.iteratedSliceBackward` produces from `CategoryTheory.Over.mk a.left` is
`CategoryTheory.Over.mk (a.left ≫ V.hom)` and not the source of `a`, the two being equal only by
`CategoryTheory.Over.w a`, a proof field.  They are isomorphic by an isomorphism which is the
identity on underlying objects, and bijectivity of a base change is transported along a pair of
such identifications by `Module.BaseChange.bijective_liftBaseChange_of_comm`.

## Main results

* `Module.BaseChange.bijective_liftBaseChange_of_comm`: **bijectivity of a base change is carried
  by a commuting square of linear equivalences**, the one on the source linear over the base ring
  and the one on the target over the ring base changed to.

## Implementation notes

The commutative rings acting on the modules of sections are taken as explicit data together with
ring identifications with the rings of sections of the structure sheaf, as in
`AlgebraicGeometry.FibredSite.tautBasisOfIsAffineOverCoeffs`: the sections of a sheaf of modules
over a `Sheaf J RingCat` carry a ring and nothing more, while a base change needs a commutative
ring, and a caller already holds the module structures its own consumers are stated for.

Each identification of the sections of the iterated-slice reading with the sections of the module
is isolated in its own declaration, over an arbitrary sheaf of rings.  Both spellings denote the
same module, but unfolding the restriction along the equivalence of the two sites is expensive
once the sheaf of rings is the structure sheaf of a slice of an associated fppf site, and the
statements which use the identification are elaborated against the spelling they are stated in
rather than against the other one.

No instance is created.  Every ring acting on a module of sections is either an instance argument
of the statement or a local definition built by `Module.compHom` along the given ring
identification, and the scalar towers are `IsScalarTower.of_algebraMap_smul fun _ _ => rfl`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace Module.BaseChange

/-- **Bijectivity of a base change is carried by a commuting square of linear equivalences.**

Let `r : MT →ₗ[A] MW` and `r' : MT' →ₗ[A] MW'` be intertwined by an `A`-linear identification of
the two sources and a `Bc`-linear identification of the two targets.  Then the base change of `r`
along `A → Bc` is bijective as soon as the base change of `r'` is.

The identification of the targets is asked to be `Bc`-linear and not merely `A`-linear because the
base change is a map of `Bc`-modules; the one of the sources is `A`-linear, which is all that is
needed to base change it. -/
theorem bijective_liftBaseChange_of_comm
    {A Bc : Type*} [CommRing A] [CommRing Bc] [Algebra A Bc]
    {MT MT' MW MW' : Type*}
    [AddCommGroup MT] [Module A MT] [AddCommGroup MT'] [Module A MT']
    [AddCommGroup MW] [Module A MW] [Module Bc MW] [IsScalarTower A Bc MW]
    [AddCommGroup MW'] [Module A MW'] [Module Bc MW'] [IsScalarTower A Bc MW']
    (r : MT →ₗ[A] MW) (r' : MT' →ₗ[A] MW')
    (δ : MT ≃ₗ[A] MT') (ε : MW ≃ₗ[Bc] MW')
    (hcomm : ∀ n, ε (r n) = r' (δ n))
    (hbij : Function.Bijective (r'.liftBaseChange Bc)) :
    Function.Bijective (r.liftBaseChange Bc) := by
  set d : Bc ⊗[A] MT ≃ₗ[Bc] Bc ⊗[A] MT' := LinearEquiv.baseChange A Bc MT MT' δ with hd
  have key : ∀ z, ε (r.liftBaseChange Bc z) = r'.liftBaseChange Bc (d z) := by
    intro z
    induction z with
    | tmul b n =>
      rw [LinearMap.liftBaseChange_tmul, map_smul, hcomm, hd]
      simp [LinearMap.liftBaseChange_tmul]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  refine ⟨fun z z' hzz' => d.injective (hbij.1 ?_), fun m => ?_⟩
  · rw [← key, ← key, hzz']
  · obtain ⟨y, hy⟩ := hbij.2 (ε m)
    refine ⟨d.symm y, ε.injective ?_⟩
    rw [key, d.apply_symm_apply, hy]

end Module.BaseChange
