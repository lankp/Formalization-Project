/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/DifferentCentres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.Divisors.Iterated

/-!
# Strict transforms for two centres differing by an effective Cartier divisor

Let `S` be a scheme, let `I` be a quasi-coherent ideal sheaf on `S` and let `D` be an effective
Cartier divisor on `S`. [Stacks, Tag 080H] says that blowing up `S` in `I * D` gives the same
scheme over `S` as blowing up it in `I` — part (1) — and that for a morphism `f : X ⟶ S` and a
sheaf of `𝒪_X`-modules `F` with no nonzero local sections supported in `f^{-1}D`, the two strict
transforms of `F` agree under the induced identification of the two base changes — part (2).

**Part (2) is proved here**, taking the isomorphism of blowups of part (1) as the hypothesis `e`
the tag's own statement of part (2) uses. Part (1) is not in the repository; see the
implementation notes.

The content of part (2) is that enlarging the centre from `I` to `I * D` does not enlarge the
submodule of supported sections that is divided out: over the complement of the exceptional
preimage of the first blowup the projection `pr_X` of the base change is an open immersion
([Stacks, Tag 02OS] part (1), the instance
`AlgebraicGeometry.isIso_blowUpToBase_restrict_compl_support`), so there `pr_X^* F` is a
restriction of `F` along an open immersion and the hypothesis on `F` applies. The two quotient
maps out of `pr_X^* F` then have the same kernel.

## Main results

* `AlgebraicGeometry.Scheme.Modules.supportedSections_eq_zero_of_restrict_open`: a section over
  an open `U` vanishes as soon as the restriction of the module to `U` has no nonzero sections
  supported in the inverse image of the subset.

## Implementation notes

**Part (1) of the tag is not in the repository**, which is why
`DCAG.StrictTransform.exists_baseChange_iso_sheaf_iso_mul` takes the isomorphism `e` of the two
blowups over `S` as a hypothesis: that is exactly how the source states part (2), whose statement
is about the identification part (1) provides. Part (1) is the composite of [Stacks, Tag 080A]
(blowing up `I` and then the inverse image of `D` is blowing up `I * D`) with [Stacks, Tag 0807]
(the blowup of an effective Cartier divisor is an isomorphism) applied to the inverse image of
`D` on the blowup of `I`, which is an effective Cartier divisor by [Stacks, Tag 0809]. Of those
three, only 0807 is in the repository —
`DCAG.Blowup.isIso_blowUpToBase_of_isEffectiveCartierDivisor`
(`library/SchemeTheory/Divisors/CartierCentre.lean`) — and 080A needs two further
absent tags, 01WU and 07ZV, that a product of effective Cartier divisors is one and conversely
each factor is, plus 01WW, that the inverse image of a product of ideal sheaves is the product
of the inverse images. So part (1) is a chain of five absent tags rather than a single step.
Only `e` is missing here; everything else about part (2) is unconditional.

The general form
`DCAG.StrictTransform.exists_sheaf_iso_of_preimage_exceptionalPreimage_union` mentions no
blowup and no divisor: all it needs is the identification `g` of the two base changes over `X`,
the set identity for the exceptional preimages, and the vanishing of the supported sections of
`pr_X^* F` in the extra subset over opens disjoint from the first exceptional preimage. That is
the same division of labour as
`DCAG.StrictTransform.iso_preimage_exceptionalPreimage`, and it is what keeps the blowup
instance a three-line application. The comparison itself is
`DCAG.Abelian.isoOfEpiSameKernel` for the two quotient maps, read over the open
`g^{-1}(exceptionalComplement f b' E')` — written with the *open*
`DCAG.StrictTransform.exceptionalComplement` rather than as the complement of the closed
`DCAG.StrictTransform.exceptionalPreimage`, since a `compl_compl` rewrite under a binder does
not fire.

Both quotient maps become isomorphisms over that open and both targets have no sections
supported in its complement; for the strict transform in the smaller centre `I` that last fact
is *not* its defining property but
`AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule_union_eq` applied to it, which is
where the hypothesis on `F` enters.

The statements are given for an arbitrary module `F`, with no quasi-coherence hypothesis, which
is more general than the tag: `DCAG.StrictTransform.sheaf` is a cokernel and needs none.

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080H](https://stacks.math.columbia.edu/tag/080H)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A section of `F` over an open `U` which is supported in a subset `Z` vanishes, as soon as the
restriction of `F` to `U` has no nonzero sections supported in the inverse image of `Z`. This is
the converse direction of
`AlgebraicGeometry.Scheme.Modules.supportedSections_eq_zero_of_restrict`, read at the top open of
`U`. -/
public theorem supportedSections_eq_zero_of_restrict_open (G : X.Modules) (Z : Set X)
    (U : X.Opens)
    (h : ∀ (U' : U.toScheme.Opens) (t : Γ(G.restrict U.ι, U')),
      t ∈ (supportedSectionsSubmodule (U.ι.base ⁻¹' Z)
        (G.restrict U.ι)).toSubmodule.obj (op U') → t = 0)
    (s : Γ(G, U)) (hs : s ∈ (supportedSectionsSubmodule Z G).toSubmodule.obj (op U)) :
    s = 0 := by
  have himg : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := Scheme.Opens.ι_image_top U
  replace hs := (mem_supportedSectionsSubmodule_iff Z G U s).mp hs
  have hmem : G.presheaf.map (eqToHom himg).op s ∈
      (supportedSectionsSubmodule (U.ι.base ⁻¹' Z)
        (G.restrict U.ι)).toSubmodule.obj (op (⊤ : U.toScheme.Opens)) := by
    refine (mem_supportedSectionsSubmodule_iff (U.ι.base ⁻¹' Z) (G.restrict U.ι) ⊤ _).mpr ?_
    intro x hx hxZ
    have hxImg : U.ι.base x ∈ U.ι ''ᵁ (⊤ : U.toScheme.Opens) := ⟨x, trivial, rfl⟩
    have h0 := ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app U.ι x G hx)
      (G.presheaf.map (eqToHom himg).op s)
    have hRHS : (ConcreteCategory.hom (G.presheaf.germ
        (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) (U.ι.base x) hxImg))
        (G.presheaf.map (eqToHom himg).op s) = 0 :=
      (TopCat.Presheaf.germ_res_apply G.presheaf (eqToHom himg) (U.ι.base x) hxImg s).trans
        (hs (U.ι.base x) x.2 hxZ)
    have hz : (ConcreteCategory.hom ((restrictStalkNatIso U.ι x).hom.app G))
        ((ConcreteCategory.hom ((G.restrict U.ι).presheaf.germ ⊤ x hx))
          (G.presheaf.map (eqToHom himg).op s)) = 0 :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans (h0.trans hRHS)
    exact (ConcreteCategory.bijective_of_isIso
      ((restrictStalkNatIso U.ι x).hom.app G)).injective (hz.trans (map_zero _).symm)
  exact (ConcreteCategory.bijective_of_isIso (G.presheaf.map (eqToHom himg).op)).injective
    ((h ⊤ _ hmem).trans (map_zero _).symm)

/-- Over an open `U` on which `p` is an open immersion, the restriction of `p^* F` to `U` has no
nonzero sections supported in the inverse image of a subset in which `F` has none. -/
public theorem supportedSections_restrict_pullback_eq_zero {Y : Scheme.{u}} (p : X ⟶ Y)
    (Z : Set Y) (F : Y.Modules)
    (hF : ∀ (U : Y.Opens) (s : Γ(F, U)),
      s ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op U) → s = 0)
    (U : X.Opens) [IsOpenImmersion (U.ι ≫ p)]
    (U' : U.toScheme.Opens) (t : Γ(((Scheme.Modules.pullback p).obj F).restrict U.ι, U'))
    (ht : t ∈ (supportedSectionsSubmodule (U.ι.base ⁻¹' (p.base ⁻¹' Z))
      (((Scheme.Modules.pullback p).obj F).restrict U.ι)).toSubmodule.obj (op U')) : t = 0 := by
  have hset : (U.ι ≫ p).base ⁻¹' Z = U.ι.base ⁻¹' (p.base ⁻¹' Z) := rfl
  have h0 := supportedSections_eq_zero_of_pullback (U.ι ≫ p) Z F hF
  rw [hset] at h0
  exact supportedSections_eq_zero_of_mono _
    (((restrictFunctorIsoPullback U.ι).app ((Scheme.Modules.pullback p).obj F)).hom ≫
      ((Scheme.Modules.pullbackComp U.ι p).app F).hom) inferInstance h0 U' t ht

end AlgebraicGeometry.Scheme.Modules

end
