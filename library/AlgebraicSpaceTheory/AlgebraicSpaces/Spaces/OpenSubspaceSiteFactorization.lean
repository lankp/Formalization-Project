/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceSiteFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Open subspaces of a scheme are open subschemes

Let `T` be a scheme of the big fppf site of `S` and `W` a subfunctor of `h_T` whose
inclusion is an open immersion.  Then `W` is represented by a scheme of the site with an open
immersion to `T`.

## Main results

* `AlgebraicGeometry.Space.exists_isOpenImmersion_iso_of_isOpenImmersion_ι`
* `AlgebraicGeometry.Space.exists_isOpenImmersion_forall_factorsThrough_iff`

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A subfunctor `W` of `h_T` whose inclusion is an open immersion is isomorphic over `h_T` to `h_V`
for an open immersion `V ⟶ T` of the site. -/
theorem exists_isOpenImmersion_iso_of_isOpenImmersion_ι {T : BigFppfOver B S hS}
    (W : Subfunctor (yoneda.obj T)) (hW : IsOpenImmersion B S hS W.ι) :
    ∃ (V : BigFppfOver B S hS) (s : V ⟶ T),
      MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
          (BigFppfOver.toScheme B S hS) s ∧
        ∃ e : yoneda.obj V ≅ W.toFunctor, e.hom ≫ W.ι = yoneda.map s := by
  have hpb := hW.rep.isPullback (𝟙 (yoneda.obj T))
  have _ : IsIso (hW.rep.fst (𝟙 (yoneda.obj T))) := hpb.isIso_fst_of_isIso
  refine ⟨hW.rep.pullback (𝟙 (yoneda.obj T)), hW.rep.snd (𝟙 (yoneda.obj T)),
    hW.property_snd (𝟙 (yoneda.obj T)), asIso (hW.rep.fst (𝟙 (yoneda.obj T))), ?_⟩
  simpa using hpb.w

/-- If the inclusion of the subfunctor `W` of `h_T` is an open immersion, then there is an open
immersion `V ⟶ T` of the site through which a morphism `T' ⟶ T` factors if and only if
`h_{T'} ⟶ h_T` factors through `W`. -/
theorem exists_isOpenImmersion_forall_factorsThrough_iff {T : BigFppfOver B S hS}
    (W : Subfunctor (yoneda.obj T)) (hW : IsOpenImmersion B S hS W.ι) :
    ∃ (V : BigFppfOver B S hS) (s : V ⟶ T),
      MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
          (BigFppfOver.toScheme B S hS) s ∧
        ∀ (T' : BigFppfOver B S hS) (h : T' ⟶ T),
          (∃ t : T' ⟶ V, t ≫ s = h) ↔
            ∃ r : yoneda.obj T' ⟶ W.toFunctor, r ≫ W.ι = yoneda.map h := by
  obtain ⟨V, s, hs, e, he⟩ := exists_isOpenImmersion_iso_of_isOpenImmersion_ι B S hS W hW
  refine ⟨V, s, hs, fun T' h ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨yoneda.map t ≫ e.hom, by rw [Category.assoc, he, ← Functor.map_comp]⟩
  · rintro ⟨r, hr⟩
    refine ⟨yoneda.preimage (r ≫ e.inv), yoneda.map_injective ?_⟩
    rwa [Functor.map_comp, Functor.map_preimage, ← he, Category.assoc, Iso.inv_hom_id_assoc]

end AlgebraicGeometry.Space
