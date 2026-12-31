/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/AtlasOpenSubspace.lean and
StacksFrontier/AlgebraicGeometry/Size/FlatAtlasOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Preliminaries.SetTheory.FlatSurjective

/-!
# The size of a representable open subspace

Let `h_U ⟶ X` be a surjective flat morphism to a presheaf on the big fppf site of a scheme `S`.
The size of every scheme that represents an open subspace of `X` is bounded in terms of `U` alone.

## Main results

* `AlgebraicGeometry.Space.exists_openImmersion_surjective_flat_of_atlas`: an open subspace `h_V`
  of `X` has a surjective flat morphism `W ⟶ V` from an open subscheme `W` of `U`.
* `AlgebraicGeometry.Space.size_le_of_isOpenImmersion_of_flatAtlas`,
  `AlgebraicGeometry.Space.size_le_of_isOpenImmersion_of_atlas`:
  `size V ≤ max (2 ^ #U) (2 ^ size U)`, for a flat and for an étale morphism.
* `AlgebraicGeometry.Space.size_le_two_pow_two_pow_size_of_atlas`: `size V ≤ 2 ^ 2 ^ size U`. -/

@[expose] public section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `a : h_U ⟶ X` be surjective and flat, and `g : h_V ⟶ X` an open immersion.  There are an
open immersion `W ⟶ U` and a surjective flat morphism `W ⟶ V` in the site. -/
theorem exists_openImmersion_surjective_flat_of_atlas
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X}
    (hsurj : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hflat : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.Flat.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ X} (hg : IsOpenImmersion B S hS g) :
    ∃ (W : BigFppfOver B S hS) (j : W ⟶ U) (p : W ⟶ V),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
        _root_.AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map p) ∧
        _root_.AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map p) := by
  have hbc := MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda)
  have hsq := hsurj.rep.isPullback g
  refine ⟨hsurj.rep.pullback g, hsurj.rep.fst' g, hsurj.rep.snd g, ?_,
    hsurj.property_snd g, hflat.property g (hsurj.rep.fst g) (hsurj.rep.snd g) hsq⟩
  refine MorphismProperty.of_relative_map (P := MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)) (F := yoneda) ?_
  change IsOpenImmersion B S hS (yoneda.map (hsurj.rep.fst' g))
  rw [Functor.relativelyRepresentable.map_fst']
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip hg

/-- Let `a : h_U ⟶ X` be surjective and flat, and `g : h_V ⟶ X` an open immersion.  Then
`size V ≤ max (2 ^ #U) (2 ^ size U)`. -/
theorem size_le_of_isOpenImmersion_of_flatAtlas
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U V : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ X}
    (hsurj : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hflat : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.Flat.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    {g : yoneda.obj V ⟶ X} (hg : IsOpenImmersion B S hS g) :
    ((BigFppfOver.toScheme B S hS).obj V).size ≤
      max (2 ^ #((BigFppfOver.toScheme B S hS).obj U : Type u))
        (2 ^ ((BigFppfOver.toScheme B S hS).obj U).size) := by
  obtain ⟨W, j, p, hj, hps, hpf⟩ :=
    exists_openImmersion_surjective_flat_of_atlas B S hS hsurj hflat hg
  refine (Scheme.size_le_of_flat_of_surjective
    ((BigFppfOver.toScheme B S hS).map p)).trans (max_le_max ?_ ?_)
  · exact power_le_power_left two_ne_zero
      (mk_le_of_injective ((BigFppfOver.toScheme B S hS).map j).injective)
  · exact power_le_power_left two_ne_zero
      (Scheme.size_le_of_isOpenImmersion ((BigFppfOver.toScheme B S hS).map j))

/-- Étale morphisms are flat, for representable morphisms of presheaves. -/
private theorem presheaf_flat_of_etale {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ G}
    (h : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    (MorphismProperty.inverseImage (@Flat.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a :=
  MorphismProperty.relative_monotone (F := yoneda)
    (fun _ _ _ (_ : Etale _) ↦ (inferInstance : Flat _)) _ h

/-- Let `a : h_U ⟶ X` be surjective and étale, and `g : h_V ⟶ X` an open immersion.  Then
`size V ≤ max (2 ^ #U) (2 ^ size U)`. -/
theorem size_le_of_isOpenImmersion_of_atlas
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U V : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ X}
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hetale : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    {g : yoneda.obj V ⟶ X} (hg : IsOpenImmersion B S hS g) :
    ((BigFppfOver.toScheme B S hS).obj V).size ≤
      max (2 ^ #((BigFppfOver.toScheme B S hS).obj U : Type u))
        (2 ^ ((BigFppfOver.toScheme B S hS).obj U).size) :=
  size_le_of_isOpenImmersion_of_flatAtlas B S hS hsurj (presheaf_flat_of_etale B S hS hetale) hg

/-- Let `a : h_U ⟶ X` be surjective and étale, and `g : h_V ⟶ X` an open immersion.  Then
`size V ≤ 2 ^ 2 ^ size U`. -/
theorem size_le_two_pow_two_pow_size_of_atlas {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X}
    (hsurj : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hetale : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.Etale.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ X} (hg : IsOpenImmersion B S hS g) :
    ((BigFppfOver.toScheme B S hS).obj V).size ≤
      (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^
        ((BigFppfOver.toScheme B S hS).obj U).size := by
  obtain ⟨W, j, p, _, _, _⟩ := exists_openImmersion_surjective_flat_of_atlas B S hS hsurj
    (presheaf_flat_of_etale B S hS hetale) hg
  exact (Scheme.size_le_two_pow_two_pow_size_of_flat_of_surjective
    ((BigFppfOver.toScheme B S hS).map p)).trans <| power_le_power_left two_ne_zero <|
      power_le_power_left two_ne_zero <|
        Scheme.size_le_of_isOpenImmersion ((BigFppfOver.toScheme B S hS).map j)

end AlgebraicGeometry.Space
