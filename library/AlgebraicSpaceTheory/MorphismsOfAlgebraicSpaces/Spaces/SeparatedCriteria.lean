/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae

/-!
# Separatedness of representable morphisms, sections and graphs

## Main definitions

* `AlgebraicGeometry.Space.graph`: the graph `X ⟶ X ×[Z] Y` of `f : X ⟶ Y` over `g : Y ⟶ Z`.

## Main results

* `AlgebraicGeometry.Space.isSeparated_iff_presheaf`,
  `AlgebraicGeometry.Space.isQuasiSeparated_iff_presheaf`: **Stacks 03KY, (2)**, a representable
  morphism is (quasi-)separated if and only if its represented base changes are.
* `AlgebraicGeometry.Space.mono_of_section`,
  `AlgebraicGeometry.Space.isClosedImmersion_of_isSeparated_of_section`: **Stacks 03KP**, a section
  is a monomorphism, and a closed immersion if the morphism is separated.
* `AlgebraicGeometry.Space.mono_graph`,
  `AlgebraicGeometry.Space.isClosedImmersion_graph_of_isSeparated`: **Stacks 03KO**, the same for
  the graph.

## References

* [Stacks Project, Tag 03KO](https://stacks.math.columbia.edu/tag/03KO)
* [Stacks Project, Tag 03KP](https://stacks.math.columbia.edu/tag/03KP)
* [Stacks Project, Tag 03KY](https://stacks.math.columbia.edu/tag/03KY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Separatedness is invariant under isomorphisms of arrows. -/
theorem isSeparated_arrow_mk_iso_iff {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : F ⟶ G} {p' : F' ⟶ G'} (e : Arrow.mk p ≅ Arrow.mk p') :
    IsSeparated B S hS p ↔ IsSeparated B S hS p' :=
  MorphismProperty.arrow_mk_iso_iff
    (MorphismProperty.diagonal (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))) e

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A represented base change of a representable `f` is the Yoneda image of a morphism of the site.
-/
private noncomputable def arrowIsoYonedaMapSnd {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f)
    {T : BigFppfOver B S hS} (g : yoneda.obj T ⟶ Y) :
    Arrow.mk (yoneda.map (hf.snd g)) ≅ Arrow.mk (pullback.snd f g) :=
  Arrow.isoMk (hf.isPullback g).isoPullback (Iso.refl _) (by simp)

/-- **Stacks 03KY, (2)**, separated case. A representable morphism of algebraic spaces is separated
if and only if its represented base changes are. -/
theorem isSeparated_iff_presheaf (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (_hY : IsAlgebraicSpace B S hS Y) (hf : yoneda.relativelyRepresentable f) :
    IsSeparated B S hS f ↔
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsSeparated.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f := by
  let _ : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsSeparated.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  rw [isSeparated_iff_forall_pullback B S hS hX f]
  refine ⟨fun h ↦ MorphismProperty.relative_of_snd hf fun T g ↦ ?_, fun h T g ↦ ?_⟩
  · exact (isSeparated_yoneda_map_iff B S hS _).1
      ((isSeparated_arrow_mk_iso_iff B S hS (arrowIsoYonedaMapSnd B S hS hf g)).2 (h T g))
  · exact (isSeparated_arrow_mk_iso_iff B S hS (arrowIsoYonedaMapSnd B S hS h.rep g)).1
      ((isSeparated_yoneda_map_iff B S hS _).2 (h.property_snd g))

/-- Quasi-separatedness is invariant under isomorphisms of arrows. -/
theorem isQuasiSeparated_arrow_mk_iso_iff {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : F ⟶ G} {p' : F' ⟶ G'} (e : Arrow.mk p ≅ Arrow.mk p') :
    IsQuasiSeparated B S hS p ↔ IsQuasiSeparated B S hS p' :=
  let P : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := fun _ _ q ↦ IsQuasiCompact B S hS q
  have : P.IsStableUnderBaseChange := ⟨fun sq hg ↦ isQuasiCompact_of_isPullback B S hS sq hg⟩
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  P.diagonal.arrow_mk_iso_iff e

/-- **Stacks 03KY, (2)**, quasi-separated case. A representable morphism of algebraic spaces is
quasi-separated if and only if its represented base changes are. -/
theorem isQuasiSeparated_iff_presheaf (f : X ⟶ Y) (_hX : IsAlgebraicSpace B S hS X)
    (_hY : IsAlgebraicSpace B S hS Y) (hf : yoneda.relativelyRepresentable f) :
    IsQuasiSeparated B S hS f ↔
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.QuasiSeparated.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f := by
  let _ : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.QuasiSeparated.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let _ : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.QuasiSeparated.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  rw [isQuasiSeparated_iff_forall_pullback B S hS f]
  refine ⟨fun h ↦ MorphismProperty.relative_of_snd hf fun T g ↦ ?_, fun h T g ↦ ?_⟩
  · exact (isQuasiSeparated_yoneda_map_iff B S hS _).1
      ((isQuasiSeparated_arrow_mk_iso_iff B S hS (arrowIsoYonedaMapSnd B S hS hf g)).2 (h T g))
  · exact (isQuasiSeparated_arrow_mk_iso_iff B S hS (arrowIsoYonedaMapSnd B S hS h.rep g)).1
      ((isQuasiSeparated_yoneda_map_iff B S hS _).2 (h.property_snd g))

/-! ### Sections and graphs -/

section Graph

variable {P V Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A section `s` of `p : P ⟶ V` is the comparison `V ×[P] P ⟶ V ×[V] P` of fibre products. -/
noncomputable def arrowIsoMapDescSection (p : P ⟶ V) (s : V ⟶ P) (hs : s ≫ p = 𝟙 V) :
    Arrow.mk (pullback.mapDesc s (𝟙 P) p) ≅ Arrow.mk s :=
  haveI : IsIso (pullback.fst s (𝟙 P)) := inferInstance
  haveI : IsIso (s ≫ p) := hs ▸ inferInstance
  haveI : IsIso (pullback.snd (s ≫ p) ((𝟙 P) ≫ p)) := inferInstance
  Arrow.isoMk (asIso (pullback.fst s (𝟙 P))) (asIso (pullback.snd (s ≫ p) ((𝟙 P) ≫ p)))
    (by
      change pullback.fst s (𝟙 P) ≫ s = _
      rw [pullback.condition]
      dsimp [pullback.mapDesc, pullback.map]
      rw [pullback.lift_snd])

/-- **Stacks 03KP, (1).** A section of a morphism is a monomorphism. -/
@[stacks 03KP "part (1): monomorphism"]
theorem mono_of_section (p : P ⟶ V) (s : V ⟶ P) (hs : s ≫ p = 𝟙 V) : Mono s :=
  have : IsSplitMono s := IsSplitMono.mk' ⟨p, hs⟩
  inferInstance

/-- **Stacks 03KP, (3).** A section of a separated morphism is a closed immersion. See also [SGA, 3
VIB 5.6.3]. -/
@[stacks 03KP "part (3)"]
theorem isClosedImmersion_of_isSeparated_of_section (p : P ⟶ V)
    (hp : IsSeparated B S hS p) (s : V ⟶ P) (hs : s ≫ p = 𝟙 V) :
    IsClosedImmersion B S hS s :=
  (MorphismProperty.arrow_mk_iso_iff _ (arrowIsoMapDescSection B S hS p s hs)).1
    (isClosedImmersion_mapDesc B S hS s (𝟙 P) p hp)

/-- The graph `X ⟶ X ×[Z] Y` of `f : X ⟶ Y` over `g : Y ⟶ Z`. -/
noncomputable def graph (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ pullback (f ≫ g) g :=
  pullback.lift (𝟙 X) f (by simp)

/-- The first component of the graph is the identity. -/
@[simp]
theorem graph_comp_fst (f : X ⟶ Y) (g : Y ⟶ Z) :
    graph B S hS f g ≫ pullback.fst (f ≫ g) g = 𝟙 X :=
  pullback.lift_fst _ _ _

/-- The second component of the graph of `f` is `f`. -/
@[simp]
theorem graph_comp_snd (f : X ⟶ Y) (g : Y ⟶ Z) :
    graph B S hS f g ≫ pullback.snd (f ≫ g) g = f :=
  pullback.lift_snd _ _ _

/-- **Stacks 03KO, (1).** The graph of a morphism is a monomorphism. -/
theorem mono_graph (f : X ⟶ Y) (g : Y ⟶ Z) : Mono (graph B S hS f g) :=
  mono_of_section B S hS (pullback.fst (f ≫ g) g) _ (graph_comp_fst B S hS f g)

/-- The first projection of `X ×[Z] Y` is isomorphic to the second projection of `Y ×[Z] X`. -/
private noncomputable def arrowIsoFstSnd (f : X ⟶ Y) (g : Y ⟶ Z) :
    Arrow.mk (pullback.fst (f ≫ g) g) ≅ Arrow.mk (pullback.snd g (f ≫ g)) :=
  Arrow.isoMk (pullbackSymmetry (f ≫ g) g) (Iso.refl X) (by simp)

/-- **Stacks 03KO, (3).** The graph of `f : X ⟶ Y` over a separated `g : Y ⟶ Z` is a closed
immersion. See also [EGA, I 5.3.11]. -/
@[ega "I 5.4.3"]
theorem isClosedImmersion_graph_of_isSeparated (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : IsSeparated B S hS g) :
    IsClosedImmersion B S hS (graph B S hS f g) := by
  have hrev : IsSeparated B S hS (pullback.snd g (f ≫ g)) :=
    isSeparated_pullback B S hS g (f ≫ g) hg
  exact isClosedImmersion_of_isSeparated_of_section B S hS _
    ((isSeparated_arrow_mk_iso_iff B S hS (arrowIsoFstSnd B S hS f g)).2 hrev) _
    (graph_comp_fst B S hS f g)

end Graph

end AlgebraicGeometry.Space

end
