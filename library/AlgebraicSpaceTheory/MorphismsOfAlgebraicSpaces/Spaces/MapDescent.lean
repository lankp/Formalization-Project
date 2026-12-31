/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MapDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonal

/-!
# The comparison of two fibre products of algebraic spaces

For `f : X ⟶ Z`, `g : Y ⟶ Z` and `h : Z ⟶ T` the comparison `X ×[Z] Y ⟶ X ×[T] Y` is a base change
of the relative diagonal of `h`.

## Main results

* `CategoryTheory.Limits.pullback.mono_mapDesc`: the comparison is a monomorphism, in any category.
* `AlgebraicGeometry.Space.relativelyRepresentable_mapDesc`: the comparison is representable.
* `AlgebraicGeometry.Space.isClosedImmersion_mapDesc`,
  `AlgebraicGeometry.Space.isQuasiCompact_mapDesc`: it is a closed immersion if `h` is separated,
  and quasi-compact if `h` is quasi-separated.
* `AlgebraicGeometry.Space.presheaf_of_isPullback`,
  `AlgebraicGeometry.Space.isQuasiCompact_of_isPullback`: stability under base change of the
  property of morphisms given by a property of schemes, and of quasi-compactness.

## References

* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Limits

variable {C : Type v} [Category.{w} C]

/-- The canonical comparison `X ×[Z] Y ⟶ X ×[T] Y` induced by a morphism `Z ⟶ T` is a
monomorphism. -/
@[stacks 03KN "part (1): monomorphism",
  stacks 0ARQ "part (1): monomorphism"]
instance pullback.mono_mapDesc {X Y Z T : C} (f : X ⟶ Z) (g : Y ⟶ Z) (i : Z ⟶ T)
    [HasPullback f g] [HasPullback (f ≫ i) (g ≫ i)] :
    Mono (pullback.mapDesc f g i) where
  right_cancellation _ _ huv := pullback.hom_ext
    (by simpa [pullback.lift_fst] using huv =≫ pullback.fst (f ≫ i) (g ≫ i))
    (by simpa [pullback.lift_snd] using huv =≫ pullback.snd (f ≫ i) (g ≫ i))

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Transport along a base change -/

/-- The property `Q.presheaf` of morphisms of presheaves is stable under base change. -/
theorem presheaf_of_isPullback {Q : MorphismProperty (BigFppfOver B S hS)}
    {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : F ⟶ F'} {b : F ⟶ G} {p : F' ⟶ G'} {q : G ⟶ G'}
    (sq : IsPullback a b p q) (hp : Q.presheaf p) : Q.presheaf b :=
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) Q
  MorphismProperty.of_isPullback sq hp

/-- An isomorphism of presheaves has the property `Q.presheaf` if `Q` respects isomorphisms and
holds for identities. -/
theorem presheaf_of_isIso {Q : MorphismProperty (BigFppfOver B S hS)} (hQi : Q.RespectsIso)
    (hQ : ∀ U : BigFppfOver B S hS, Q (𝟙 U))
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G) [IsIso e] : Q.presheaf e := by
  have := hQi
  have hid : Q.presheaf (𝟙 F) := MorphismProperty.relative.of_exists
    (fun _ g ↦ ⟨_, g, 𝟙 _, by simpa using IsPullback.of_id_snd, hQ _⟩)
  simpa using MorphismProperty.RespectsIso.postcomp _ e (𝟙 F) hid

/-- Quasi-compactness of an algebraic space is invariant under isomorphism. -/
theorem isQuasiCompactSpace_of_iso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    (hF : IsQuasiCompactSpace B S hS F) : IsQuasiCompactSpace B S hS G := by
  obtain ⟨U, a, hcompact, hsurj, hetale⟩ := hF
  refine ⟨U, a ≫ e.hom, hcompact, MorphismProperty.RespectsIso.postcomp _ e.hom a hsurj, ?_⟩
  intro V φ hφ
  simpa using MorphismProperty.RespectsIso.postcomp _ e.hom _ (hetale V φ hφ)

/-- **Stacks 03HF.** In a cartesian square of algebraic spaces the base change `b` of a
quasi-compact morphism `p` is quasi-compact. -/
@[stacks 03HF]
theorem isQuasiCompact_of_isPullback {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : F ⟶ F'} {b : F ⟶ G} {p : F' ⟶ G'} {q : G ⟶ G'}
    (sq : IsPullback a b p q) (hp : IsQuasiCompact B S hS p) : IsQuasiCompact B S hS b :=
  fun W hW hWqc w ↦ isQuasiCompactSpace_of_iso B S hS
    ((IsPullback.of_hasPullback w b).paste_vert sq.flip).isoPullback.symm (hp W hW hWqc (w ≫ q))

/-! ### The two squares -/

/-! ### The properties of the comparison -/

/-- **Stacks 03KN, (1).** The comparison of fibre products is representable. -/
@[stacks 03KN "part (1): representable"]
theorem relativelyRepresentable_mapDesc (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
    (hZ : IsAlgebraicSpace B S hS Z) :
    yoneda.relativelyRepresentable (pullback.mapDesc f g h) :=
  MorphismProperty.of_isPullback (pullback_map_diagonal_isPullback f g h)
    (MorphismProperty.of_isPullback (isPullback_pullbackDiagonal_diag B S hS h)
      hZ.diagonal_representable)

/-- **Stacks 03KN, (3).** The comparison of fibre products is a closed immersion when `h : Z ⟶ T` is
separated. -/
@[stacks 03KN "part (3)", ega "I 5.4.2"]
theorem isClosedImmersion_mapDesc (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
    (hh : IsSeparated B S hS h) :
    IsClosedImmersion B S hS (pullback.mapDesc f g h) :=
  presheaf_of_isPullback B S hS (pullback_map_diagonal_isPullback f g h) hh

/-- **Stacks 03KN, (4).** The comparison of fibre products is quasi-compact when `h : Z ⟶ T` is
quasi-separated. -/
@[stacks 03KN "part (4)"]
theorem isQuasiCompact_mapDesc (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ T)
    (hh : IsQuasiSeparated B S hS h) :
    IsQuasiCompact B S hS (pullback.mapDesc f g h) :=
  isQuasiCompact_of_isPullback B S hS (pullback_map_diagonal_isPullback f g h) hh

end AlgebraicGeometry.Space

end
