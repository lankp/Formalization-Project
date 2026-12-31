/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, names, texts,
proofs; the structure for the result replaced by an existence statement.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ContainmentLocus
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.SupportedInIso

/-!
# The Hilbert functor of a closed subscheme

Let $i : X \to Y$ be a closed immersion of schemes over $S$.

## Main definitions

* `DCAG.Hilbert.HilbertFamily.map`: a Hilbert family in $X$ as a Hilbert family in $Y$.

## Main results

* `DCAG.Hilbert.exists_isClosedImmersion_representsHilbertFunctorOfRank`: if the Hilbert functor of
  $Y$ is representable, then that of $X$ is represented by a closed subscheme of the Hilbert scheme
  of $Y$.

## References

* [Stacks Project, Tag 0B97](https://stacks.math.columbia.edu/tag/0B97)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}} {X Y : Over S} (i : X ⟶ Y) [IsClosedImmersion i.left] {d : ℕ}

/-- For a closed immersion `X ⟶ Y` over `S` the morphism `X ×_S T ⟶ Y ×_S T` is a closed immersion.
-/
instance isClosedImmersion_familyAmbientMap (T : Over S) :
    IsClosedImmersion (familyAmbientMap i T) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_familyAmbientMap i T) ‹_›

/-- The ideal sheaf of `X ×_S T'` in `Y ×_S T'` is the inverse image of that of `X ×_S T` in
`Y ×_S T`. -/
theorem ker_familyAmbientMap_comap {T' T : Over S} (g : T' ⟶ T) :
    (familyAmbientMap i T).ker.comap (familyBaseChangeMap Y g) = (familyAmbientMap i T').ker := by
  have sq : IsPullback (familyAmbientMap i T') (familyBaseChangeMap X g) (familyBaseChangeMap Y g)
      (familyAmbientMap i T) := by
    refine (IsPullback.of_bot (h₁₁ := familyBaseChangeMap X g) (h₃₁ := g.left) ?_
      (familyAmbientMap_familyBaseChangeMap i g).symm (isPullback_familyBaseChangeMap Y g)).flip
    rw [familyAmbientMap_hom, familyAmbientMap_hom]
    exact isPullback_familyBaseChangeMap X g
  exact IsClosedImmersion.ker_comap_of_isPullback sq

namespace HilbertFamily

/-- **The Hilbert family in `Y` of a Hilbert family in a closed subscheme `X` of `Y`**: the direct
image of its ideal sheaf under `X ×_S T ⟶ Y ×_S T`. -/
def map {T : Over S} (Z : HilbertFamily X T d) : HilbertFamily Y T d where
  ideal := Z.ideal.map (familyAmbientMap i T)
  isFiniteLocallyFreeOfRank :=
    Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_map _ _ (familyAmbientMap_hom i T)
      Z.isFiniteLocallyFreeOfRank

/-- The ideal sheaf of `Z.map i` is the direct image of that of `Z`. -/
theorem map_ideal {T : Over S} (Z : HilbertFamily X T d) :
    (Z.map i).ideal = Z.ideal.map (familyAmbientMap i T) :=
  rfl

/-- The inverse image in `X ×_S T` of the ideal sheaf of `Z.map i` is that of `Z`. -/
theorem map_ideal_comap {T : Over S} (Z : HilbertFamily X T d) :
    (Z.map i).ideal.comap (familyAmbientMap i T) = Z.ideal :=
  Scheme.IdealSheafData.comap_map_eq_of_isClosedImmersion_comp _ _

/-- A Hilbert family in `X` is determined by its Hilbert family in `Y`. -/
theorem map_injective (T : Over S) :
    Function.Injective (map i : HilbertFamily X T d → HilbertFamily Y T d) := fun Z W h ↦
  HilbertFamily.ext (by rw [← map_ideal_comap i Z, h, map_ideal_comap])

/-- **A Hilbert family in `Y` comes from `X` if and only if its ideal sheaf contains that of
`X ×_S T`.** -/
theorem exists_map_eq_iff {T : Over S} (W : HilbertFamily Y T d) :
    (∃ Z : HilbertFamily X T d, Z.map i = W) ↔ (familyAmbientMap i T).ker ≤ W.ideal := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Z, rfl⟩
    exact Scheme.Hom.le_ker_comp _ _
  · have h' := (IsClosedImmersion.exists_comp_eq_iff_ker_le (familyAmbientMap i T)
      W.ideal.subschemeι).mpr (h.trans_eq W.ideal.ker_subschemeι.symm)
    exact ⟨⟨W.ideal.comap _, Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_comap _ h'
      (familyAmbientMap_hom i T) W.isFiniteLocallyFreeOfRank⟩,
      HilbertFamily.ext (Scheme.IdealSheafData.map_comap_eq_of_exists_comp_eq _ h')⟩

/-- The passage from families in `X` to families in `Y` commutes with base change. -/
theorem baseChange_map {T' T : Over S} (g : T' ⟶ T) (Z : HilbertFamily X T d) :
    baseChange Y g (Z.map i) = (baseChange X g Z).map i := by
  obtain ⟨W, hW⟩ := (exists_map_eq_iff i (baseChange Y g (Z.map i))).mpr <| by
    rw [← ker_familyAmbientMap_comap i g]
    exact Scheme.IdealSheafData.comap_mono _ ((exists_map_eq_iff i _).mp ⟨Z, rfl⟩)
  rw [← hW]
  refine congrArg (map i) (HilbertFamily.ext ?_)
  rw [← map_ideal_comap i W, hW, baseChange_ideal, baseChange_ideal,
    ← Scheme.IdealSheafData.comap_comp, familyAmbientMap_familyBaseChangeMap,
    Scheme.IdealSheafData.comap_comp, map_ideal_comap]

end HilbertFamily

/-- The family of a morphism `g` to a scheme that represents the Hilbert functor is the base change
along `g` of the family of the identity. -/
theorem RepresentsHilbertFunctorOfRank.family_comp {H T' T : Over S}
    (h : RepresentsHilbertFunctorOfRank X H d) (g : T' ⟶ T) (f : T ⟶ H) :
    h.family (g ≫ f) = baseChange X g (h.family f) :=
  HilbertFamily.ext (h.naturality g f)

/-- **The Hilbert scheme of a closed subscheme** [Stacks, Tag 0B97]: if `X ⟶ Y` is a closed
immersion over `S` and `H_Y` represents the degree-`d` Hilbert functor of `Y`, then a closed
subscheme of `H_Y` represents that of `X`, compatibly with the passage from families in `X` to
families in `Y`. -/
@[stacks 0B97]
theorem exists_isClosedImmersion_representsHilbertFunctorOfRank {H_Y : Over S}
    (hY : RepresentsHilbertFunctorOfRank Y H_Y d) :
    ∃ (H_X : Over S) (hX : RepresentsHilbertFunctorOfRank X H_X d) (j : H_X ⟶ H_Y),
      IsClosedImmersion j.left ∧
        ∀ {T : Over S} (f : T ⟶ H_X), hY.family (f ≫ j) = (hX.family f).map i := by
  obtain ⟨W, j, hj, hW⟩ :=
    (hY.family (𝟙 H_Y)).exists_isClosedImmersion_comp_eq_iff (familyAmbientMap i H_Y)
  have key {T : Over S} (g : T ⟶ H_Y) :
      (∃ h : T ⟶ W, h ≫ j = g) ↔ ∃ Z : HilbertFamily X T d, Z.map i = hY.family g := by
    rw [hW, HilbertFamily.exists_map_eq_iff, ker_familyAmbientMap_comap, ← hY.family_comp,
      Category.comp_id]
  have : Mono j := Over.mono_of_mono_left j
  choose F hF using fun (T : Over S) (f : T ⟶ W) ↦ (key (f ≫ j)).mp ⟨f, rfl⟩
  have hbij (T : Over S) : Function.Bijective (F T) := by
    refine ⟨fun f g h ↦ ?_, fun Z ↦ ?_⟩
    · exact (cancel_mono j).mp (hY.family.injective (by rw [← hF, ← hF, h]))
    · obtain ⟨f, hf⟩ := (key (hY.family.symm (Z.map i))).mpr
        ⟨Z, (hY.family.apply_symm_apply _).symm⟩
      exact ⟨f, HilbertFamily.map_injective i T
        (by rw [hF, hf, hY.family.apply_symm_apply])⟩
  refine ⟨W, ⟨fun {T} ↦ Equiv.ofBijective (F T) (hbij T), fun g f ↦ ?_⟩, j, hj,
    fun f ↦ (hF _ f).symm⟩
  refine congrArg HilbertFamily.ideal (HilbertFamily.map_injective i _ ?_ :
    F _ (g ≫ f) = baseChange X g (F _ f))
  rw [hF, ← HilbertFamily.baseChange_map, hF, Category.assoc, hY.family_comp]

end DCAG.Hilbert

end
