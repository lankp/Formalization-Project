/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekFlatBaseChange

/-!
# The upper shriek functor of the diagonal

Let `S` be a Noetherian scheme, `f : X ⟶ Y` a flat morphism of `FTS S` and `W ⊆ X ×_Y X` an open
through which the diagonal factors as a closed immersion `Δ : X ⟶ W`.  Let `p` and `q` be the two
projections `W ⟶ X`.  Then `Δ^! (Lp^* f^! 𝒪_Y) ≅ 𝒪_X`.  This is a step in the proof of [Stacks, Tag
0E9W].

## Main definitions

* `DCAG.Duality.pullbackProjUpperShriekIso`: `Lp^* f^! 𝒪_Y ≅ q^! 𝒪_X`.
* `DCAG.Duality.diagonalUpperShriekIso`: `Δ^! (Lp^* f^! 𝒪_Y) ≅ 𝒪_X`.

## References

* [Stacks Project, Tag 0E9U](https://stacks.math.columbia.edu/tag/0E9U)
* [Stacks Project, Tag 0E9W](https://stacks.math.columbia.edu/tag/0E9W)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

namespace DiagonalUpperShriek

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)

/-- `X ×_Y X` as an object of `FTS S`. -/
abbrev productFTS : FTS S := FTS.mk (pullback.fst f.left f.left ≫ X.hom)

/-- The first projection `X ×_Y X ⟶ X` in `FTS S`. -/
abbrev fstHom : productFTS f ⟶ X := MorphismProperty.Over.homMk (pullback.fst f.left f.left) rfl

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The two projections `X ×_Y X ⟶ X` agree over `S`. -/
theorem snd_comp_hom : pullback.snd f.left f.left ≫ X.hom = pullback.fst f.left f.left ≫ X.hom := by
  have h : f.left ≫ Y.hom = X.hom := MorphismProperty.Over.w f
  rw [← h, ← Category.assoc, ← Category.assoc, pullback.condition]

/-- The second projection `X ×_Y X ⟶ X` in `FTS S`. -/
abbrev sndHom : productFTS f ⟶ X :=
  MorphismProperty.Over.homMk (pullback.snd f.left f.left) (snd_comp_hom f)

/-- The square of `X ×_Y X` over `X ⟶ Y ⟵ X` is cartesian. -/
theorem isPullback_fst_snd :
    IsPullback (fstHom f).left (sndHom f).left f.left f.left :=
  IsPullback.of_hasPullback f.left f.left

/-- The fibre product `X ×_Y X` is Noetherian. -/
instance isNoetherian_pullback : IsNoetherian (pullback f.left f.left) :=
  FTS.isNoetherian (productFTS f)

variable (D : f.left.DiagonalOpen)

/-- The inclusion `W ⟶ X ×_Y X` is an open immersion. -/
instance isOpenImmersion_ι : IsOpenImmersion D.ι := D.isOpenImmersion

/-- The diagonal `Δ : X ⟶ W` is a closed immersion. -/
instance isClosedImmersion_diag : IsClosedImmersion D.diag := D.isClosedImmersion

/-- The open `W ⊆ X ×_Y X` as an object of `FTS S`. -/
abbrev openFTS : FTS S := FTS.mk (D.ι ≫ pullback.fst f.left f.left ≫ X.hom)

/-- The open immersion `W ⟶ X ×_Y X` in `FTS S`. -/
abbrev ιHom : openFTS f D ⟶ productFTS f := MorphismProperty.Over.homMk D.ι rfl

/-- The underlying morphism of `ιHom f D` is an open immersion. -/
instance : IsOpenImmersion (ιHom f D).left := D.isOpenImmersion

/-- The diagonal `Δ : X ⟶ W` in `FTS S`. -/
abbrev diagHom : X ⟶ openFTS f D :=
  MorphismProperty.Over.homMk D.diag (by
    change D.diag ≫ D.ι ≫ pullback.fst f.left f.left ≫ X.hom = X.hom
    rw [← Category.assoc, D.fac, ← Category.assoc, pullback.diagonal_fst, Category.id_comp])

/-- The underlying morphism of `diagHom f D` is a closed immersion. -/
instance : IsClosedImmersion (diagHom f D).left := D.isClosedImmersion

/-- The open `W` is quasi-compact. -/
instance compactSpace_W : CompactSpace D.W := inferInstanceAs (CompactSpace (openFTS f D).left)

/-- The open `W` is quasi-separated. -/
instance quasiSeparatedSpace_W : QuasiSeparatedSpace D.W :=
  inferInstanceAs (QuasiSeparatedSpace (openFTS f D).left)

/-- The second projection `W ⟶ X` in `FTS S`. -/
abbrev sndRestrict : openFTS f D ⟶ X := ιHom f D ≫ sndHom f

/-- The diagonal `X ⟶ W` followed by the second projection is the identity. -/
theorem diagHom_comp_sndRestrict : diagHom f D ≫ sndRestrict f D = 𝟙 X := by
  ext1
  change D.diag ≫ D.ι ≫ pullback.snd f.left f.left = 𝟙 X.left
  rw [← Category.assoc, D.fac, pullback.diagonal_snd]

/-- The composite of the diagonal `X ⟶ W` and the second projection is proper. -/
instance isProper_diagHom_comp_sndRestrict : IsProper (diagHom f D ≫ sndRestrict f D).left := by
  rw [diagHom_comp_sndRestrict]
  exact inferInstanceAs (IsProper (𝟙 X.left))

/-- The identity of `X` is proper. -/
instance isProper_id_left : IsProper (𝟙 X : X ⟶ X).left := inferInstanceAs (IsProper (𝟙 X.left))

/-- The structure sheaf as an object of `D⁺_QCoh`. -/
abbrev structureSheafPlus (Z : Scheme.{u}) : quasiCoherentDerivedCategoryPlusOfModel Z :=
  ⟨DerivedPushforward.derivedStructureSheaf Z,
    DCAG.Duality.KoszulRegular.isBoundedBelow_singleFunctor_obj _⟩

end DiagonalUpperShriek

open DiagonalUpperShriek

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)
  (j : CompactificationOf (Over.mk f.left)) (D : f.left.DiagonalOpen) [Flat f.left]

/-- For `f` flat, the derived pullback of `f^! 𝒪_Y` along the first projection `X ×_Y X ⟶ X` is the
upper shriek of `𝒪_X` along the second.  See [Stacks, Tag 0E9U]. -/
def pullbackFstUpperShriekIso :
    (quasiCoherentDerivedPullback' (pullback.fst f.left f.left)).obj
        ((schemeShriek f j).obj (DerivedPushforward.derivedStructureSheaf Y.left)) ≅
      (schemeShriek (sndHom f) (baseChangeCompactification (isPullback_fst_snd f) j)).obj
        (DerivedPushforward.derivedStructureSheaf X.left) :=
  @asIso _ _ _ _ ((upperShriekBaseChangeMap (isPullback_fst_snd f) j).app
      (DerivedPushforward.derivedStructureSheaf Y.left))
    (isIso_upperShriekBaseChangeMap_app (isPullback_fst_snd f) j
      (DerivedPushforward.derivedStructureSheaf Y.left) (structureSheafPlus Y.left).property) ≪≫
    (schemeShriek (sndHom f) (baseChangeCompactification (isPullback_fst_snd f) j)).mapIso
      (ObjectProperty.isoMk _ (derivedPullbackStructureSheafIso f.left))

/-- The compactification of the second projection `W ⟶ X` that comes from that of `X ×_Y X ⟶ X`. -/
abbrev sndRestrictCompactification : CompactificationOf (Over.mk (sndRestrict f D).left) :=
  (baseChangeCompactification (isPullback_fst_snd f) j).precompOpen (ιHom f D).left

/-- For `f` flat, `Lp^* f^! 𝒪_Y ≅ q^! 𝒪_X` on `W`, for the two projections `p` and `q` to `X`. -/
def pullbackProjUpperShriekIso :
    (quasiCoherentDerivedPullback' D.proj).obj
        ((schemeShriek f j).obj (DerivedPushforward.derivedStructureSheaf Y.left)) ≅
      (schemeShriek (sndRestrict f D) (sndRestrictCompactification f j D)).obj
        (DerivedPushforward.derivedStructureSheaf X.left) :=
  ((quasiCoherentDerivedPullbackCompIso D.ι (pullback.fst f.left f.left)).app _).symm ≪≫
    (quasiCoherentDerivedPullback' D.ι).mapIso (pullbackFstUpperShriekIso f j) ≪≫
    ((upperShriekPrecompOpenIso (ιHom f D) (sndHom f)
      (baseChangeCompactification (isPullback_fst_snd f) j)).app _).symm

/-- `Δ^! (q^! 𝒪_X) ≅ 𝒪_X`, for the diagonal `Δ : X ⟶ W` and the second projection `q`. -/
def diagUpperShriekSndRestrictIso :
    (schemeShriek (diagHom f D) (properCompactification (diagHom f D))).obj
        ((schemeShriek (sndRestrict f D) (sndRestrictCompactification f j D)).obj
          (DerivedPushforward.derivedStructureSheaf X.left)) ≅
      DerivedPushforward.derivedStructureSheaf X.left :=
  (ObjectProperty.ι _).mapIso ((upperShriekCompIso (diagHom f D) (sndRestrict f D)
      (properCompactification (diagHom f D)) (sndRestrictCompactification f j D)
      (properCompactification (diagHom f D ≫ sndRestrict f D))).app
        (structureSheafPlus X.left)).symm ≪≫
    (ObjectProperty.ι _).mapIso ((upperShriekPlusCongr (diagHom_comp_sndRestrict f D)
      (properCompactification (diagHom f D ≫ sndRestrict f D))
      (properCompactification (𝟙 X))).app (structureSheafPlus X.left)) ≪≫
    (upperShriekProperIso (𝟙 X)).app _ ≪≫
    (twistedInverseImageIdIso X.left _).app _

/-- Let `S` be Noetherian, `f : X ⟶ Y` a flat morphism of `FTS S` and `W ⊆ X ×_Y X` an open through
which the diagonal factors as a closed immersion `Δ : X ⟶ W`, with first projection `p`.  Then `Δ^!
(Lp^* f^! 𝒪_Y) ≅ 𝒪_X`, for every compactification of `f` and the right adjoint `Δ^!` of `RΔ_*`.
This is a step in the proof of [Stacks, Tag 0E9W]. -/
def diagonalUpperShriekIso :
    (twistedInverseImage D.diag (isQuasicoherent_homology_derivedPushforward_of_qcqs D.diag)).obj
        ((quasiCoherentDerivedPullback' D.proj).obj
          ((schemeShriek f j).obj (DerivedPushforward.derivedStructureSheaf Y.left))) ≅
      DerivedPushforward.derivedStructureSheaf X.left :=
  (twistedInverseImage D.diag (isQuasicoherent_homology_derivedPushforward_of_qcqs D.diag)).mapIso
      (pullbackProjUpperShriekIso f j D) ≪≫
    ((upperShriekProperIso (diagHom f D)).app _).symm ≪≫
    diagUpperShriekSndRestrictIso f j D

end DCAG.Duality

end
