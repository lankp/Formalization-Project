/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/QuasiAffineQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion

/-!
# A separated quasi-finite morphism of schemes is quasi-affine

A separated, quasi-compact, locally quasi-finite morphism `X ⟶ S` locally of finite type factors as
a quasi-compact open immersion into the normalization of `S` in `X` followed by an integral
morphism. Both are quasi-affine, hence so is the composition. The condition of finite type is not
part of Mathlib's `AlgebraicGeometry.LocallyQuasiFinite`; `Spec ℚ ⟶ Spec ℤ` is not quasi-affine.

## Main results

* `AlgebraicGeometry.isQuasiAffineHom_of_isAffineHom`: affine morphisms are quasi-affine.
* `AlgebraicGeometry.isQuasiAffineHom_of_isImmersion`: quasi-compact immersions are quasi-affine.
* `AlgebraicGeometry.isQuasiAffineHom_of_locallyQuasiFinite`: separated quasi-finite morphisms are
  quasi-affine (Tag 02LR).
* `AlgebraicGeometry.isSeparated_inf_quasiFinite_le_isQuasiAffineHom`: the same as an inclusion of
  properties of morphisms.
* `AlgebraicGeometry.exists_isAffineOpen_containing_finite_of_locallyQuasiFinite`: finitely many
  points of a separated quasi-finite scheme over an affine base lie in one affine open (Tag 07S0).

## References

* [Stacks Project, Lemma 37.43.2 (Tag 02LR)](https://stacks.math.columbia.edu/tag/02LR)
* [Stacks Project, Lemma 37.45.1 (Tag 07S0)](https://stacks.math.columbia.edu/tag/07S0)
* [Stacks Project, Lemma 28.30.5 (Tag 01ZY)](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Lemma 37.43.1 (Tag 03GW)](https://stacks.math.columbia.edu/tag/03GW)
* [Stacks Project, Lemma 29.13.3 (Tag 01SM)](https://stacks.math.columbia.edu/tag/01SM)
* [Stacks Project, Lemma 29.13.4 (Tag 01SN)](https://stacks.math.columbia.edu/tag/01SN)
* [Stacks Project, Lemma 28.28.2 (Tag 0BCK)](https://stacks.math.columbia.edu/tag/0BCK)
* [Stacks Project, Lemma 29.21.7 (Tag 02NG)](https://stacks.math.columbia.edu/tag/02NG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- An affine morphism of schemes is quasi-affine: the inverse image of an affine open of the target
is affine, hence quasi-affine. -/
lemma isQuasiAffineHom_of_isAffineHom [IsAffineHom f] : IsQuasiAffineHom f := by
  refine ⟨fun U hU ↦ ?_⟩
  have : IsAffine (f ⁻¹ᵁ U).toScheme := hU.preimage f
  infer_instance

/-- A quasi-compact immersion of schemes is quasi-affine: the inverse image of an affine open `U` of
the target is a quasi-compact locally closed subscheme of the affine scheme `U`. -/
@[ega "II 5.1.10" "(i), special case"]
lemma isQuasiAffineHom_of_isImmersion [IsImmersion f] [QuasiCompact f] :
    IsQuasiAffineHom f := by
  refine ⟨fun U hU ↦ ?_⟩
  have : CompactSpace (f ⁻¹ᵁ U).toScheme :=
    isCompact_iff_compactSpace.mp ((quasiCompact_iff_forall_isAffineOpen.mp ‹_›) U hU)
  have : IsAffine U.toScheme := hU
  exact Scheme.IsQuasiAffine.of_isImmersion (f ∣_ U)

/-- A separated quasi-finite morphism of schemes is quasi-affine. -/
@[stacks 02LR,
  ega "IV 18.12.12",
  ega "II 6.2.7" "more general",
  ega "III 4.4.12" "(i) quasi-affine",
  ega "IV 8.11.2" "more general",
  sga "1 VIII 6.2" "more general"]
theorem isQuasiAffineHom_of_locallyQuasiFinite [IsSeparated f] [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [QuasiCompact f] : IsQuasiAffineHom f := by
  rw [← f.toNormalization_fromNormalization]
  exact MorphismProperty.comp_mem _ _ _
    (isQuasiAffineHom_of_isImmersion f.toNormalization)
    (isQuasiAffineHom_of_isAffineHom f.fromNormalization)

/-- As a containment of morphism properties: the separated quasi-finite morphisms of schemes —
separated, locally quasi-finite, locally of finite type and quasi-compact — are quasi-affine. -/
@[stacks 02LR,
  ega "IV 18.12.12",
  ega "II 6.2.7",
  ega "III 4.4.12" "(i) quasi-affine",
  ega "IV 8.11.2" "more general",
  sga "1 VIII 6.2" "more general",
  sga "3 X 5.4" "more general"]
theorem isSeparated_inf_quasiFinite_le_isQuasiAffineHom :
    (@IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType ⊓ @QuasiCompact :
        MorphismProperty Scheme.{u}) ≤ @IsQuasiAffineHom := by
  rintro X S g ⟨⟨⟨_, _⟩, _⟩, _⟩
  exact isQuasiAffineHom_of_locallyQuasiFinite g

/-- Let `f : X ⟶ S` be a separated quasi-finite morphism of schemes with affine target. Then every
finite set of points of `X` is contained in a single affine open of `X`. -/
@[stacks 07S0]
theorem exists_isAffineOpen_containing_finite_of_locallyQuasiFinite [IsSeparated f]
    [LocallyQuasiFinite f] [LocallyOfFiniteType f] [IsAffine S] {E : Set X} (hE : E.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ U := by
  have : Finite E := hE.to_subtype
  choose V hV hxV _ using fun x : E ↦
    exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ (x : X))
  let U : X.Opens := ⨆ x : E, V x
  have hEU : E ⊆ (U : Set X) := fun x hx ↦ (le_iSup V ⟨x, hx⟩) (hxV ⟨x, hx⟩)
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp (by
    simpa [U] using isCompact_iUnion fun x : E ↦ (hV x).isCompact)
  have : Scheme.IsQuasiAffine ((⊤ : U.toScheme.Opens) : Scheme) := by
    simpa using (isQuasiAffineHom_iff (U.ι ≫ f)).mp
      (isQuasiAffineHom_of_locallyQuasiFinite (U.ι ≫ f)) ⊤ (isAffineOpen_top S)
  have : U.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion U.toScheme.topIso.inv
  obtain ⟨W, hW, hEW⟩ := DCAG.AmpleCluster.exists_affineOpen_containing_finite_of_isQuasiAffine
    (X := U.toScheme) (hE.preimage fun _ _ _ _ hab ↦ U.ι.isOpenEmbedding.injective hab)
  have : IsAffine W.toScheme := hW
  exact ⟨(W.ι ≫ U.ι).opensRange, isAffineOpen_opensRange _, fun x hx ↦
    Scheme.Hom.mem_opensRange.mpr ⟨⟨⟨x, hEU hx⟩,
      hEW (show U.ι (⟨x, hEU hx⟩ : U.toScheme) ∈ E by simpa using hx)⟩, rfl⟩⟩

end AlgebraicGeometry
