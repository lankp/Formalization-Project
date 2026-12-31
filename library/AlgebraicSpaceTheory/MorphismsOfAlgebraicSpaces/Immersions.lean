/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Immersions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding

/-!
# Immersions of algebraic spaces

Let `T` be a locally closed set of points of an algebraic space `X`. The complement of `closure T \
T` is an open subspace of `X`, in which `T` is closed.

## Main definitions

* `AlgebraicGeometry.Space.boundaryComplement`: the open subspace with point set `coborder T`.

## Main results

* `AlgebraicGeometry.Space.relativelyRepresentable_of_comp`,
  `AlgebraicGeometry.Space.isSeparated_of_comp`,
  `AlgebraicGeometry.Space.isImmersion_of_comp_of_isLocallySeparated`,
  `AlgebraicGeometry.Space.isClosedImmersion_of_comp_of_isSeparated`: **Stacks 0AGC**, properties of
  the first factor of a composite.
* `AlgebraicGeometry.Space.exists_isClosedImmersion_comp_ι_boundaryComplement`: **Stacks 04CE**, an
  immersion is a closed immersion followed by an open immersion.

## References

* [Stacks Project, Tag 04CE](https://stacks.math.columbia.edu/tag/04CE)
* [Stacks Project, Tag 06EC](https://stacks.math.columbia.edu/tag/06EC)
* [Stacks Project, Tag 0AGC](https://stacks.math.columbia.edu/tag/0AGC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

/-- Let `V` be the fibre product of `g ≫ f` and `t ≫ f`, and `q : V ⟶ Y ⨯ Y` the morphism given by
`g` and `t`. The fibre product of `q` and the diagonal of `Y` is the fibre product of `g` and `t`.
-/
theorem IsPullback.of_isPullback_diag {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {Z Y X T V W : C} (g : Z ⟶ Y) (f : Y ⟶ X) (t : T ⟶ Y) (pZ : V ⟶ Z) (pT : V ⟶ T)
    (hp : IsPullback pZ pT (g ≫ f) (t ≫ f)) (q : V ⟶ Y ⨯ Y) (wY : W ⟶ Y) (wV : W ⟶ V)
    (hd : IsPullback wY wV (diag Y) q)
    (hq₁ : q ≫ prod.fst = pZ ≫ g) (hq₂ : q ≫ prod.snd = pT ≫ t) :
    IsPullback (wV ≫ pZ) (wV ≫ pT) g t := by
  have e₁ : wY = (wV ≫ pZ) ≫ g := by
    simpa [Category.assoc, hq₁] using congrArg (· ≫ prod.fst) hd.w
  have e₂ : wY = (wV ≫ pT) ≫ t := by
    simpa [Category.assoc, hq₂] using congrArg (· ≫ prod.snd) hd.w
  refine .mk' (e₁.symm.trans e₂) (fun A m m' h₁ h₂ ↦ ?_) fun A a b h ↦ ?_
  · have hV : m ≫ wV = m' ≫ wV := hp.hom_ext (by simpa using h₁) (by simpa using h₂)
    exact hd.hom_ext (by rw [e₁]; simpa using congrArg (· ≫ g) h₁) hV
  · let l := hp.lift a b (by simpa using congrArg (· ≫ f) h)
    have hl : (a ≫ g) ≫ diag Y = l ≫ q := by
      apply prod.hom_ext
      · simp [l, hq₁]
      · simp [l, hq₂, h]
    exact ⟨hd.lift (a ≫ g) l hl, by simp [l], by simp [l]⟩

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 0AGC, (1), representable.** If `g ≫ f` is representable and the diagonal of `Y` is
representable, then `g` is representable. -/
@[stacks 0AGC "part (1): representable"]
theorem relativelyRepresentable_of_comp (hY : yoneda.relativelyRepresentable (diag Y))
    (g : Z ⟶ Y) (f : Y ⟶ X) (hgf : yoneda.relativelyRepresentable (g ≫ f)) :
    yoneda.relativelyRepresentable g := by
  refine (yoneda_relativelyRepresentable_iff_pullback_representable g).2 fun T ξ ↦ ?_
  set y := yonedaEquiv.symm ξ with hy
  obtain ⟨V, vT, vZ, hp⟩ := hgf (y ≫ f)
  obtain ⟨W, wV, wY, hd⟩ := hY (prod.lift (vZ ≫ g) (yoneda.map vT ≫ y))
  refine Functor.IsRepresentable.mk' (X := W) ?_
  have hpb : IsPullback (yoneda.map wV ≫ vZ) (yoneda.map wV ≫ yoneda.map vT) g y := by
    simpa using IsPullback.of_isPullback_diag g f y vZ (yoneda.map vT) hp _ wY
      (yoneda.map wV) hd (by simp) (by simp)
  simpa using hpb.flip.isoIsPullback _ _ (IsPullback.of_hasPullback y g)

/-- **Stacks 0AGC, (1), separated.** If `g ≫ f` is separated, then `g` is separated. -/
@[stacks 0AGC "part (1): separated", ega "I 5.5.1" "(v)"]
theorem isSeparated_of_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (hgf : IsSeparated B S hS (g ≫ f)) :
    IsSeparated B S hS g := by
  let P : MorphismProperty (BigFppfOver B S hS) :=
    MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)
  have _ : P.presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange P
  change IsClosedImmersion B S hS (pullback.diagonal (g ≫ f)) at hgf
  change IsClosedImmersion B S hS (pullback.diagonal g)
  exact MorphismProperty.of_isPullback (pullback.diagonal_comp_isPullback g f) hgf

/-- Let `R` be a multiplicative property of morphisms of schemes which is stable under base change.
If `g ≫ f` and the diagonal of `f` have `R` after every representable base change, then so has `g`.
-/
private theorem hasOfPostcompProperty_inverseImage_toScheme (R : MorphismProperty Scheme.{u})
    [R.IsMultiplicative] [R.IsStableUnderBaseChange] :
    (R.inverseImage (BigFppfOver.toScheme B S hS)).presheaf.HasOfPostcompProperty
      (R.inverseImage (BigFppfOver.toScheme B S hS)).presheaf.diagonal := by
  have _ : R.ContainsIdentities := (inferInstance : R.IsMultiplicative).toContainsIdentities
  have _ : R.IsStableUnderComposition := ⟨(inferInstance : R.IsMultiplicative).comp_mem⟩
  have _ : R.RespectsIso := (inferInstance : R.IsStableUnderBaseChange).respectsIso
  let Q : MorphismProperty (BigFppfOver B S hS) := R.inverseImage (BigFppfOver.toScheme B S hS)
  have _ : Q.RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  have _ : Q.ContainsIdentities := MorphismProperty.ContainsIdentities.inverseImage _
  have _ : Q.IsStableUnderComposition := MorphismProperty.IsStableUnderComposition.inverseImage _
  have _ : Q.IsMultiplicative := MorphismProperty.IsMultiplicative.mk
  have _ : Q.presheaf.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange Q
  have _ : Q.presheaf.IsMultiplicative := MorphismProperty.relative_isMultiplicative Q
  exact (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal
    (P := Q.presheaf) (Q := Q.presheaf.diagonal)).2 le_rfl

/-- **Stacks 0AGC, (2).** If `g ≫ f` is an immersion and `f` is locally separated, then `g` is an
immersion. -/
@[stacks 0AGC "part (2): immersion"]
theorem isImmersion_of_comp_of_isLocallySeparated (g : Z ⟶ Y) (f : Y ⟶ X)
    (hgf : IsImmersion B S hS (g ≫ f)) (hf : IsLocallySeparated B S hS f) :
    IsImmersion B S hS g :=
  (hasOfPostcompProperty_inverseImage_toScheme B S hS
    (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})).of_postcomp
      g f hf hgf

/-- **Stacks 0AGC, (3).** If `g ≫ f` is a closed immersion and `f` is separated, then `g` is a
closed immersion. -/
@[stacks 0AGC "part (3): closed immersion", ega "I 5.4.4"]
theorem isClosedImmersion_of_comp_of_isSeparated (g : Z ⟶ Y) (f : Y ⟶ X)
    (hgf : IsClosedImmersion B S hS (g ≫ f)) (hf : IsSeparated B S hS f) :
    IsClosedImmersion B S hS g :=
  (hasOfPostcompProperty_inverseImage_toScheme B S hS
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})).of_postcomp
      g f hf hgf

attribute [local instance] pointTopology

/-- **Stacks 06EC.** The open subspace of `X` with point set `coborder T`, the complement of
`closure T \ T`. -/
@[stacks 06EC "the open subspace U with |U| = |X| ∖ ∂T"]
noncomputable def boundaryComplement (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (T : Set (points B S hS X)) : Subfunctor X :=
  openSubspaceOfPoints B S hS X (coborder T)

/-- The point set of `AlgebraicGeometry.Space.boundaryComplement` is `coborder T`. -/
@[stacks 06EC "the point set of U is the complement of the boundary of T"]
theorem range_pointsMap_ι_boundaryComplement (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (T : Set (points B S hS X)) :
    Set.range (pointsMap B S hS (boundaryComplement B S hS X T).toFunctor
      (boundaryComplement B S hS X T).ι) = coborder T :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS (coborder T)

/-- **Stacks 06EC.** If `T` is locally closed, then `AlgebraicGeometry.Space.boundaryComplement` is
an open subspace. -/
@[stacks 06EC "U is an open subspace of X"]
theorem isOpenSubspace_boundaryComplement (hX : IsAlgebraicSpace B S hS X)
    {T : Set (points B S hS X)} (hT : IsLocallyClosed T) :
    IsOpenSubspace B S hS (boundaryComplement B S hS X T) :=
  isOpenSubspace_openSubspaceOfPoints B S hS hX _ hT.isOpen_coborder

/-- Let `U` be a subspace of `X` with point set `coborder T`. If `g : Z ⟶ U` has image `T` in `X`,
then its image is closed. -/
private theorem isClosed_range_pointsMap_of_range_eq_coborder {U : Subfunctor X}
    {T : Set (points B S hS X)}
    (hU : Set.range (pointsMap B S hS U.toFunctor U.ι) = coborder T) (g : Z ⟶ U.toFunctor)
    (hg : Set.range (pointsMap B S hS Z (g ≫ U.ι)) = T) :
    IsClosed (Set.range (pointsMap B S hS Z g)) := by
  have hcomp : ∀ z, pointsMap B S hS U.toFunctor U.ι (pointsMap B S hS Z g z) =
      pointsMap B S hS Z (g ≫ U.ι) z := fun z ↦ by rw [pointsMap_comp]; rfl
  have hRange : Set.range (pointsMap B S hS Z g) =
      pointsMap B S hS U.toFunctor U.ι ⁻¹' closure T := by
    refine Set.eq_of_subset_of_subset ?_ ?_
    · rintro y ⟨z, rfl⟩
      refine subset_closure ?_
      rw [← hg]
      exact ⟨z, (hcomp z).symm⟩
    · intro y hy
      have hyT : pointsMap B S hS U.toFunctor U.ι y ∈
          Set.range (pointsMap B S hS Z (g ≫ U.ι)) := by
        rw [hg]
        exact mem_coborder_iff_imp.mp (hU ▸ Set.mem_range_self y) hy
      obtain ⟨z, hz⟩ := hyT
      exact ⟨z, pointsMap_injective_of_mono B S hS U.ι ((hcomp z).trans hz)⟩
  rw [hRange]
  exact isClosed_closure.preimage (continuous_pointsMap B S hS U.ι)

/-- **Stacks 04CE.** The image of an immersion `i` is closed in the complement of its boundary. -/
@[stacks 04CE "the image is closed away from the boundary"]
theorem isClosed_range_pointsMap_of_comp_ι_boundaryComplement (i : Z ⟶ X)
    (g : Z ⟶ (boundaryComplement B S hS X (Set.range (pointsMap B S hS Z i))).toFunctor)
    (hg : g ≫ (boundaryComplement B S hS X (Set.range (pointsMap B S hS Z i))).ι = i) :
    IsClosed (Set.range (pointsMap B S hS Z g)) :=
  isClosed_range_pointsMap_of_range_eq_coborder B S hS
    (range_pointsMap_ι_boundaryComplement B S hS X _) g (by rw [hg])

/-- **Stacks 04CE.** An immersion is a closed immersion into the complement of its boundary,
followed by the inclusion of this open subspace. -/
@[stacks 04CE "an immersion is a closed immersion followed by an open immersion"]
theorem exists_isClosedImmersion_comp_ι_boundaryComplement
    (hX : IsAlgebraicSpace B S hS X) (hZ : IsAlgebraicSpace B S hS Z) (i : Z ⟶ X)
    (hi : IsImmersion B S hS i) :
    ∃ g : Z ⟶ (boundaryComplement B S hS X (Set.range (pointsMap B S hS Z i))).toFunctor,
      IsClosedImmersion B S hS g ∧
        g ≫ (boundaryComplement B S hS X (Set.range (pointsMap B S hS Z i))).ι = i := by
  have hU : IsOpenSubspace B S hS (boundaryComplement B S hS X
      (Set.range (pointsMap B S hS Z i))) :=
    isOpenSubspace_boundaryComplement B S hS hX
      (isLocallyClosed_range_pointsMap_of_isImmersion B S hS hX i hi)
  obtain ⟨g, hg⟩ := (factorsThrough_openSubspace_iff_points B S hS hX hZ _ hU i).2
    ((range_pointsMap_ι_boundaryComplement B S hS X _).symm ▸ subset_coborder)
  have _ : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hgi : IsImmersion B S hS g :=
    MorphismProperty.of_isPullback
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 Z) (snd := g) (f := i)
        (g := (boundaryComplement B S hS X (Set.range (pointsMap B S hS Z i))).ι)
        ⟨by simpa using hg.symm⟩) hi
  exact ⟨g, (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hU.1 g hgi).2
    (isClosed_range_pointsMap_of_comp_ι_boundaryComplement B S hS i g hg), hg⟩

end AlgebraicGeometry.Space

end
