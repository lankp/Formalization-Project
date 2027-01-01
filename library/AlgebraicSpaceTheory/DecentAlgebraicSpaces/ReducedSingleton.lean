/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ReducedSingleton.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; reduced to the
declarations that this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceAt
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Properties.Regular
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ClosedImmersionLocalCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MonoToZeroDimensionalLocalSpectra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.LocalProperties.Noetherian

/-!
# Reduced algebraic spaces with one point

An algebraic space `F` over `S` is reduced with exactly one point if and only if there is a
surjective flat morphism `Spec k ⟶ F` from the spectrum of a field, which may be chosen locally of
finite type.  It is moreover locally Noetherian if and only if there is one that is locally of
finite presentation.  Then every monomorphism to `F` has an empty source or is an isomorphism.

The *residual space* of an algebraic space `X` at a point `x` is such a space with a monomorphism to
`X` whose image is `{x}`.  At a closed point of a locally Noetherian space it is the reduced closed
subspace on `{x}`.

## Main definitions

* `AlgebraicGeometry.Space.HasFlatFieldCover`: there is a surjective flat morphism from the spectrum
  of a field.
* `AlgebraicGeometry.Space.HasLocallyOfFiniteTypeFlatFieldCover`,
  `AlgebraicGeometry.Space.HasLocallyOfFinitePresentationFlatFieldCover`: one that is locally of
  finite type, or of finite presentation.

## Main results

* `AlgebraicGeometry.Space.isReduced_and_singleton_points_iff_hasFlatFieldCover`,
  `AlgebraicGeometry.Space.hasFlatFieldCover_iff_hasLocallyOfFiniteTypeFlatFieldCover`: an algebraic
  space is reduced with one point if and only if it has a surjective flat morphism from the spectrum
  of a field, which can be taken locally of finite type ([Stacks, Tag 06QW]).
* `AlgebraicGeometry.Space.isReduced_locallyNoetherian_singleton_iff_hasFinitePresentationCover`: an
  algebraic space is reduced and locally Noetherian with one point if and only if it has a
  surjective flat morphism, locally of finite presentation, from the spectrum of a field ([Stacks,
  Tag 06QX]).
* `AlgebraicGeometry.Space.isEmpty_points_or_isIso_of_mono_to_fieldSpectrum`,
  `AlgebraicGeometry.Space.isEmpty_points_or_isIso_of_mono_of_hasFinitePresentationCover`:
  Stacks 06MG and 06QY, on monomorphisms.
* `AlgebraicGeometry.Space.isResidualSpaceAt_ι_reducedClosedSubspace`: the residual space at a
  closed point.
* `AlgebraicGeometry.Space.isClosed_singleton_iff_exists_isResidualSpaceAt_isClosedImmersion`: a
  point of a locally Noetherian space is closed if and only if it has a residual space that is a
  closed subspace.

## Implementation notes

The spectrum of a field over `S` is an object of the site whose scheme is isomorphic to `Spec k`:
the site has all schemes up to a bound on their size, but not each of them as an object.

## References

* [Stacks Project, Tag 06MG](https://stacks.math.columbia.edu/tag/06MG)
* [Stacks Project, Tag 06QW](https://stacks.math.columbia.edu/tag/06QW)
* [Stacks Project, Tag 06QX](https://stacks.math.columbia.edu/tag/06QX)
* [Stacks Project, Tag 06QY](https://stacks.math.columbia.edu/tag/06QY)
* [Stacks Project, Tag 06QZ](https://stacks.math.columbia.edu/tag/06QZ)
* [Stacks Project, Tag 06R0](https://stacks.math.columbia.edu/tag/06R0)
* [Stacks Project, Tag 06R1](https://stacks.math.columbia.edu/tag/06R1)
* [Stacks Project, Tag 0H1U](https://stacks.math.columbia.edu/tag/0H1U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Shortcut instance: instance search for products of presheaves on the big fppf site times
out in Lean v4.35.0. -/
local instance (priority := high) hasLimitsOfShape_discrete_presheaf_reducedSingleton
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (J : Type) : HasLimitsOfShape (Discrete J) ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  functorCategoryHasLimitsOfShape

/-! ### Flat field covers -/

/-- There is a surjective flat morphism to `F` from an object of the site whose underlying
scheme is the spectrum of a field. -/
abbrev HasFlatFieldCover (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (T : BigFppfOver B S hS) (k : Type u) (hk : Field k),
    letI : Field k := hk
    Nonempty (((BigFppfOver.toScheme B S hS).obj T) ≅ Spec (.of k)) ∧
      ∃ f : yoneda.obj T ⟶ F, IsSurjective B S hS f ∧ IsFlat B S hS f

/-- A surjective flat field-spectrum cover which is locally of finite type. -/
abbrev HasLocallyOfFiniteTypeFlatFieldCover (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (T : BigFppfOver B S hS) (k : Type u) (hk : Field k),
    letI : Field k := hk
    Nonempty (((BigFppfOver.toScheme B S hS).obj T) ≅ Spec (.of k)) ∧
      ∃ f : yoneda.obj T ⟶ F, IsLocallyOfFiniteType B S hS f ∧
        IsSurjective B S hS f ∧ IsFlat B S hS f

/-- A surjective flat field-spectrum cover which is locally of finite presentation. -/
abbrev HasLocallyOfFinitePresentationFlatFieldCover
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (T : BigFppfOver B S hS) (k : Type u) (hk : Field k),
    letI : Field k := hk
    Nonempty (((BigFppfOver.toScheme B S hS).obj T) ≅ Spec (.of k)) ∧
      ∃ f : yoneda.obj T ⟶ F, IsLocallyOfFinitePresentation B S hS f ∧
        IsSurjective B S hS f ∧ IsFlat B S hS f

/-! ### Morphisms from the spectrum of a residue field -/

/-- The spectrum of the residue field at `f y` is locally of finite type over `X`, for `f` an open
immersion and `y` a closed point of its source. -/
private theorem residueFieldMap_locallyOfFiniteType_of_isClosed_singleton
    {X Y : Scheme.{u}} (f : Y ⟶ X) [_root_.AlgebraicGeometry.IsOpenImmersion f] (y : Y)
    (hy : IsClosed ({y} : Set Y)) :
    LocallyOfFiniteType (X.fromSpecResidueField (f y)) := by
  let ρ := Spec.map (f.residueFieldMap y)
  have : IsIso ρ := by dsimp [ρ]; infer_instance
  have : _root_.AlgebraicGeometry.IsClosedImmersion (Y.fromSpecResidueField y) :=
    (isClosed_singleton_iff_isClosedImmersion).mp hy
  have hcomp : LocallyOfFiniteType (ρ ≫ X.fromSpecResidueField (f y)) := by
    rw [f.SpecMap_residueFieldMap_fromSpecResidueField y]
    infer_instance
  simpa using (inferInstance : LocallyOfFiniteType (inv ρ ≫ ρ ≫ X.fromSpecResidueField (f y)))

/-! ### Transferring properties between the site and its presheaves -/

/-- A morphism of the site whose underlying morphism of schemes has an étale-local
multiplicative property has that property on every étale chart. -/
private theorem holdsOnEveryEtaleChart_yonedaMap (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] (hP : IsEtaleLocalOnSourceAndTarget P)
    (hiso : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso f → P f)
    {U V : BigFppfOver B S hS} (f : U ⟶ V)
    (hf : P ((BigFppfOver.toScheme B S hS).map f)) :
    HoldsOnEveryEtaleChart B S hS P (yoneda.map f) := by
  rw [holdsOnEveryEtaleChart_iff_representable B S hS P hP]
  let l := yoneda.preimage (yoneda.obj U).reprW.hom
  let r := yoneda.preimage (yoneda.obj V).reprW.inv
  have hcomp : yoneda.preimage ((yoneda.obj U).reprW.hom ≫ yoneda.map f ≫
      (yoneda.obj V).reprW.inv) = l ≫ f ≫ r := by
    apply yoneda.map_injective
    simp [l, r]
  have : IsIso l := by
    have : IsIso (yoneda.map l) := by
      simpa [l] using (inferInstance : IsIso ((yoneda.obj U).reprW.hom))
    exact Yoneda.fullyFaithful.isIso_of_isIso_map _
  have : IsIso r := by
    have : IsIso (yoneda.map r) := by
      simpa [r] using (inferInstance : IsIso ((yoneda.obj V).reprW.inv))
    exact Yoneda.fullyFaithful.isIso_of_isIso_map _
  rw [hcomp]
  simpa only [Functor.map_comp, Category.assoc] using
    P.comp_mem _ _ (P.comp_mem _ _ (hiso _ inferInstance) hf) (hiso _ inferInstance)

private theorem isFlat_yonedaMap {U V : BigFppfOver B S hS} (f : U ⟶ V)
    (hf : Flat ((BigFppfOver.toScheme B S hS).map f)) :
    IsFlat B S hS (yoneda.map f) :=
  holdsOnEveryEtaleChart_yonedaMap B S hS @Flat Flat.isEtaleLocalOnSourceAndTarget
    (fun _ hf ↦ have := hf; inferInstance) f hf

private theorem isLocallyOfFiniteType_yonedaMap {U V : BigFppfOver B S hS} (f : U ⟶ V)
    (hf : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map f)) :
    IsLocallyOfFiniteType B S hS (yoneda.map f) :=
  holdsOnEveryEtaleChart_yonedaMap B S hS @LocallyOfFiniteType
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget
    (fun _ hf ↦ have := hf; inferInstance) f hf

/-- An object of the site for the spectrum of a field with a morphism `h` to the scheme of `U`. -/
private noncomputable abbrev specObj (U : BigFppfOver B S hS) {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (h : Spec (.of k) ⟶ (BigFppfOver.toScheme B S hS).obj U) :
    BigFppfOver B S hS :=
  Over.mk (B.inclusion.preimage (X := B.obj hk) (Y := U.left) h ≫ U.hom)

/-- The morphism `h : Spec k ⟶ U` as a morphism of the site. -/
private noncomputable abbrev specHom (U : BigFppfOver B S hS) {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (h : Spec (.of k) ⟶ (BigFppfOver.toScheme B S hS).obj U) :
    specObj B S hS U hk h ⟶ U :=
  Over.homMk (B.inclusion.preimage (X := B.obj hk) (Y := U.left) h)

private theorem toScheme_map_specHom {P : MorphismProperty Scheme.{u}} (U : BigFppfOver B S hS)
    {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (h : Spec (.of k) ⟶ (BigFppfOver.toScheme B S hS).obj U) (hP : P h) :
    P ((BigFppfOver.toScheme B S hS).map (specHom B S hS U hk h)) := by
  change P (B.inclusion.map (B.inclusion.preimage (X := B.obj hk) (Y := U.left) h))
  rwa [B.inclusion.map_preimage]

/-- If an algebraic space has at most one point, then every morphism to it from the spectrum of a
field is surjective. -/
private theorem isSurjective_of_subsingleton_points {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hsub : Subsingleton (points B S hS F)) (U : BigFppfOver B S hS) {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (h : Spec (.of k) ⟶ (BigFppfOver.toScheme B S hS).obj U)
    (g : yoneda.obj (specObj B S hS U hk h) ⟶ F) : IsSurjective B S hS g := fun _ ↦
  ⟨FieldValuedPoint.class B S hS (yoneda.obj (specObj B S hS U hk h))
    { carrier := k, field := inferInstance, contained := hk
      toBase := B.inclusion.map (B.inclusion.preimage (X := B.obj hk) (Y := U.left) h ≫ U.hom)
      value := 𝟙 _ }, hsub.elim _ _⟩

/-! ### The equivalent conditions -/

/-- A morphism from an object of the site to an algebraic space which is surjective on étale
charts is surjective on points. -/
private theorem pointsMap_surjective_of_isSurjective
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ F}
    (ha : (MorphismProperty.inverseImage (@Surjective.{u}) (BigFppfOver.toScheme B S hS)).presheaf
      a) :
    Function.Surjective (pointsMap B S hS (yoneda.obj U) a) := by
  have : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  exact (presheafSurjective_iff_isSurjective B S hS (isAlgebraicSpace_yoneda B S hS U) hF a
    (hF.diagonal_representable.of_diag a)).mp ha

/-- A reduced algebraic space with one point has a flat surjective morphism from the spectrum of a
field: the residue field at a generic point of an atlas. -/
private theorem hasFlatFieldCover_of_isReduced {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hred : HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsReduced X))
    (hne : Nonempty (points B S hS F)) (hsub : Subsingleton (points B S hS F)) :
    HasFlatFieldCover B S hS F := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hF.exists_atlas
  let W := (BigFppfOver.toScheme B S hS).obj U
  have : IsReduced W := (exists_atlas_iff_forall_etale B S hS F
    (fun X : Scheme.{u} ↦ IsReduced X) hF).mp hred U a haEtale
  obtain ⟨z⟩ := hne
  obtain ⟨q, -⟩ := pointsMap_surjective_of_isSurjective B S hS hF haSurj z
  let x₀ : W := pointsToScheme B S hS U q
  let c : {s : Set W // s ∈ irreducibleComponents W} :=
    ⟨irreducibleComponent x₀, irreducibleComponent_mem_irreducibleComponents x₀⟩
  let x : W := genericPoints.ofComponent c
  have hx : IsField (W.presheaf.stalk x) :=
    isField_stalk_of_closure_mem_irreducibleComponents W x
      ((genericPoints.isGenericPoint_ofComponent c).def ▸ c.property)
  let hk : B.Contains (Spec (W.residueField x)) := B.residueField_spec_contains U.left.property x
  let α := specHom B S hS U hk (W.fromSpecResidueField x)
  have hα : Flat ((BigFppfOver.toScheme B S hS).map α) :=
    toScheme_map_specHom B S hS (P := @Flat) U hk _
      (flat_of_isField_stalk _ fun y ↦ (Scheme.fromSpecResidueField_apply x y).symm ▸ hx)
  exact ⟨_, W.residueField x, inferInstance, ⟨Iso.refl _⟩, yoneda.map α ≫ a,
    isSurjective_of_subsingleton_points B S hS hsub U hk _ _,
    isFlat_comp B S hS (isAlgebraicSpace_yoneda B S hS _) (isAlgebraicSpace_yoneda B S hS U) hF
      (yoneda.map α) a (isFlat_yonedaMap B S hS α hα)
      (isFlat_of_isEtale B S hS (isEtale_of_presheaf_etale B S hS haEtale))⟩

/-- An algebraic space with a flat surjective morphism from a reduced scheme is reduced if all
schemes étale over the source are. -/
private theorem hasEtaleLocalProperty_isReduced_of_cover {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (T : BigFppfOver B S hS)
    (hT : IsReduced ((BigFppfOver.toScheme B S hS).obj T)) (f : yoneda.obj T ⟶ F)
    (hsurj : IsSurjective B S hS f) (hflat : IsFlat B S hS f) :
    HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsReduced X) := by
  let hrep : yoneda.relativelyRepresentable f := hF.diagonal_representable.of_diag f
  have hs := (presheafSurjective_iff_isSurjective B S hS (isAlgebraicSpace_yoneda B S hS T) hF f
    hrep).mpr hsurj
  refine (exists_atlas_iff_forall_etale B S hS F (fun X : Scheme.{u} ↦ IsReduced X) hF).mpr
    fun V g hg ↦ ?_
  let i : hrep.pullback g ⟶ T := hrep.fst' g
  let j : hrep.pullback g ⟶ V := hrep.snd g
  have hpb : IsPullback (yoneda.map i) (yoneda.map j) f g := hrep.isPullback' g
  have hi : Etale ((BigFppfOver.toScheme B S hS).map i) := hg.property f (yoneda.map j) i hpb.flip
  have := isReduced_of_etale ((BigFppfOver.toScheme B S hS).map i)
  have : Flat ((BigFppfOver.toScheme B S hS).map j) := hflat _ V (yoneda.map i) g j
    (presheaf_yoneda_map_of_inverseImage B S hS Etale.etale_isStableUnderBaseChange _ hi) hg
    hpb.w.symm
  have : Surjective ((BigFppfOver.toScheme B S hS).map j) := hs.property g (yoneda.map i) j hpb
  exact _root_.AlgebraicGeometry.isReduced_of_flat_of_surjective
    ((BigFppfOver.toScheme B S hS).map j)

/-- **Stacks 06QW**, (1) and (2).  An algebraic space over `S` is reduced with exactly one point if
and only if it has a surjective flat morphism from the spectrum of a field. -/
@[stacks 06QW "conditions (1) and (2)"]
theorem isReduced_and_singleton_points_iff_hasFlatFieldCover
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    (HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsReduced X) ∧
      Nonempty (points B S hS F) ∧ Subsingleton (points B S hS F)) ↔
        HasFlatFieldCover B S hS F := by
  refine ⟨fun ⟨hred, hne, hsub⟩ ↦ hasFlatFieldCover_of_isReduced B S hS hF hred hne hsub, ?_⟩
  rintro ⟨T, k, hk, ⟨e⟩, f, hsurj, hflat⟩
  let : Field k := hk
  have hT : IsReduced ((BigFppfOver.toScheme B S hS).obj T) := isReduced_of_isOpenImmersion e.hom
  have : Subsingleton (Spec (.of k)) := inferInstance
  have hTsub : Subsingleton ((BigFppfOver.toScheme B S hS).obj T) :=
    (Scheme.homeoOfIso e).toEquiv.subsingleton
  refine ⟨hasEtaleLocalProperty_isReduced_of_cover B S hS hF T hT f hsurj hflat,
    ⟨pointsMap B S hS (yoneda.obj T) f ((pointsEquivScheme B S hS T).symm
      (e.inv (IsLocalRing.closedPoint k)))⟩, ?_⟩
  have := (pointsEquivScheme B S hS T).subsingleton
  exact hsurj.subsingleton

/-- A nonempty scheme has a point `x` such that the spectrum of its residue field is locally of
finite type over the scheme. -/
private theorem exists_locallyOfFiniteType_fromSpecResidueField (X : Scheme.{u}) [Nonempty X] :
    ∃ x : X, LocallyOfFiniteType (X.fromSpecResidueField x) := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨_, ⟨(V : X.Opens), hV, rfl⟩, hpV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  have : IsAffine V := hV
  have : Nonempty V := ⟨⟨p, hpV⟩⟩
  obtain ⟨y, -, hy⟩ := (isClosed_univ (X := V.toScheme)).exists_closed_singleton Set.univ_nonempty
  exact ⟨V.ι y, residueFieldMap_locallyOfFiniteType_of_isClosed_singleton V.ι y hy⟩

/-- **Stacks 06QW**, (2) and (3).  If an algebraic space over `S` has a surjective flat morphism
from the spectrum of a field, then it has one that is locally of finite type. -/
@[stacks 06QW "conditions (2) and (3)"]
theorem hasFlatFieldCover_iff_hasLocallyOfFiniteTypeFlatFieldCover
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    HasFlatFieldCover B S hS F ↔ HasLocallyOfFiniteTypeFlatFieldCover B S hS F := by
  refine ⟨fun hcover ↦ ?_, fun ⟨T, k, hk, hT, f, _, hsurj, hflat⟩ ↦ ⟨T, k, hk, hT, f, hsurj, hflat⟩⟩
  obtain ⟨-, ⟨z⟩, hsub⟩ :=
    (isReduced_and_singleton_points_iff_hasFlatFieldCover B S hS F hF).2 hcover
  obtain ⟨T₀, k₀, hk₀, ⟨e₀⟩, f₀, -, hflat₀⟩ := hcover
  let : Field k₀ := hk₀
  have hk₀' : B.Contains (Spec (.of k₀)) := (Scheme.size_congr e₀).symm.trans_lt T₀.left.property
  obtain ⟨U, a, haSurj, haEtale⟩ := hF.exists_atlas
  obtain ⟨q, -⟩ := pointsMap_surjective_of_isSurjective B S hS hF haSurj z
  have : Nonempty ((BigFppfOver.toScheme B S hS).obj U) := ⟨pointsToScheme B S hS U q⟩
  obtain ⟨x, hx⟩ := exists_locallyOfFiniteType_fromSpecResidueField
    ((BigFppfOver.toScheme B S hS).obj U)
  let hk := B.residueField_spec_contains U.left.property x
  let α := specHom B S hS U hk (((BigFppfOver.toScheme B S hS).obj U).fromSpecResidueField x)
  have hα : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map α) :=
    toScheme_map_specHom B S hS (P := @LocallyOfFiniteType) U hk _ hx
  let α₀ := specHom B S hS T₀ hk₀' e₀.inv
  have hα₀ : Flat ((BigFppfOver.toScheme B S hS).map α₀) :=
    toScheme_map_specHom B S hS (P := @Flat) T₀ hk₀' _ (inferInstanceAs (Flat e₀.inv))
  have hflat := isFlat_comp B S hS (isAlgebraicSpace_yoneda B S hS _)
    (isAlgebraicSpace_yoneda B S hS T₀) hF (yoneda.map α₀) f₀ (isFlat_yonedaMap B S hS α₀ hα₀)
      hflat₀
  exact ⟨_, _, inferInstance, ⟨Iso.refl _⟩, yoneda.map α ≫ a,
    isLocallyOfFiniteType_comp B S hS (isAlgebraicSpace_yoneda B S hS _)
      (isAlgebraicSpace_yoneda B S hS U) hF (yoneda.map α) a
      (isLocallyOfFiniteType_yonedaMap B S hS α hα)
      (isLocallyOfFiniteType_of_isEtale B S hS hF (isEtale_of_presheaf_etale B S hS haEtale)),
    isSurjective_of_subsingleton_points B S hS hsub U hk _ _,
    isFlat_of_fieldCover B S hS F k₀ hk₀' _ _
      (isSurjective_of_subsingleton_points B S hS hsub T₀ hk₀' _ _) hflat _ hk _ _⟩

/-- An algebraic space with a flat, surjective, locally finitely presented morphism from a locally
Noetherian scheme is locally Noetherian. -/
private theorem hasEtaleLocalProperty_isLocallyNoetherian_of_cover
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) (T : BigFppfOver B S hS)
    (hT : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)) (f : yoneda.obj T ⟶ F)
    (hflat : IsFlat B S hS f) (hsurj : IsSurjective B S hS f)
    (hlfp : IsLocallyOfFinitePresentation B S hS f) :
    HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) := by
  refine (exists_atlas_iff_forall_etale B S hS F
    (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) hF).mpr fun V g hg ↦ ?_
  let hrep : yoneda.relativelyRepresentable f := hF.diagonal_representable.of_diag f
  let s : hrep.pullback g ⟶ T := hrep.fst' g
  let r : hrep.pullback g ⟶ V := hrep.snd g
  have hpb : IsPullback (yoneda.map s) (yoneda.map r) f g := hrep.isPullback' g
  have hs : Etale ((BigFppfOver.toScheme B S hS).map s) := hg.property f (yoneda.map r) s hpb.flip
  have hs' := presheaf_yoneda_map_of_inverseImage B S hS Etale.etale_isStableUnderBaseChange _ hs
  have hW : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj (hrep.pullback g)) :=
    LocallyOfFiniteType.isLocallyNoetherian ((BigFppfOver.toScheme B S hS).map s)
  have hr : Surjective ((BigFppfOver.toScheme B S hS).map r) :=
    ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF T f).mpr hsurj).property g
      (yoneda.map s) r hpb
  have hcover : Presieve.ofArrows (fun _ : Unit ↦ (BigFppfOver.toScheme B S hS).obj _)
      (fun _ ↦ (BigFppfOver.toScheme B S hS).map r) ∈
      Scheme.fppfPrecoverage ((BigFppfOver.toScheme B S hS).obj V) := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x ↦ ⟨(), hr.surj x⟩, fun _ ↦
      ⟨hflat _ V (yoneda.map s) g r hs' hg hpb.w.symm,
        hlfp _ V (yoneda.map s) g r hs' hg hpb.w.symm⟩⟩
  refine ObjectProperty.of_presieve (P := fun X : Scheme.{u} ↦ IsLocallyNoetherian X) hcover ?_
  rintro Y f ⟨_⟩
  exact hW

/-- **Stacks 06QX.** A reduced, locally Noetherian algebraic space over `S` has exactly one
point if and only if it admits a flat, surjective, locally finitely presented morphism from the
spectrum of a field. -/
@[stacks 06QX]
theorem isReduced_locallyNoetherian_singleton_iff_hasFinitePresentationCover
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    (HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsReduced X) ∧
      HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) ∧
      Nonempty (points B S hS F) ∧ Subsingleton (points B S hS F)) ↔
    HasLocallyOfFinitePresentationFlatFieldCover B S hS F := by
  constructor
  · rintro ⟨hred, hnoeth, hnonempty, hsub⟩
    obtain ⟨T, k, hk, e, f, hft, hsurj, hflat⟩ :=
      (hasFlatFieldCover_iff_hasLocallyOfFiniteTypeFlatFieldCover B S hS F hF).mp
        ((isReduced_and_singleton_points_iff_hasFlatFieldCover B S hS F hF).mp
          ⟨hred, hnonempty, hsub⟩)
    let : Field k := hk
    exact ⟨T, k, hk, e, f, isLocallyOfFinitePresentation_of_isLocallyOfFiniteType B S hS
      (isAlgebraicSpace_yoneda B S hS T) hF f hnoeth hft, hsurj, hflat⟩
  · rintro ⟨T, k, hk, e, f, hlfp, hsurj, hflat⟩
    let : Field k := hk
    have hredsingle := (isReduced_and_singleton_points_iff_hasFlatFieldCover B S hS F hF).mpr
      ⟨T, k, hk, e, f, hsurj, hflat⟩
    have hT : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) := by
      obtain ⟨e⟩ := e
      exact ObjectProperty.prop_of_iso (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) e.symm
        (by infer_instance)
    exact ⟨hredsingle.1, hasEtaleLocalProperty_isLocallyNoetherian_of_cover B S hS F hF T hT f
      hflat hsurj hlfp, hredsingle.2.1, hredsingle.2.2⟩

/-! ### Monomorphisms into a space covered by a field -/

/-- **Stacks 06MG.** A monomorphism of algebraic spaces over `S` whose target is the spectrum
of a field is either empty or an isomorphism. -/
theorem isEmpty_points_or_isIso_of_mono_to_fieldSpectrum
    {k : Type u} [Field k] (T : BigFppfOver B S hS)
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of k))
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (f : F ⟶ yoneda.obj T) [Mono f] :
    IsEmpty (points B S hS F) ∨ IsIso f := by
  classical
  have hrepF : F.IsRepresentable :=
    isRepresentable_of_mono_to_coproduct_spec_zeroDimensional B S hS hF f T (Iso.refl _)
      PUnit (fun _ ↦ CommRingCat.of k) (fun _ ↦ inferInstance)
      (fun _ ↦ ringKrullDim_eq_zero_of_field k)
      (e.trans (coproductUniqueIso (fun _ : PUnit ↦ Spec (CommRingCat.of k))).symm)
  obtain ⟨V, hV⟩ := hrepF.has_representation
  let ε : yoneda.obj V ≅ F := Functor.representableByEquiv (Classical.choice hV)
  let g : V ⟶ T := yoneda.preimage (ε.hom ≫ f)
  have hg : yoneda.map g = ε.hom ≫ f := yoneda.map_preimage _
  rcases isEmpty_or_nonempty ((BigFppfOver.toScheme B S hS).obj V) with _ | _
  · have : IsEmpty (points B S hS (yoneda.obj V)) := (pointsEquivScheme B S hS V).isEmpty
    exact .inl (Function.isEmpty (pointsMap B S hS F ε.inv))
  · have : Mono (yoneda.map g) := hg ▸ mono_comp _ _
    have : Mono g := yoneda.mono_of_mono_map inferInstance
    have : IsIso ((BigFppfOver.toScheme B S hS).map g ≫ e.hom) :=
      AlgebraicGeometry.isIso_of_mono_to_spec_field ((BigFppfOver.toScheme B S hS).map g ≫ e.hom)
    have : IsIso ((BigFppfOver.toScheme B S hS).map g) := IsIso.of_isIso_comp_right _ e.hom
    have : IsIso g := isIso_of_reflects_iso g (BigFppfOver.toScheme B S hS)
    have : IsIso (ε.hom ≫ f) := hg ▸ inferInstance
    exact .inr (IsIso.of_isIso_comp_left ε.hom f)

/-- A surjective, flat, locally finitely presented morphism to an algebraic space over `S` from
an object of the site is locally surjective for the fppf topology. -/
private theorem isLocallySurjective_of_fppfFieldCover
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (T : BigFppfOver B S hS) (p : yoneda.obj T ⟶ F)
    (hsurj : IsSurjective B S hS p) (hflat : IsFlat B S hS p)
    (hlfp : IsLocallyOfFinitePresentation B S hS p) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) p := by
  have hrep : yoneda.relativelyRepresentable p := hF.diagonal_representable.of_diag p
  have hs' := (presheafSurjective_iff_isSurjective B S hS
    (isAlgebraicSpace_yoneda B S hS T) hF p hrep).mpr hsurj
  have hf' := (isFlat_iff_presheaf B S hS (isAlgebraicSpace_yoneda B S hS T) hF hrep).mp hflat
  have hl' := (isLocallyOfFinitePresentation_iff_presheaf B S hS
    (isAlgebraicSpace_yoneda B S hS T) hF hrep).mp hlfp
  exact isLocallySurjective_of_representable_flat_locallyOfFinitePresentation_surjective
    B S hS (F := ⟨yoneda.obj T, (isAlgebraicSpace_yoneda B S hS T).isSheaf⟩)
    (G := ⟨F, hF.isSheaf⟩) (ObjectProperty.homMk p)
    ⟨hrep, fun _ _ h fst snd hsq ↦
      ⟨hf'.2 h fst snd hsq, hl'.2 h fst snd hsq, hs'.2 h fst snd hsq⟩⟩

/-- **Stacks 06QY.** Let `f : Z' ⟶ Z` be a monomorphism of algebraic spaces over `S`, and
suppose `Z` admits a surjective, flat, locally finitely presented morphism from the spectrum of
a field. Then either `Z'` is empty or `f` is an isomorphism. -/
@[stacks 06QY]
theorem isEmpty_points_or_isIso_of_mono_of_hasFinitePresentationCover
    {Z' Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hZ' : IsAlgebraicSpace B S hS Z') (hZ : IsAlgebraicSpace B S hS Z) (f : Z' ⟶ Z) [Mono f]
    (hcover : HasLocallyOfFinitePresentationFlatFieldCover B S hS Z) :
    IsEmpty (points B S hS Z') ∨ IsIso f := by
  obtain ⟨T, k, hk, ⟨e⟩, p, hlfp, hsurj, hflat⟩ := hcover
  let _ : Field k := hk
  refine (isEmpty_or_nonempty (points B S hS Z')).imp id fun ⟨z'⟩ ↦ ?_
  have hW : IsAlgebraicSpace B S hS (Limits.pullback f p) :=
    isAlgebraicSpace_pullback B S hS f p hZ' (isAlgebraicSpace_yoneda B S hS T) hZ
  obtain ⟨t, ht⟩ := hsurj (pointsMap B S hS Z' f z')
  obtain ⟨w, -, -⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback f p) z' t
    ht.symm
  have : IsIso (Limits.pullback.snd f p) :=
    (isEmpty_points_or_isIso_of_mono_to_fieldSpectrum B S hS T e hW _).resolve_left
      fun h ↦ h.false w
  have hfac : (inv (Limits.pullback.snd f p) ≫ Limits.pullback.fst f p) ≫ f = p := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, IsIso.inv_hom_id,
      Category.id_comp]
  have : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) p :=
    isLocallySurjective_of_fppfFieldCover B S hS hZ T p hsurj hflat hlfp
  have hfsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ hfac
  have hfinj : Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) f :=
    Presheaf.isLocallyInjective_of_injective _ f fun U ↦
      (mono_iff_injective (f.app U)).mp ((NatTrans.mono_iff_mono_app f).mp inferInstance U)
  let fSh : (⟨Z', hZ'.isSheaf⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶
      (⟨Z, hZ.isSheaf⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) :=
    ObjectProperty.homMk f
  have : IsIso fSh := (Sheaf.isLocallyBijective_iff_isIso fSh).mp ⟨hfinj, hfsurj⟩
  exact Functor.map_isIso (sheafToPresheaf (BigFppfOver.topology B S hS) (Type u)) fSh

/-! ### Residual spaces -/

attribute [local instance] pointTopology

variable {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The image on points of a residual space of `X` at `x` is the singleton `{x}`. -/
theorem range_pointsMap_of_isResidualSpaceAt {x : points B S hS X} (f : Z ⟶ X)
    (hf : IsResidualSpaceAt B S hS X x f) :
    Set.range (pointsMap B S hS Z f) = {x} := by
  obtain ⟨-, -, -, -, ⟨z₀⟩, -, hsupp⟩ := hf
  ext y
  simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ hsupp z, fun hy ↦ ⟨z₀, (hsupp z₀).trans hy.symm⟩⟩

/-- **Stacks 0H1U**, the implication that needs no local Noetherianity: if a residual space of
`X` at `x` is a closed subspace of `X`, then `x` is a closed point of `|X|`. -/
theorem isClosed_singleton_of_isClosedImmersion_of_isResidualSpaceAt
    (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X) (f : Z ⟶ X)
    (hf : IsResidualSpaceAt B S hS X x f) (hcl : IsClosedImmersion B S hS f) :
    _root_.IsClosed ({x} : Set (points B S hS X)) := by
  rw [← range_pointsMap_of_isResidualSpaceAt B S hS f hf]
  exact isClosed_range_pointsMap_of_isClosedImmersion B S hS hX f hcl

/-- **The residual space at a closed point of a locally Noetherian algebraic space exists**, and is
the reduced closed subspace `reducedClosedSubspace` on that point ([Stacks, Tag 03IQ]). -/
theorem isResidualSpaceAt_ι_reducedClosedSubspace (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : points B S hS X) (hx : _root_.IsClosed ({x} : Set (points B S hS X))) :
    IsResidualSpaceAt B S hS X x (reducedClosedSubspace B S hS X hX {x} hx).ι := by
  set W := reducedClosedSubspace B S hS X hX {x} hx
  have halg : IsAlgebraicSpace B S hS W.toFunctor :=
    isAlgebraicSpace_reducedClosedSubspace B S hS X hX {x} hx
  have himm : IsImmersion B S hS W.ι :=
    isImmersion_of_isClosedImmersion B S hS
      (isClosedImmersion_ι_reducedClosedSubspace B S hS hX {x} hx)
  have hrange : Set.range (pointsMap B S hS W.toFunctor W.ι) = {x} :=
    range_pointsMap_ι_reducedClosedSubspace B S hS X hX {x} hx
  have hsupp : ∀ z : points B S hS W.toFunctor, pointsMap B S hS W.toFunctor W.ι z = x := by
    intro z
    have hz : pointsMap B S hS W.toFunctor W.ι z ∈
        Set.range (pointsMap B S hS W.toFunctor W.ι) := ⟨z, rfl⟩
    rw [hrange] at hz
    simpa using hz
  refine ⟨halg, inferInstance,
    hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X hX {x} hx,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS halg hX W.ι
      (isLocallyOfFiniteType_of_isImmersion B S hS W.ι himm) hN, ?_, ?_, hsupp⟩
  · have hmem : x ∈ Set.range (pointsMap B S hS W.toFunctor W.ι) := by rw [hrange]; rfl
    obtain ⟨z₀, -⟩ := hmem
    exact ⟨z₀⟩
  · exact ⟨fun a b ↦ (isEmbedding_pointsMap_of_isImmersion B S hS hX W.ι himm).injective
      ((hsupp a).trans (hsupp b).symm)⟩

/-- A point `x` of a locally Noetherian algebraic space `X` over `S` is closed if and only if a
residual space of `X` at `x` is a closed subspace of `X`. -/
theorem isClosed_singleton_iff_exists_isResidualSpaceAt_isClosedImmersion
    (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : points B S hS X) :
    _root_.IsClosed ({x} : Set (points B S hS X)) ↔
      ∃ (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : Y ⟶ X),
        IsResidualSpaceAt B S hS X x f ∧ IsClosedImmersion B S hS f := by
  refine ⟨fun hx ↦ ⟨_, (reducedClosedSubspace B S hS X hX {x} hx).ι,
    isResidualSpaceAt_ι_reducedClosedSubspace B S hS hX hN x hx,
    isClosedImmersion_ι_reducedClosedSubspace B S hS hX {x} hx⟩, ?_⟩
  rintro ⟨Y, f, hf, hcl⟩
  exact isClosed_singleton_of_isClosedImmersion_of_isResidualSpaceAt B S hS hX x f hf hcl

end AlgebraicGeometry.Space
