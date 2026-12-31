/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorSupportedInOpenRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.IdealSheaf
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.SupportedIn
public import SchemeTheory.Schemes.PicardScheme.Jacobian.OpenSubfunctor

/-!
# The families supported in an open are the Hilbert functor of the open

Let $X$ be a scheme over $S$ and $U \subseteq X$ an open.

## Main definitions

* `DCAG.Hilbert.restrictOver`: $U$ as a scheme over $S$.
* `DCAG.Hilbert.ClosedInAmbient`: the condition that the Hilbert families in $U$ over $T$ are closed
  in $X \times_S T$. It holds if $X$ is separated over $S$.
* `DCAG.Hilbert.HilbertFamily.restrictOpen`, `DCAG.Hilbert.HilbertFamily.extendOpen`: the
  restriction to $U$ of a family supported in $U$, and the extension to $X$ of a family in $U$.
* `DCAG.Hilbert.supportedInIso`: the isomorphism between the subfunctor of the families supported in
  $U$ and the Hilbert functor of $U$.

## Main results

* `DCAG.Hilbert.isOpenSubfunctor_supportedIn`: this subfunctor is open.
* `DCAG.Hilbert.supportedInRepresentableBy`: a scheme that represents the Hilbert functor of $U$
  represents the subfunctor.

## References

* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}}

/-! ### Openness -/

/-- **The Hilbert families supported in an open `U ⊆ X` form an open subfunctor.** -/
theorem isOpenSubfunctor_supportedIn (X : Over S) (d : ℕ) (U : X.left.Opens) :
    IsOpenSubfunctor (supportedIn X d U) := by
  intro T (Z : HilbertFamily X T d)
  refine ⟨⟨(Z.notSupportedLocus U)ᶜ, (Z.isClosed_notSupportedLocus U).isOpen_compl⟩,
    fun T' g ↦ ?_⟩
  change (baseChange X g Z).SupportedIn U ↔ _
  rw [HilbertFamily.baseChange_supportedIn_iff]
  exact ⟨fun h _ ⟨t, ht⟩ ↦ ht ▸ h t, fun h t ↦ h ⟨t, rfl⟩⟩

/-! ### The open, as a scheme over the base -/

/-- An open `U` of a scheme `X` over `S`, as a scheme over `S`; reducible, since it is `Over.mk`. -/
abbrev restrictOver (X : Over S) (U : X.left.Opens) : Over S :=
  Over.mk (U.ι ≫ X.hom)

/-- The inclusion of an open `U ⊆ X`, as a morphism over `S`; reducible, since it is
`Over.homMk`. -/
abbrev restrictOverι (X : Over S) (U : X.left.Opens) : restrictOver X U ⟶ X :=
  Over.homMk U.ι

/-- The map `X ×_S T ⟶ Y ×_S T` induced by `X ⟶ Y` lies over `T`. -/
@[reassoc (attr := simp)]
theorem familyAmbientMap_hom {X Y : Over S} (i : X ⟶ Y) (T : Over S) :
    familyAmbientMap i T ≫ ((Over.pullback T.hom).obj Y).hom =
      ((Over.pullback T.hom).obj X).hom :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The map `X ×_S T ⟶ Y ×_S T` induced by `X ⟶ Y` is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem familyAmbientMap_familyProjection {X Y : Over S} (i : X ⟶ Y) (T : Over S) :
    familyAmbientMap i T ≫ familyProjection Y T = familyProjection X T ≫ i.left :=
  pullback.lift_fst _ _ _

/-- The two maps `X ×_S T' ⟶ Y ×_S T` induced by `X ⟶ Y` and `T' ⟶ T` agree. -/
@[reassoc]
theorem familyAmbientMap_familyBaseChangeMap {X Y : Over S} (i : X ⟶ Y) {T' T : Over S}
    (g : T' ⟶ T) :
    familyAmbientMap i T' ≫ familyBaseChangeMap Y g =
      familyBaseChangeMap X g ≫ familyAmbientMap i T := by
  refine pullback.hom_ext ?_ ?_
  · change _ ≫ _ ≫ familyProjection Y T = _ ≫ _ ≫ familyProjection Y T
    rw [familyBaseChangeMap_comp_familyProjection, familyAmbientMap_familyProjection,
      familyAmbientMap_familyProjection, ← Category.assoc,
      familyBaseChangeMap_comp_familyProjection]
  · change _ ≫ _ ≫ ((Over.pullback T.hom).obj Y).hom = _ ≫ _ ≫ ((Over.pullback T.hom).obj Y).hom
    rw [familyAmbientMap_hom, (isPullback_familyBaseChangeMap Y g).w,
      familyAmbientMap_hom_assoc, (isPullback_familyBaseChangeMap X g).w]

/-- For a morphism `X ⟶ Y` over `S` the scheme `X ×_S T` is the fibre product of `X` and `Y ×_S T`
over `Y`. -/
theorem isPullback_familyAmbientMap {X Y : Over S} (i : X ⟶ Y) (T : Over S) :
    IsPullback (familyProjection X T) (familyAmbientMap i T) i.left (familyProjection Y T) := by
  refine IsPullback.of_bot ?_ (by simp) (IsPullback.of_hasPullback Y.hom T.hom)
  rw [show familyAmbientMap i T ≫ pullback.snd Y.hom T.hom = pullback.snd X.hom T.hom from
    familyAmbientMap_hom i T, Over.w]
  exact IsPullback.of_hasPullback X.hom T.hom

/-- `U ×_S T` is the inverse image of `U` in `X ×_S T`. -/
theorem isPullback_familyAmbientMap_restrictOverι (X : Over S) (U : X.left.Opens) (T : Over S) :
    IsPullback (familyProjection (restrictOver X U) T) (familyAmbientMap (restrictOverι X U) T)
      U.ι (familyProjection X T) :=
  isPullback_familyAmbientMap (restrictOverι X U) T

/-- The inclusion `U ×_S T ⟶ X ×_S T` is an open immersion. -/
instance isOpenImmersion_familyAmbientMap_restrictOverι (X : Over S) (U : X.left.Opens)
    (T : Over S) : IsOpenImmersion (familyAmbientMap (restrictOverι X U) T) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_familyAmbientMap_restrictOverι X U T)
    (inferInstanceAs (IsOpenImmersion U.ι))

/-- A point of `X ×_S T` lying over `U` comes from `U ×_S T`. -/
theorem exists_familyAmbientMap_restrictOverι_eq {X : Over S} {U : X.left.Opens} {T : Over S}
    (p : ((Over.pullback T.hom).obj X).left) (hp : familyProjection X T p ∈ U) :
    ∃ q, familyAmbientMap (restrictOverι X U) T q = p := by
  obtain ⟨x, hx⟩ : familyProjection X T p ∈ Set.range U.ι := by
    rwa [Scheme.Opens.range_ι]
  obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_familyAmbientMap_restrictOverι X U T).flip p x hx.symm
  exact ⟨q, hq⟩

/-- A point of `U ×_S T` lies over `U` in `X`. -/
theorem familyProjection_familyAmbientMap_restrictOverι_mem {X : Over S} {U : X.left.Opens}
    {T : Over S} (q : ((Over.pullback T.hom).obj (restrictOver X U)).left) :
    familyProjection X T (familyAmbientMap (restrictOverι X U) T q) ∈ U := by
  rw [← Scheme.Hom.comp_apply, ← (isPullback_familyAmbientMap_restrictOverι X U T).w,
    Scheme.Hom.comp_apply]
  exact (Scheme.Opens.range_ι U).subset ⟨_, rfl⟩

/-! ### Families in `U` and families in `X` supported in `U` -/

variable {X : Over S} {d : ℕ} {U : X.left.Opens}

/-- The closed subscheme of a Hilbert family supported in `U` lies in `U ×_S T`. -/
theorem HilbertFamily.SupportedIn.exists_comp_eq {T : Over S} {Z : HilbertFamily X T d}
    (hZ : Z.SupportedIn U) :
    ∃ l, l ≫ familyAmbientMap (restrictOverι X U) T = Z.ideal.subschemeι := by
  refine ⟨IsOpenImmersion.lift (familyAmbientMap (restrictOverι X U) T) Z.ideal.subschemeι ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨z, rfl⟩
  exact exists_familyAmbientMap_restrictOverι_eq _ (hZ z)

/-- **The restriction to `U` of a Hilbert family in `X` supported in `U`**: the inverse image of its
ideal sheaf under `U ×_S T ⟶ X ×_S T`. -/
def HilbertFamily.restrictOpen {T : Over S} (Z : HilbertFamily X T d) (hZ : Z.SupportedIn U) :
    HilbertFamily (restrictOver X U) T d where
  ideal := Z.ideal.comap (familyAmbientMap (restrictOverι X U) T)
  isFiniteLocallyFreeOfRank :=
    Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_comap _ hZ.exists_comp_eq
      (familyAmbientMap_hom _ T) Z.isFiniteLocallyFreeOfRank

/-- The ideal sheaf of the restriction is the inverse image of the ideal sheaf. -/
theorem HilbertFamily.restrictOpen_ideal {T : Over S} (Z : HilbertFamily X T d)
    (hZ : Z.SupportedIn U) :
    (Z.restrictOpen hZ).ideal = Z.ideal.comap (familyAmbientMap (restrictOverι X U) T) :=
  rfl

variable (X d U) in
/-- The condition on an open `U ⊆ X` that every degree-`d` Hilbert family in `U` over a scheme `T`
is closed in `X ×_S T`. -/
class ClosedInAmbient : Prop where
  /-- The composite of the inclusion of a family in `U ×_S T` with `U ×_S T ⟶ X ×_S T` is a
  closed immersion. -/
  isClosedImmersion : ∀ {T : Over S} (Z : HilbertFamily (restrictOver X U) T d),
    IsClosedImmersion (Z.ideal.subschemeι ≫ familyAmbientMap (restrictOverι X U) T)

/-- Under `ClosedInAmbient` a Hilbert family in `U` is closed in `X ×_S T`. -/
instance HilbertFamily.isClosedImmersion_subschemeι_familyAmbientMap [ClosedInAmbient X d U]
    {T : Over S} (Z : HilbertFamily (restrictOver X U) T d) :
    IsClosedImmersion (Z.ideal.subschemeι ≫ familyAmbientMap (restrictOverι X U) T) :=
  ClosedInAmbient.isClosedImmersion Z

/-- **If `X` is separated over `S`, a Hilbert family in an open `U ⊆ X` is closed in `X ×_S T`.** -/
instance closedInAmbient_of_isSeparated [IsSeparated X.hom] : ClosedInAmbient X d U where
  isClosedImmersion {T} Z := by
    have : UniversallyClosed ((Z.ideal.subschemeι ≫ familyAmbientMap (restrictOverι X U) T) ≫
        ((Over.pullback T.hom).obj X).hom) := by
      rw [Category.assoc, familyAmbientMap_hom]
      exact inferInstanceAs (UniversallyClosed Z.structural)
    have : IsSeparated ((Over.pullback T.hom).obj X).hom :=
      inferInstanceAs (IsSeparated (pullback.snd X.hom T.hom))
    have : UniversallyClosed (Z.ideal.subschemeι ≫ familyAmbientMap (restrictOverι X U) T) :=
      .of_comp_of_isSeparated _ ((Over.pullback T.hom).obj X).hom
    exact .of_isPreimmersion _ (Scheme.Hom.isClosedMap _).isClosed_range

/-- **The extension to `X` of a Hilbert family in an open `U ⊆ X`**: the direct image of its ideal
sheaf under `U ×_S T ⟶ X ×_S T`. -/
def HilbertFamily.extendOpen [ClosedInAmbient X d U] {T : Over S}
    (Z : HilbertFamily (restrictOver X U) T d) : HilbertFamily X T d where
  ideal := Z.ideal.map (familyAmbientMap (restrictOverι X U) T)
  isFiniteLocallyFreeOfRank :=
    Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_map _ _ (familyAmbientMap_hom _ T)
      Z.isFiniteLocallyFreeOfRank

/-- The extension to `X` of a family in `U` is supported in `U`. -/
theorem HilbertFamily.extendOpen_supportedIn [ClosedInAmbient X d U] {T : Over S}
    (Z : HilbertFamily (restrictOver X U) T d) : Z.extendOpen.SupportedIn U := by
  intro z
  obtain ⟨e, he⟩ := Scheme.IdealSheafData.exists_iso_map_of_isClosedImmersion_comp
    (familyAmbientMap (restrictOverι X U) T) Z.ideal
  change familyProjection X T ((Z.ideal.map _).subschemeι z) ∈ U
  rw [← he]
  exact familyProjection_familyAmbientMap_restrictOverι_mem _

/-- The restriction to `U` of the extension of a family in `U` is the family. -/
theorem HilbertFamily.restrictOpen_extendOpen [ClosedInAmbient X d U] {T : Over S}
    (Z : HilbertFamily (restrictOver X U) T d) :
    Z.extendOpen.restrictOpen Z.extendOpen_supportedIn = Z :=
  HilbertFamily.ext (Scheme.IdealSheafData.comap_map_eq_of_isClosedImmersion_comp _ Z.ideal)

/-- The extension of the restriction of a family supported in `U` is the family. -/
theorem HilbertFamily.extendOpen_restrictOpen [ClosedInAmbient X d U] {T : Over S}
    (Z : HilbertFamily X T d) (hZ : Z.SupportedIn U) : (Z.restrictOpen hZ).extendOpen = Z :=
  HilbertFamily.ext
    (Scheme.IdealSheafData.map_comap_eq_of_exists_comp_eq _ hZ.exists_comp_eq)

/-- Restriction to `U` commutes with base change. -/
theorem HilbertFamily.restrictOpen_baseChange {T' T : Over S} (g : T' ⟶ T)
    (Z : HilbertFamily X T d) (hZ : Z.SupportedIn U) :
    (baseChange X g Z).restrictOpen (hZ.baseChange g) =
      baseChange (restrictOver X U) g (Z.restrictOpen hZ) := by
  ext1
  simp only [HilbertFamily.restrictOpen_ideal, baseChange_ideal,
    ← Scheme.IdealSheafData.comap_comp, familyAmbientMap_familyBaseChangeMap]

/-- The bijection between the Hilbert families in `X` over `T` supported in `U` and the Hilbert
families in `U` over `T`. -/
def supportedInEquiv [ClosedInAmbient X d U] (T : Over S) :
    {Z : HilbertFamily X T d // Z.SupportedIn U} ≃ HilbertFamily (restrictOver X U) T d where
  toFun Z := Z.1.restrictOpen Z.2
  invFun Z := ⟨Z.extendOpen, Z.extendOpen_supportedIn⟩
  left_inv Z := Subtype.ext (Z.1.extendOpen_restrictOpen Z.2)
  right_inv Z := Z.restrictOpen_extendOpen

/-- **The subfunctor of the Hilbert families supported in an open `U ⊆ X` is the Hilbert functor of
`U`**, if the families in `U` are closed in `X ×_S T`. -/
def supportedInIso [ClosedInAmbient X d U] :
    (supportedIn X d U).toFunctor ≅ hilbertFunctorOfRank (restrictOver X U) d :=
  NatIso.ofComponents (fun T ↦ (supportedInEquiv (U := U) T.unop).toIso) fun g ↦ by
    ext Z
    exact HilbertFamily.restrictOpen_baseChange g.unop Z.1 Z.2

/-- A scheme that represents the Hilbert functor of an open `U ⊆ X` represents the subfunctor of the
families in `X` supported in `U`, if the families in `U` are closed in `X ×_S T`. -/
def supportedInRepresentableBy [ClosedInAmbient X d U] {H : Over S}
    (h : (hilbertFunctorOfRank (restrictOver X U) d).RepresentableBy H) :
    (supportedIn X d U).toFunctor.RepresentableBy H :=
  h.ofIso supportedInIso.symm

end DCAG.Hilbert

end
