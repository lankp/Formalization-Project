/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedCoverGlue/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.Varieties.ClosedCoverGlue.Basic

/-!
# Glueing invertible modules with sections along a finite closed cover

Let `f i : Z i ⟶ X` be finitely many closed immersions that cover a reduced scheme `X`. Let `s i` be
sections of invertible modules `L i` on the `Z i` that do not vanish at the points lying on another
member of the cover. Then there are an invertible module on `X` with a section and isomorphisms of
its restrictions to the `Z i` with the `L i` that take the section to the `s i`.

## Main definitions

* `DCAG.ClosedCoverGlue.replaceOnOpen`: a module with its restriction to an open replaced along a
  morphism.
* `DCAG.ClosedCoverGlue.patchedClosedCoverModule`: the product of the direct images of the `L i`,
  replaced by `𝒪_X` over an open on which the sections do not vanish.

## Main results

* `DCAG.ClosedCoverGlue.exists_invertible_with_sections_of_closed_cover_discrete_intersections`: the
  invertible module with its section.

## References

* [Stacks Project, Tag 09NE](https://stacks.math.columbia.edu/tag/09NE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u v

namespace DCAG.ClosedCoverGlue

/-- Restriction of sheaves of modules along an open immersion preserves limits. -/
theorem restrictFunctor_preservesLimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesLimits (Scheme.Modules.restrictFunctor f) := by
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf :=
    { app U := (f.appIso U.unop).inv }
  let φ : X.ringCatSheaf ⟶ (f.opensFunctor.sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj Y.ringCatSheaf :=
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  have : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ
  exact (Adjunction.ofIsRightAdjoint (SheafOfModules.pushforward φ)).rightAdjoint_preservesLimits

/-- For `a : F ⟶ G` and an open `W`, the module `G` with `G|_W` replaced by `F|_W`: the fibre
product of `G` and `W.ι_* (F|_W)` over `W.ι_* (G|_W)`. -/
noncomputable abbrev replaceOnOpen {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (W : X.Opens) : X.Modules :=
  pullback ((Scheme.Modules.restrictAdjunction W.ι).unit.app G)
    ((Scheme.Modules.restrictFunctor W.ι ⋙ Scheme.Modules.pushforward W.ι).map a)

/-- The morphism `F ⟶ replaceOnOpen a W` given by `a` and the unit `F ⟶ W.ι_* (F|_W)`. -/
noncomputable def replaceOnOpenLift {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (W : X.Opens) : F ⟶ replaceOnOpen a W :=
  pullback.lift a ((Scheme.Modules.restrictAdjunction W.ι).unit.app F)
    ((Scheme.Modules.restrictAdjunction W.ι).unit.naturality a)

/-- The composite of `replaceOnOpenLift a W` with the first projection is `a`. -/
theorem replaceOnOpenLift_fst {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (W : X.Opens) :
    replaceOnOpenLift a W ≫ pullback.fst _ _ = a := pullback.lift_fst ..

/-- The composite of `replaceOnOpenLift a W` with the second projection is the unit at `F`. -/
theorem replaceOnOpenLift_snd {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (W : X.Opens) :
    replaceOnOpenLift a W ≫ pullback.snd _ _ =
      (Scheme.Modules.restrictAdjunction W.ι).unit.app F := pullback.lift_snd ..

/-- The unit of the restriction to `W` and the direct image is an isomorphism over `W`. -/
private theorem isIso_restrict_map_unit {X : Scheme.{u}} (W : X.Opens) (N : X.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor W.ι).map
      ((Scheme.Modules.restrictAdjunction W.ι).unit.app N)) :=
  isIso_of_comp_hom_eq_id _ ((Scheme.Modules.restrictAdjunction W.ι).left_triangle_components N)

/-- The morphism `replaceOnOpenLift a W` is an isomorphism over `W`. -/
theorem isIso_restrict_replaceOnOpenLift {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (W : X.Opens) :
    IsIso ((Scheme.Modules.restrictFunctor W.ι).map (replaceOnOpenLift a W)) := by
  let R := Scheme.Modules.restrictFunctor W.ι
  have : PreservesLimits R := restrictFunctor_preservesLimits W.ι
  have := isIso_restrict_map_unit W F
  have := isIso_restrict_map_unit W G
  have : IsIso (R.map (pullback.snd ((Scheme.Modules.restrictAdjunction W.ι).unit.app G)
      ((R ⋙ Scheme.Modules.pushforward W.ι).map a))) :=
    (R.map_isPullback (IsPullback.of_hasPullback _ _)).isIso_snd_of_isIso
  refine IsIso.of_isIso_fac_right (h := R.map ((Scheme.Modules.restrictAdjunction W.ι).unit.app F))
    (f := R.map (pullback.snd ((Scheme.Modules.restrictAdjunction W.ι).unit.app G) _)) ?_
  rw [← R.map_comp, replaceOnOpenLift_snd]

/-- A morphism of modules is an isomorphism over an open `U` if and only if it is one on the
sections over every open `V ≤ U`. -/
theorem isIso_over_iff_app {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (U : X.Opens) :
    IsIso (a.over U) ↔ ∀ V : X.Opens, V ≤ U → IsIso (a.app V) := by
  rw [← isIso_iff_of_reflects_iso (a.over U) (SheafOfModules.toSheaf _),
    ← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _), NatTrans.isIso_iff_isIso_app]
  exact ⟨fun h V hV ↦ h (op (Over.mk (homOfLE hV))), fun h V ↦ h V.unop.left (leOfHom V.unop.hom)⟩

/-- If `a` is an isomorphism over `U ⊓ W`, then `W.ι_* (a|_W)` is an isomorphism over `U`. -/
theorem isIso_restrict_pushforward_restrict_map {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (U W : X.Opens) [IsIso (a.over (U ⊓ W))] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.restrictFunctor W.ι ⋙ Scheme.Modules.pushforward W.ι).map a)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  change IsIso (a.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ (U.ι ''ᵁ V))))
  apply (isIso_over_iff_app a (U ⊓ W)).mp inferInstance
  refine le_inf ?_ ?_
  · exact le_trans (W.ι.image_preimage_le _) (by simpa using U.ι.image_le_opensRange V)
  · simpa using W.ι.image_le_opensRange (W.ι ⁻¹ᵁ (U.ι ''ᵁ V))

/-- If `a` is an isomorphism over `U ⊓ W`, then the projection `replaceOnOpen a W ⟶ G` is an
isomorphism over `U`. -/
theorem isIso_restrict_replaceOnOpen_fst {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (U W : X.Opens) [IsIso (a.over (U ⊓ W))] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (pullback.fst ((Scheme.Modules.restrictAdjunction W.ι).unit.app G)
        ((Scheme.Modules.restrictFunctor W.ι ⋙ Scheme.Modules.pushforward W.ι).map a))) := by
  let R := Scheme.Modules.restrictFunctor U.ι
  have : PreservesLimits R := restrictFunctor_preservesLimits U.ι
  have := isIso_restrict_pushforward_restrict_map a U W
  exact (R.map_isPullback (IsPullback.of_hasPullback _ _)).isIso_fst_of_isIso

/-- A morphism that is an isomorphism over an open `V` is one over every open `U ≤ V`. -/
theorem isIso_over_of_le {Y : Scheme.{u}} {F G : Y.Modules} (φ : F ⟶ G)
    {U V : Y.Opens} (hUV : U ≤ V) [IsIso (φ.over V)] : IsIso (φ.over U) :=
  (isIso_over_iff_app φ U).mpr fun A hA ↦
    (isIso_over_iff_app φ V).mp ‹_› A (hA.trans hUV)

/-- There is an open `W` that contains the overlap locus such that the morphisms `𝒪 ⟶ L i` given by
the sections `s i` are isomorphisms over the preimages of `W`. -/
theorem exists_open_all_sections_trivial
    {ι : Type v} [Finite ι] (X : Scheme.{u}) (Z : ι → Scheme.{u})
    (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (L : ∀ i, (Z i).Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible (Z i).presheaf (Z i).ringCatSheaf.2 (L i)]
    (s : ∀ i, (L i).sections)
    (hs : ∀ i j, i ≠ j → ∀ z : Z i,
      (f i) z ∈ Set.range (f j) →
        z ∈ DCAG.SheafOfModules.nonvanishingLocus (X := (Z i).toRingedSpace) (L i) (s i)) :
    ∃ W : X.Opens, overlapLocus X Z f ⊆ W ∧
      ∀ i, IsIso (((L i).unitHomEquiv.symm (s i)).over (f i ⁻¹ᵁ W)) := by
  obtain ⟨W, hW, hWV⟩ := exists_open_preimage_le X Z f
    (fun i ↦ DCAG.SheafOfModules.nonvanishingOpen (X := (Z i).toRingedSpace) (L i) (s i))
    fun i z hz ↦ nonvanishing_of_mem_overlap X Z f L s hs hz
  refine ⟨W, hW, fun i ↦ ?_⟩
  have := DCAG.SheafOfModules.Scheme.isIso_over_nonvanishingOpen (Z i) (L i) (s i)
  exact isIso_over_of_le _ (hWV i)

/-- The restriction of `f^* M` to `f ⁻¹ᵁ U` is the pullback of `M|_U` along `f ∣_ U`. -/
noncomputable def pullbackRestrictIso {X Y : Scheme.{u}}
    (f : Y ⟶ X) (U : X.Opens) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U) :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
      (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι) ≪≫
    Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f ≪≫
    Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm ≪≫
    (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm
      (Scheme.Modules.pullback (f ∣_ U))

/-- If `a` is an isomorphism over `U`, then `f^* a` is an isomorphism over `f ⁻¹ᵁ U`. -/
theorem isIso_restrict_pullback_map {X Y : Scheme.{u}}
    (f : Y ⟶ X) (U : X.Opens) {M N : X.Modules} (a : M ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map a)] :
    IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
      ((Scheme.Modules.pullback f).map a)) := by
  have h : IsIso ((Scheme.Modules.pullback (f ∣_ U)).map
    ((Scheme.Modules.restrictFunctor U.ι).map a)) := inferInstance
  exact (NatIso.isIso_map_iff (pullbackRestrictIso f U) a).mpr h

/-- **The pullback of the structure sheaf along a morphism of schemes is the structure sheaf**:
the comparison `f^* 𝒪_X ⟶ 𝒪_Y` is an isomorphism. -/
instance isIso_pullbackUnit {X Y : Scheme.{u}} (f : Y ⟶ X) :
    IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := by
  have : (TopologicalSpace.Opens.map f.base).Final :=
    CategoryTheory.final_of_representablyFlat _
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((SheafOfModules.pullbackPushforwardAdjunction.{u}
      f.toRingCatSheafHom).homEquiv _ _).bijective.of_comp_iff',
    ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
  convert! (SheafOfModules.bijective_pushforwardSections f.toRingCatSheafHom M).comp
    (SheafOfModules.unitHomEquiv _).bijective
  ext g : 1
  dsimp
  rw [SheafOfModules.pushforwardSections_unitHomEquiv f.toRingCatSheafHom g,
    EmbeddingLike.apply_eq_iff_eq, Adjunction.homEquiv_naturality_right]
  exact congrArg (· ≫ (SheafOfModules.pushforward f.toRingCatSheafHom).map g)
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom)

/-- The restriction of a morphism to `U` is an isomorphism if and only if the morphism is one over
`U`. -/
theorem isIso_restrict_iff_over {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G) (U : X.Opens) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) ↔ IsIso (a.over U) := by
  rw [isIso_over_iff_app, Scheme.Modules.Hom.isIso_iff_isIso_app]
  constructor
  · intro h V hV
    have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
      ext x
      change x ∈ U.ι '' (U.ι ⁻¹' (V : Set X)) ↔ x ∈ V
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hV hx⟩, hx, rfl⟩
    have hi := h (U.ι ⁻¹ᵁ V)
    change IsIso (a.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))) at hi
    exact Eq.mp (congrArg (fun V ↦ IsIso (a.app V)) he) hi
  · intro h V
    exact h (U.ι ''ᵁ V) (by simpa using U.ι.image_le_opensRange V)

/-- The morphism `𝒪_X ⟶ f_* L` given by a global section `s` of `L` is the composite of
`𝒪_X ⟶ f_* 𝒪_Y` with the direct image of the morphism `𝒪_Y ⟶ L` given by `s`. -/
theorem unitHomEquiv_symm_pushforwardSections {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L : Y.Modules) (s : L.sections) :
    ((Scheme.Modules.pushforward f).obj L).unitHomEquiv.symm
        (SheafOfModules.pushforwardSections f.toRingCatSheafHom s) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map (L.unitHomEquiv.symm s) := by
  apply ((Scheme.Modules.pushforward f).obj L).unitHomEquiv.injective
  exact (Equiv.apply_symm_apply _ _).trans
    ((congrArg (SheafOfModules.pushforwardSections f.toRingCatSheafHom)
        (Equiv.apply_symm_apply _ s)).symm.trans
      (SheafOfModules.pushforwardSections_unitHomEquiv f.toRingCatSheafHom
        (L.unitHomEquiv.symm s)))

/-- Let `a ≫ b : 𝒪_X ⟶ M ⟶ f_* L` be given by the section `s` of `L`.  Then the composite of `f^* a`
with the adjoint `f^* M ⟶ L` of `b` is the composite of `f^* 𝒪_X ⟶ 𝒪_Y` with the morphism given by
`s`. -/
theorem pullback_section_comp_adjoint {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (L : Y.Modules) (a : SheafOfModules.unit X.ringCatSheaf ⟶ M)
    (b : M ⟶ (Scheme.Modules.pushforward f).obj L) (s : L.sections)
    (h : a ≫ b = ((Scheme.Modules.pushforward f).obj L).unitHomEquiv.symm
      (SheafOfModules.pushforwardSections f.toRingCatSheafHom s)) :
    (Scheme.Modules.pullback f).map a ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M L).symm b =
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫ L.unitHomEquiv.symm s := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ L).injective
  have hL := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left a
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M L).symm b)).trans
      (congrArg (a ≫ ·) (Equiv.apply_symm_apply _ b))
  have hR := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)
        (L.unitHomEquiv.symm s)).trans
      (congrArg (· ≫ (Scheme.Modules.pushforward f).map (L.unitHomEquiv.symm s))
        (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
          f.toRingCatSheafHom))
  have hmid := unitHomEquiv_symm_pushforwardSections f L s
  exact hL.trans ((h.trans hmid).trans hR.symm)

/-- Let `a ≫ b : 𝒪_X ⟶ M ⟶ f_* L` be given by the section `s` of `L`. If `a` is an isomorphism over
`W` and `s` trivializes `L` over `f ⁻¹ᵁ W`, then the adjoint `f^* M ⟶ L` of `b` is an isomorphism
over `f ⁻¹ᵁ W`. -/
theorem isIso_restrict_adjoint_of_section {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (L : Y.Modules) (a : SheafOfModules.unit X.ringCatSheaf ⟶ M)
    (b : M ⟶ (Scheme.Modules.pushforward f).obj L) (s : L.sections)
    (h : a ≫ b = ((Scheme.Modules.pushforward f).obj L).unitHomEquiv.symm
      (SheafOfModules.pushforwardSections f.toRingCatSheafHom s)) (W : X.Opens)
    [IsIso ((Scheme.Modules.restrictFunctor W.ι).map a)]
    [IsIso ((L.unitHomEquiv.symm s).over (f ⁻¹ᵁ W))] :
    IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι).map
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M L).symm b)) := by
  let R := Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι
  let α := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M L).symm b
  have hi := isIso_restrict_pullback_map f W a
  have hu : IsIso (R.map (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)) :=
    @Functor.map_isIso _ _ _ _ _ _ R
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) (isIso_pullbackUnit f)
  have hs : IsIso (R.map (L.unitHomEquiv.symm s)) :=
    (isIso_restrict_iff_over _ _).mpr inferInstance
  have he : R.map ((Scheme.Modules.pullback f).map a) ≫ R.map α =
      R.map (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) ≫
        R.map (L.unitHomEquiv.symm s) :=
    (R.map_comp _ _).symm.trans
      ((congrArg R.map (pullback_section_comp_adjoint f M L a b s h)).trans (R.map_comp _ _))
  have hcomp : IsIso (R.map ((Scheme.Modules.pullback f).map a) ≫ R.map α) :=
    Eq.mpr (congrArg IsIso he) (IsIso.comp_isIso' hu hs)
  exact IsIso.of_isIso_comp_left (R.map ((Scheme.Modules.pullback f).map a)) (R.map α)

/-- The product of the direct images `(f i)_* (L i)`. -/
noncomputable abbrev closedCoverModule {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) : X.Modules :=
  ∏ᶜ fun i ↦ (Scheme.Modules.pushforward (f i)).obj (L i)

/-- The morphism `𝒪_X ⟶ ∏ (f i)_* (L i)` given by the sections `s i`. -/
noncomputable def closedCoverSection {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections) :
    SheafOfModules.unit X.ringCatSheaf ⟶ closedCoverModule Z f L :=
  Pi.lift (f := fun i ↦ (Scheme.Modules.pushforward (f i)).obj (L i))
    fun i ↦ ((Scheme.Modules.pushforward (f i)).obj (L i)).unitHomEquiv.symm
      (SheafOfModules.pushforwardSections (f i).toRingCatSheafHom (s i))

/-- Let `a ≫ b : 𝒪_X ⟶ M ⟶ f_* L` be given by the section `s` of `L`. Then the adjoint `f^* M ⟶ L`
of `b` takes the pullback of the section of `M` given by `a` to `s`. -/
theorem adjoint_section_eq {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (L : Y.Modules) (a : SheafOfModules.unit X.ringCatSheaf ⟶ M)
    (b : M ⟶ (Scheme.Modules.pushforward f).obj L) (s : L.sections)
    (h : a ≫ b = ((Scheme.Modules.pushforward f).obj L).unitHomEquiv.symm
      (SheafOfModules.pushforwardSections f.toRingCatSheafHom s)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M L).symm b).val.app
        (op ⊤) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app
          (op ⊤) ((M.unitHomEquiv a).eval (op ⊤))) = s.eval (op ⊤) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let β := (adj.homEquiv M L).symm b
  have hb : adj.unit.app M ≫ (Scheme.Modules.pushforward f).map β = b :=
    (adj.homEquiv_unit M L β).symm.trans ((adj.homEquiv M L).apply_symm_apply b)
  have he : a ≫ adj.unit.app M ≫ (Scheme.Modules.pushforward f).map β =
      ((Scheme.Modules.pushforward f).obj L).unitHomEquiv.symm
        (SheafOfModules.pushforwardSections f.toRingCatSheafHom s) :=
    (congrArg (a ≫ ·) hb).trans h
  have hv := congrArg
    (fun p : SheafOfModules.unit X.ringCatSheaf ⟶ (Scheme.Modules.pushforward f).obj L ↦
      (((Scheme.Modules.pushforward f).obj L).unitHomEquiv p).eval (op ⊤)) he
  exact hv.trans (congrArg
    (fun q : ((Scheme.Modules.pushforward f).obj L).sections ↦ q.eval (op ⊤))
    (Equiv.apply_symm_apply _ _))

/-- The product of the direct images of the `L i`, with its restriction to `W` replaced by `𝒪_W`
along the morphism given by the sections. -/
noncomputable abbrev patchedClosedCoverModule {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections) (W : X.Opens) : X.Modules :=
  replaceOnOpen (closedCoverSection Z f L s) W

/-- The global section of `patchedClosedCoverModule` given by the sections `s i`. -/
noncomputable def patchedClosedCoverSection {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections) (W : X.Opens) :
    (patchedClosedCoverModule Z f L s W).sections :=
  (patchedClosedCoverModule Z f L s W).unitHomEquiv
    (replaceOnOpenLift (closedCoverSection Z f L s) W)

/-- The morphism from the pullback of `patchedClosedCoverModule` to `L i`, adjoint to the projection
to `(f i)_* (L i)`. -/
noncomputable def patchedClosedCoverComparison {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections) (W : X.Opens) (i : ι) :
    (Scheme.Modules.pullback (f i)).obj (patchedClosedCoverModule Z f L s W) ⟶ L i :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (f i)).homEquiv _ _).symm
    (pullback.fst _ _ ≫ Pi.π (fun j ↦ (Scheme.Modules.pushforward (f j)).obj (L j)) i)

/-- The `i`-th component of the morphism given by `patchedClosedCoverSection` is given by `s i`. -/
private theorem replaceOnOpenLift_comp_fst_pi_π {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections) (W : X.Opens) (i : ι) :
    replaceOnOpenLift (closedCoverSection Z f L s) W ≫ (pullback.fst _ _ ≫
        Pi.π (fun j ↦ (Scheme.Modules.pushforward (f j)).obj (L j)) i) =
      ((Scheme.Modules.pushforward (f i)).obj (L i)).unitHomEquiv.symm
        (SheafOfModules.pushforwardSections (f i).toRingCatSheafHom (s i)) :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Pi.π (fun j ↦ (Scheme.Modules.pushforward (f j)).obj (L j)) i)
      (replaceOnOpenLift_fst (closedCoverSection Z f L s) W))).trans (Pi.lift_comp_π _ _)

/-- The comparison with `L i` takes `patchedClosedCoverSection` to `s i`. -/
theorem patchedClosedCoverComparison_section {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections) (W : X.Opens) (i : ι) :
    (patchedClosedCoverComparison Z f L s W i).val.app (op ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction (f i)).unit.app
        (patchedClosedCoverModule Z f L s W)).val.app (op ⊤)
          ((patchedClosedCoverSection Z f L s W).eval (op ⊤))) = (s i).eval (op ⊤) := by
  apply adjoint_section_eq
  exact replaceOnOpenLift_comp_fst_pi_π Z f L s W i

/-- The restriction of `patchedClosedCoverModule` to `W` is `𝒪_W`. -/
noncomputable def patchedClosedCoverModuleRestrictIsoUnit
    {ι : Type v} [Finite ι] [Small.{u} ι] {X : Scheme.{u}}
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) (L : ∀ i, (Z i).Modules)
    (s : ∀ i, (L i).sections) (W : X.Opens) :
    (patchedClosedCoverModule Z f L s W).restrict W.ι ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf := by
  have := isIso_restrict_replaceOnOpenLift (closedCoverSection Z f L s) W
  exact (asIso ((Scheme.Modules.restrictFunctor W.ι).map
    (replaceOnOpenLift (closedCoverSection Z f L s) W))).symm ≪≫
      Scheme.Modules.restrictUnitIso W.ι

/-- If `s i` trivializes `L i` over the preimage of `W`, then the comparison with `L i` is an
isomorphism there. -/
theorem patchedClosedCoverComparison_isIso_restrict
    {ι : Type v} [Finite ι] [Small.{u} ι] {X : Scheme.{u}}
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) (L : ∀ i, (Z i).Modules)
    (s : ∀ i, (L i).sections) (W : X.Opens) (i : ι)
    [IsIso (((L i).unitHomEquiv.symm (s i)).over (f i ⁻¹ᵁ W))] :
    IsIso ((Scheme.Modules.restrictFunctor (f i ⁻¹ᵁ W).ι).map
      (patchedClosedCoverComparison Z f L s W i)) := by
  have := isIso_restrict_replaceOnOpenLift (closedCoverSection Z f L s) W
  apply isIso_restrict_adjoint_of_section (f i) _ (L i)
    (replaceOnOpenLift (closedCoverSection Z f L s) W) _ (s i) _ W
  exact replaceOnOpenLift_comp_fst_pi_π Z f L s W i

/-- A morphism of modules is an isomorphism if every point has an open neighbourhood over which it
is one. -/
theorem isIso_of_pointwise_restrict {X : Scheme.{u}} {F G : X.Modules}
    (a : F ⟶ G)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map a)) : IsIso a := by
  choose U hU ha using h
  have hc : (Opens.grothendieckTopology X).CoversTop U := by
    rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  have hi : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map a) := by
    apply Sheaf.isIso_of_coversTop hc
    intro x
    have : IsIso (a.over (U x)) := (isIso_restrict_iff_over _ _).mp (ha x)
    exact (SheafOfModules.toSheaf (X.ringCatSheaf.over (U x))).map_isIso (a.over (U x))
  apply (isIso_iff_of_reflects_iso a (Scheme.Modules.toPresheaf X)).mp
  exact (sheafToPresheaf _ _).map_isIso ((SheafOfModules.toSheaf X.ringCatSheaf).map a)

/-- Let `R` preserve the product of the `A j` and take every `A j` with `j ≠ i` to zero. Then `R`
takes the projection to `A i` to an isomorphism. -/
theorem isIso_map_pi_of_isZero {C : Type*} {D : Type*}
    [Category C] [Category D] [HasZeroMorphisms D]
    {κ : Type*} (A : κ → C) [HasProduct A] (R : C ⥤ D)
    [PreservesLimit (Discrete.functor A) R] (i : κ)
    (h : ∀ j, j ≠ i → IsZero (R.obj (A j))) : IsIso (R.map (Pi.π A i)) := by
  classical
  let c := R.mapCone (limit.cone (Discrete.functor A))
  let hc : IsLimit c := isLimitOfPreserves R (limit.isLimit (Discrete.functor A))
  let q : ∀ j, R.obj (A i) ⟶ R.obj (A j) :=
    fun j ↦ if e : i = j then eqToHom (congrArg (fun k ↦ R.obj (A k)) e) else 0
  let d : Cone (Discrete.functor A ⋙ R) :=
    ⟨R.obj (A i), Discrete.natTrans fun j ↦ q j.as⟩
  refine ⟨⟨hc.lift d, ?_, ?_⟩⟩
  · apply hc.hom_ext
    intro j
    rw [Category.assoc, hc.fac]
    by_cases e : j.as = i
    · cases j
      dsimp at e
      subst e
      simp [d, q, c]
    · exact (h j.as e).eq_of_tgt _ _
  · have he := hc.fac d ⟨i⟩
    simpa [c, d, q] using he

/-- Let `F` and `F'` be left adjoints of `G`. The adjoint `F.obj M ⟶ N` of a morphism `M ⟶ G.obj N`
is an isomorphism if and only if the adjoint `F'.obj M ⟶ N` is. -/
theorem adjoint_isIso_iff {C : Type*} {D : Type*}
    [Category C] [Category D] {F F' : C ⥤ D} {G : D ⥤ C}
    (a : F ⊣ G) (b : F' ⊣ G) {M : C} {N : D} (f : M ⟶ G.obj N) :
    IsIso ((a.homEquiv M N).symm f) ↔ IsIso ((b.homEquiv M N).symm f) := by
  have he : (a.homEquiv M N).symm f =
      (a.leftAdjointUniq b).hom.app M ≫ (b.homEquiv M N).symm f := by
    apply (a.homEquiv M N).injective
    rw [Equiv.apply_symm_apply, a.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, ← b.homEquiv_unit,
      Equiv.apply_symm_apply]
  rw [he]
  exact isIso_comp_left_iff _ _

/-- Let `f : Y ⟶ X` be injective and `g : T ⟶ Y` an open immersion such that `g ≫ f` is one. Then
the direct image along `f` of the unit `L ⟶ g_* (L|_T)` is an isomorphism over `T`. -/
private theorem isIso_restrict_pushforward_unit {X Y T : Scheme.{u}}
    (f : Y ⟶ X) (g : T ⟶ Y) [IsOpenImmersion g] [IsOpenImmersion (g ≫ f)]
    (hf : Function.Injective f) (L : Y.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor (g ≫ f)).map ((Scheme.Modules.pushforward f).map
      ((Scheme.Modules.restrictAdjunction g).unit.app L))) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun V ↦ ?_
  have he : g ''ᵁ (g ⁻¹ᵁ (f ⁻¹ᵁ ((g ≫ f) ''ᵁ V))) = f ⁻¹ᵁ ((g ≫ f) ''ᵁ V) := by
    refine le_antisymm (g.image_preimage_le _) ?_
    rintro y ⟨t, ht, he⟩
    exact ⟨t, ⟨t, ht, rfl⟩, hf he⟩
  have : IsIso (homOfLE (g.image_preimage_le (f ⁻¹ᵁ ((g ≫ f) ''ᵁ V)))) := (eqToIso he).isIso_hom
  change IsIso (L.presheaf.map (homOfLE (g.image_preimage_le (f ⁻¹ᵁ ((g ≫ f) ''ᵁ V)))).op)
  infer_instance

/-- Let `f : Y ⟶ X` be injective and `g : T ⟶ Y` an open immersion such that `g ≫ f` is one.  If
`b : M ⟶ f_* L` is an isomorphism over `T`, then so is its adjoint `f^* M ⟶ L`. -/
theorem isIso_restrict_adjoint_of_open_comp {X Y T : Scheme.{u}}
    (f : Y ⟶ X) (g : T ⟶ Y) [IsOpenImmersion g] [IsOpenImmersion (g ≫ f)]
    (hf : Function.Injective f)
    (M : X.Modules) (L : Y.Modules) (b : M ⟶ (Scheme.Modules.pushforward f).obj L)
    [IsIso ((Scheme.Modules.restrictFunctor (g ≫ f)).map b)] :
    IsIso ((Scheme.Modules.restrictFunctor g).map
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M L).symm b)) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let d := Scheme.Modules.restrictAdjunction g
  let c := Scheme.Modules.restrictAdjunction (g ≫ f)
  let q := b ≫ (Scheme.Modules.pushforward f).map (d.unit.app L)
  have hq : ((a.comp d).homEquiv M ((Scheme.Modules.restrictFunctor g).obj L)).symm q =
      (Scheme.Modules.restrictFunctor g).map ((a.homEquiv M L).symm b) := by
    rw [Adjunction.comp_homEquiv]
    change (d.homEquiv _ _).symm ((a.homEquiv _ _).symm q) = _
    rw [a.homEquiv_naturality_right_symm, d.homEquiv_naturality_left_symm]
    simp
  rw [← hq]
  refine (adjoint_isIso_iff (a.comp d)
    (c.ofNatIsoRight (Scheme.Modules.pushforwardComp g f).symm) q).mpr ?_
  rw [Adjunction.homEquiv_ofNatIsoRight_symm_apply, c.homEquiv_counit, Functor.map_comp,
    Functor.map_comp]
  have := isIso_restrict_pushforward_unit f g hf L
  infer_instance

/-- A morphism that is an isomorphism over an open `U` is one after restriction along every open
immersion with image in `U`. -/
theorem isIso_restrict_of_image_le {X Y : Scheme.{u}} {M N : X.Modules}
    (a : M ⟶ N) (f : Y ⟶ X) [IsOpenImmersion f] (U : X.Opens)
    (h : Set.range f ⊆ U) [IsIso (a.over U)] :
    IsIso ((Scheme.Modules.restrictFunctor f).map a) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  apply (isIso_over_iff_app a U).mp inferInstance
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h ⟨y, rfl⟩

/-- If `f ∣_ U` is an isomorphism, then `𝒪_X ⟶ f_* 𝒪_Y` is an isomorphism over `U`. -/
theorem isIso_restrict_unitToPushforward {X Y : Scheme.{u}} (f : Y ⟶ X)
    (U : X.Opens) [IsIso (f ∣_ U)] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have h0 : IsIso ((f ∣_ U).app V) := inferInstance
  have hfapp : IsIso (f.app (U.ι ''ᵁ V)) :=
    IsIso.of_isIso_fac_right
      (f := Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V)).op)
      (hh := h0) (morphismRestrict_app f U V).symm
  exact @Functor.map_isIso _ _ _ _ _ _
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab) (f.app (U.ι ''ᵁ V)) hfapp

/-- If only the `i`-th member of the cover meets `U`, then the projection of the product of the
direct images to the `i`-th one is an isomorphism over `U`. -/
private theorem isIso_restrict_pi_π_of_preimage_eq_bot {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) (L : ∀ i, (Z i).Modules)
    (i : ι) (U : X.Opens) (hzero : ∀ j, j ≠ i → f j ⁻¹ᵁ U = ⊥) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (Pi.π (fun j ↦ (Scheme.Modules.pushforward (f j)).obj (L j)) i)) := by
  have : PreservesLimits (Scheme.Modules.restrictFunctor U.ι) :=
    restrictFunctor_preservesLimits U.ι
  refine isIso_map_pi_of_isZero _ _ i fun j hj ↦
    restrict_pushforward_isZero_of_disjoint U.ι (f j) (Set.disjoint_left.mpr ?_) (L j)
  rintro _ ⟨x, rfl⟩ ⟨z, hz⟩
  have hzU : z ∈ f j ⁻¹ᵁ U := by
    change f j z ∈ U
    exact hz ▸ x.2
  simp [hzero j hj] at hzU

/-- Let `f i ∣_ U` be an isomorphism, let no other member of the cover meet `U`, and let `s i`
trivialize `L i` over the preimage of `W`. Then `closedCoverSection` is an isomorphism over `U ⊓ W`.
-/
theorem isIso_closedCoverSection_over {ι : Type v} [Finite ι] [Small.{u} ι]
    {X : Scheme.{u}} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections)
    (i : ι) (U W : X.Opens) [IsIso (f i ∣_ U)]
    (hzero : ∀ j, j ≠ i → f j ⁻¹ᵁ U = ⊥)
    [IsIso (((L i).unitHomEquiv.symm (s i)).over (f i ⁻¹ᵁ W))] :
    IsIso ((closedCoverSection Z f L s).over (U ⊓ W)) := by
  let A := fun j ↦ (Scheme.Modules.pushforward (f j)).obj (L j)
  let R := Scheme.Modules.restrictFunctor U.ι
  have hp := isIso_restrict_pi_π_of_preimage_eq_bot Z f L i U hzero
  have hover {M N : X.Modules} (a : M ⟶ N) (h : IsIso (R.map a)) : IsIso (a.over (U ⊓ W)) := by
    have := (isIso_restrict_iff_over _ _).mp h
    exact isIso_over_of_le _ inf_le_left
  have hp' := hover _ hp
  have hu' := hover _ (isIso_restrict_unitToPushforward (f i) U)
  have hs' : IsIso (((Scheme.Modules.pushforward (f i)).map
      ((L i).unitHomEquiv.symm (s i))).over (U ⊓ W)) := by
    apply (isIso_over_iff_app _ _).mpr
    intro V hV
    apply (isIso_over_iff_app ((L i).unitHomEquiv.symm (s i)) (f i ⁻¹ᵁ W)).mp
      inferInstance
    exact Scheme.Hom.preimage_mono _ (hV.trans inf_le_right)
  have he : closedCoverSection Z f L s ≫ Pi.π A i =
      SheafOfModules.unitToPushforwardObjUnit (f i).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (f i)).map ((L i).unitHomEquiv.symm (s i)) :=
    (Pi.lift_comp_π (f := fun j ↦ (Scheme.Modules.pushforward (f j)).obj (L j)) _ i).trans
      (unitHomEquiv_symm_pushforwardSections (f i) (L i) (s i))
  have he' := congrArg (fun a ↦ a.over (U ⊓ W)) he
  change (closedCoverSection Z f L s).over (U ⊓ W) ≫ (Pi.π A i).over (U ⊓ W) =
    (SheafOfModules.unitToPushforwardObjUnit (f i).toRingCatSheafHom).over (U ⊓ W) ≫
      ((Scheme.Modules.pushforward (f i)).map
        ((L i).unitHomEquiv.symm (s i))).over (U ⊓ W) at he'
  have hi : IsIso ((closedCoverSection Z f L s).over (U ⊓ W) ≫
      (Pi.π A i).over (U ⊓ W)) :=
    Eq.mpr (congrArg IsIso he') (IsIso.comp_isIso' hu' hs')
  exact (isIso_comp_right_iff _ _).mp hi

/-- If `f ∣_ U` is an isomorphism, then `(f ⁻¹ᵁ U).ι ≫ f` is an open immersion. -/
private theorem isOpenImmersion_restrict_ι_comp {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
  rw [← morphismRestrict_ι]
  infer_instance

/-- Let `f i ∣_ U` be an isomorphism, let no other member of the cover meet `U`, and let `s i`
trivialize `L i` over the preimage of `W`. Then the comparison with `L i` is an isomorphism over the
preimage of `U`. -/
theorem patchedClosedCoverComparison_isIso_of_single_component
    {ι : Type v} [Finite ι] [Small.{u} ι] {X : Scheme.{u}}
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (L : ∀ i, (Z i).Modules) (s : ∀ i, (L i).sections) (W U : X.Opens) (i : ι)
    [IsIso (f i ∣_ U)] (hzero : ∀ j, j ≠ i → f j ⁻¹ᵁ U = ⊥)
    [IsIso (((L i).unitHomEquiv.symm (s i)).over (f i ⁻¹ᵁ W))] :
    IsIso ((Scheme.Modules.restrictFunctor (f i ⁻¹ᵁ U).ι).map
      (patchedClosedCoverComparison Z f L s W i)) := by
  let A := fun j ↦ (Scheme.Modules.pushforward (f j)).obj (L j)
  let R := Scheme.Modules.restrictFunctor U.ι
  have hp := isIso_restrict_pi_π_of_preimage_eq_bot Z f L i U hzero
  have ha := isIso_closedCoverSection_over Z f L s i U W hzero
  have hf := isIso_restrict_replaceOnOpen_fst (closedCoverSection Z f L s) U W
  let b : patchedClosedCoverModule Z f L s W ⟶ (Scheme.Modules.pushforward (f i)).obj (L i) :=
    pullback.fst _ _ ≫ Pi.π A i
  have hb : IsIso (R.map b) := by dsimp only [b]; rw [Functor.map_comp]; infer_instance
  have hb' : IsIso (b.over U) := (isIso_restrict_iff_over _ _).mp hb
  let g := (f i ⁻¹ᵁ U).ι
  have := isOpenImmersion_restrict_ι_comp (f i) U
  have : IsIso ((Scheme.Modules.restrictFunctor (g ≫ f i)).map b) := by
    apply isIso_restrict_of_image_le b _ U
    rintro x ⟨y, rfl⟩
    exact y.2
  exact isIso_restrict_adjoint_of_open_comp (f i) g
    (f i).isClosedEmbedding.injective _ (L i) b

section Glue

variable {ι : Type v} [Finite ι] [Small.{u} ι] {X : Scheme.{u}} [IsReduced X]
  {Z : ι → Scheme.{u}} {f : ∀ i, Z i ⟶ X} [∀ i, IsClosedImmersion (f i)]
  {L : ∀ i, (Z i).Modules} {s : ∀ i, (L i).sections} {W : X.Opens}

/-- Let `W` contain the overlap locus and let every `s i` trivialize `L i` over the preimage of `W`.
Then the comparison with `L i` is an isomorphism. -/
private theorem isIso_patchedClosedCoverComparison (hcover : ∀ x : X, ∃ i z, f i z = x)
    (hW : overlapLocus X Z f ⊆ W)
    (hs : ∀ i, IsIso (((L i).unitHomEquiv.symm (s i)).over (f i ⁻¹ᵁ W))) (i : ι) :
    IsIso (patchedClosedCoverComparison Z f L s W i) := by
  have := hs i
  refine isIso_of_pointwise_restrict _ fun z ↦ ?_
  by_cases hz : f i z ∈ W
  · exact ⟨f i ⁻¹ᵁ W, hz, patchedClosedCoverComparison_isIso_restrict Z f L s W i⟩
  · obtain ⟨j, U, hxU, hj, hzero⟩ :=
      exists_open_neighborhood_isIso_component_of_not_overlap X Z f hcover fun h ↦ hz (hW h)
    have hzU : z ∈ f i ⁻¹ᵁ U := hxU
    obtain rfl : i = j := by_contra fun hij ↦ by simp [hzero i hij] at hzU
    exact ⟨f i ⁻¹ᵁ U, hzU,
      patchedClosedCoverComparison_isIso_of_single_component Z f L s W U i hzero⟩

/-- Let `W` contain the overlap locus and let every `s i` trivialize `L i` over the preimage of `W`.
Then `patchedClosedCoverModule` is trivial on an open neighbourhood of each point. -/
private theorem exists_patchedClosedCoverModule_restrict_iso_unit
    [∀ i, DCAG.SheafOfModules.IsInvertible (Z i).presheaf (Z i).ringCatSheaf.2 (L i)]
    (hcover : ∀ x : X, ∃ i z, f i z = x) (hW : overlapLocus X Z f ⊆ W)
    (hs : ∀ i, IsIso (((L i).unitHomEquiv.symm (s i)).over (f i ⁻¹ᵁ W))) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty ((patchedClosedCoverModule Z f L s W).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  by_cases hx : x ∈ W
  · exact ⟨W, hx, ⟨patchedClosedCoverModuleRestrictIsoUnit Z f L s W⟩⟩
  obtain ⟨i, U, hxU, hi, hzero⟩ :=
    exists_open_neighborhood_isIso_component_of_not_overlap X Z f hcover fun h ↦ hx (hW h)
  have := isIso_patchedClosedCoverComparison hcover hW hs i
  let g := (f i ⁻¹ᵁ U).ι
  have : IsOpenImmersion (g ≫ f i) := isOpenImmersion_restrict_ι_comp (f i) U
  let e : (patchedClosedCoverModule Z f L s W).restrict (g ≫ f i) ≅ (L i).restrict g :=
    (Scheme.Modules.restrictFunctorIsoPullback (g ≫ f i)).app _ ≪≫
      ((Scheme.Modules.pullbackComp g (f i)).app _).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).app _).symm ≪≫
      (Scheme.Modules.restrictFunctor g).mapIso
        (asIso (patchedClosedCoverComparison Z f L s W i))
  obtain ⟨z, hz⟩ := (f i ∣_ U).surjective ⟨x, hxU⟩
  have hzx : (g ≫ f i) z = x :=
    (morphismRestrict_base_coe (f i) U z).symm.trans (congrArg U.ι hz)
  exact hzx ▸ exists_trivialization_of_local_comparison (g ≫ f i) g _ (L i) e z

end Glue

/-- Let `X` be a reduced scheme with a finite closed cover. Let `L i` be invertible modules on its
members, with sections `s i` that do not vanish at the points lying on another member. Then there
are an invertible module `M` on `X` with a section `t` and isomorphisms of its pullbacks with the
`L i` that take `t` to the `s i`. -/
@[stacks 09NE "existence with prescribed sections"]
theorem exists_invertible_with_sections_of_closed_cover_discrete_intersections
    {ι : Type v} [Finite ι] (X : Scheme.{u}) [IsReduced X]
    (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    [∀ i, IsClosedImmersion (f i)]
    (hcover : ∀ x : X, ∃ i z, f i z = x)
    (L : ∀ i, (Z i).Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible (Z i).presheaf (Z i).ringCatSheaf.2 (L i)]
    (s : ∀ i, (L i).sections)
    (hs : ∀ i j, i ≠ j → ∀ z : Z i,
      (f i) z ∈ Set.range (f j) →
        z ∈ DCAG.SheafOfModules.nonvanishingLocus (X := (Z i).toRingedSpace) (L i) (s i)) :
    ∃ (M : X.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
      (t : M.sections),
      ∀ i, ∃ e : (modulePullback (f i).toLRSHom.toShHom).obj M ≅ L i,
        e.hom.val.app (op ⊤)
          (((modulePullbackPushforwardAdjunction (f i).toLRSHom.toShHom).unit.app M).val.app
            (op ⊤) (t.eval (op ⊤))) = (s i).eval (op ⊤) := by
  obtain ⟨W, hW, htrivial⟩ := exists_open_all_sections_trivial X Z f L s hs
  have := isIso_patchedClosedCoverComparison hcover hW htrivial
  refine ⟨patchedClosedCoverModule Z f L s W, ?_, patchedClosedCoverSection Z f L s W, fun i ↦
    ⟨@asIso _ _ _ _ _ (this i),
      patchedClosedCoverComparison_section Z f L s W i⟩⟩
  exact AlgebraicGeometry.TwistMapsInvertible.isInvertibleModule_of_forall_exists_restrict_isoUnit _
      (exists_patchedClosedCoverModule_restrict_iso_unit hcover hW htrivial)

end DCAG.ClosedCoverGlue

end
