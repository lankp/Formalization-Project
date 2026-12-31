/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteProperQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleSplitting
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedFieldBase

/-!
# Finite morphisms are the proper morphisms with discrete fibres

## Main results

* `isFinite_of_isProper_of_isLocallyQuasiFinite`,
  `isProper_and_isLocallyQuasiFinite_of_isFinite`: a morphism of algebraic spaces is finite if and
  only if it is proper and locally quasi-finite.
* `isProper_and_isLocallyQuasiFinite_iff_isProper_and_discreteFibres`: a proper morphism is locally
  quasi-finite if and only if its fibres are discrete.
* `isProper_iff_universallyClosed_isSeparated_isLocallyOfFiniteType`: a morphism is proper if and
  only if it is universally closed, separated and locally of finite type.
* `isFinite_tfae`: these characterizations of finite morphisms together.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0A4X
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- Let the square of `fst : P ⟶ X`, `snd : P ⟶ Y`, `f : X ⟶ Z` and `g : Y ⟶ Z` be cartesian and let
`fst` factor through a monomorphism `m : V ⟶ X`.  Then `P` is also the fibre product of `V` and `Y`
over `Z`. -/
private theorem CategoryTheory.IsPullback.of_comp_mono_left {C : Type*} [Category* C]
    {P X Y Z V : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g)
    {m : V ⟶ X} [Mono m] {k : P ⟶ V} (hk : k ≫ m = fst) : IsPullback k snd (m ≫ f) g := by
  have h₁ : IsPullback k (𝟙 P) (𝟙 V) k := .of_vert_isIso ⟨by simp⟩
  have h₂ : IsPullback (𝟙 V) (𝟙 V) m m := IsKernelPair.id_of_mono m
  have h₃ := h₁.paste_horiz h₂
  rw [Category.comp_id, hk] at h₃
  simpa using h₃.paste_vert h

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A proper morphism of algebraic spaces is locally quasi-finite if and only if its fibres over
fields are discrete. -/
@[stacks 0A4X "conditions (2) and (3)"]
theorem isProper_and_isLocallyQuasiFinite_iff_isProper_and_discreteFibres
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    (IsProper B S hS f ∧ IsLocallyQuasiFinite B S hS f) ↔
      (IsProper B S hS f ∧ ∀ p : FieldValuedPoint B S hS Y,
        DiscreteTopology (points B S hS (pullback (yonedaEquiv.symm p.value) f))) :=
  and_congr_right fun hf ↦
    isLocallyQuasiFinite_iff_forall_discreteTopology_fibre B S hS hX hY f hf.2.1.1

/-- A morphism of algebraic spaces is proper if and only if it is universally closed, separated and
locally of finite type. -/
@[stacks 0A4X "conditions (3) and (4)"]
theorem isProper_iff_universallyClosed_isSeparated_isLocallyOfFiniteType
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    IsProper B S hS f ↔
      UniversallyClosed B S hS f ∧ IsSeparated B S hS f ∧ IsLocallyOfFiniteType B S hS f :=
  ⟨fun hf ↦ ⟨hf.2.2, hf.1, hf.2.1.1⟩, fun ⟨huc, hsep, hft⟩ ↦
    ⟨hsep, ⟨hft, isQuasiCompact_of_universallyClosed B S hS hX hY f huc⟩, huc⟩⟩

/-- A proper and locally quasi-finite morphism of algebraic spaces has finitely many points over
each point of the target. -/
private theorem finite_setFibre_of_isProper (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsProper B S hS f)
    (hqf : IsLocallyQuasiFinite B S hS f) (p : FieldValuedPoint B S hS Y) :
    (setFibre B S hS f p).Finite := by
  let φ : yoneda.obj (p.siteObject B S hS Y) ⟶ Y := yonedaEquiv.symm p.value
  have hk := isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)
  have : DiscreteTopology (points B S hS (pullback φ f)) :=
    ((isProper_and_isLocallyQuasiFinite_iff_isProper_and_discreteFibres B S hS hX hY f).mp
      ⟨hf, hqf⟩).2 p
  have : CompactSpace (points B S hS (pullback φ f)) :=
    compactSpace_points_of_universallyClosed_of_subsingleton_base B S hS _ p.carrier p.contained
      (𝟙 _) (subsingleton_points_yoneda_siteObject B S hS p)
      (isAlgebraicSpace_pullback B S hS φ f hk hX hY) (pullback.fst φ f)
      (universallyClosed_pullback B S hS f φ hf.2.2)
  have := finite_of_compact_of_discrete (X := points B S hS (pullback φ f))
  have : Finite (points B S hS (fieldFibre B S hS f p)) :=
    Finite.of_injective _ (bijective_pointsMap_of_isIso B S hS (pullbackSymmetry f φ).hom).1
  exact finite_setFibre_of_finite_fieldFibre B S hS hX hY f p Set.finite_univ

/-- Let `C` be a closed set of points of a scheme `U` and `u` a point outside `C`.  There is an open
subscheme that contains `u` and does not meet `C`. -/
private theorem exists_isEtale_yoneda_notMem {U : BigFppfOver B S hS}
    {C : Set (points B S hS (yoneda.obj U))} (hC : _root_.IsClosed C)
    {u : points B S hS (yoneda.obj U)} (hu : u ∉ C) :
    ∃ (V : BigFppfOver B S hS) (j : V ⟶ U), IsEtale B S hS (yoneda.map j) ∧
      u ∈ Set.range (pointsMap B S hS _ (yoneda.map j)) ∧
        ∀ v, pointsMap B S hS _ (yoneda.map j) v ∉ C := by
  obtain ⟨V, j, hj, hjr, -⟩ := exists_restrict_bigFppfOver U
    ⟨_, ((isClosed_pointTopology_yoneda_iff_isClosed_image B S hS U C).1 hC).isOpen_compl⟩
  have hr (a : points B S hS (yoneda.obj U)) :
      pointsToScheme B S hS U a ∈ Set.range ((BigFppfOver.toScheme B S hS).map j) ↔ a ∉ C := by
    rw [hjr]
    exact ((injective_pointsToScheme B S hS U).mem_set_image).not
  refine ⟨V, j, ?_, exists_pointsMap_yonedaMap_eq_of_mem_range B S hS j u ((hr u).mpr hu), fun v ↦
    (hr _).mp ⟨pointsToScheme B S hS V v, (pointsToScheme_pointsMap_yoneda B S hS j v).symm⟩⟩
  exact isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ j).2 hj))

/-- Let `f : X ⟶ Y` be proper and locally quasi-finite and `y` a point of `Y`.  There is an étale
morphism `U ⟶ Y` from a scheme with `y` in its image such that the base change of `f` to `U` is
finite. -/
private theorem exists_isEtale_isFinite_of_isPullback (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsProper B S hS f)
    (hqf : IsLocallyQuasiFinite B S hS f) (y : points B S hS Y) :
    ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ Y), IsEtale B S hS g ∧
      y ∈ Set.range (pointsMap B S hS _ g) ∧
      ∀ {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : P ⟶ yoneda.obj U} {q : P ⟶ X},
        IsPullback q p f g → IsFinite B S hS p := by
  obtain ⟨p₀, rfl⟩ := Quot.exists_rep y
  obtain ⟨n, x, -, hx⟩ := (finite_setFibre_of_isProper B S hS hX hY f hf hqf p₀).fin_param
  obtain ⟨U, g, u, hg, hu, H⟩ := exists_isEtale_isClopen_isFinite B S hS hX hY f
    (p₀.class B S hS Y) x (fun i ↦ hx.subset ⟨i, rfl⟩) hf.2.1.1 hf.1
    (fun i ↦ isQuasiFiniteAt_of_isLocallyQuasiFinite B S hS hX hqf _) (.inl hf.2.1.2)
  have sq := IsPullback.of_hasPullback g f
  have hU := isAlgebraicSpace_yoneda B S hS U
  have hP := isAlgebraicSpace_pullback B S hS g f hU hX hY
  obtain ⟨T, hT, hTf, hTu⟩ := H sq
  -- the image in `U` of the complement of `T` is closed and does not contain `u`
  have hC := isClosed_of_universallyClosed B S hS hU _
    (universallyClosed_pullback B S hS f g hf.2.2) _ hT.compl.isClosed
  obtain ⟨V, j, hj, ⟨v, hv⟩, hjC⟩ := exists_isEtale_yoneda_notMem B S hS hC (u := u) (by
    rintro ⟨a, ha, hau⟩
    refine ha ((hTu a hau).mpr (hx.ge ?_))
    change pointsMap B S hS X f _ = _
    rw [← pointsMap_comp_apply, ← sq.w, pointsMap_comp_apply, hau, hu])
  refine ⟨V, yoneda.map j ≫ g, isEtale_comp B S hS hj hg, ⟨v, by
    rw [pointsMap_comp_apply, hv, hu]⟩, fun {P p q} sq' ↦ ?_⟩
  obtain ⟨r, hr₁, -, hr⟩ := sq'.flip.exists_lift_comp
  obtain ⟨k, hk⟩ := (factorsThrough_openSubspace_iff_points B S hS hP
    (isAlgebraicSpace_of_iso B S hS sq'.isoPullback.symm (isAlgebraicSpace_pullback B S hS f _ hX
      (isAlgebraicSpace_yoneda B S hS V) hY)) _
    (isOpenSubspace_openSubspaceOfPoints B S hS hP T hT.isOpen) r).2 (by
      rw [range_pointsMap_ι_openSubspaceOfPoints]
      rintro _ ⟨a, rfl⟩
      by_contra ha
      refine hjC (pointsMap B S hS P p a) ⟨_, ha, ?_⟩
      rw [← pointsMap_comp_apply, hr₁, pointsMap_comp_apply])
  exact isFinite_of_isPullback B S hS (hr.flip.of_comp_mono_left hk) hTf

/-- A proper and locally quasi-finite morphism of algebraic spaces is finite. -/
@[stacks 0A4X "condition (2) implies condition (1)"]
theorem isFinite_of_isProper_of_isLocallyQuasiFinite
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hp : IsProper B S hS f) (hqf : IsLocallyQuasiFinite B S hS f) :
    IsFinite B S hS f := by
  have key (y : points B S hS Y) : ∃ Y' : Subfunctor Y, IsOpenSubspace B S hS Y' ∧
      y ∈ Set.range (pointsMap B S hS Y'.toFunctor Y'.ι) ∧
      IsFinite B S hS (pullback.snd f Y'.ι) := by
    obtain ⟨U, g, hg, hgy, hgf⟩ :=
      exists_isEtale_isFinite_of_isPullback B S hS hX hY f hp hqf y
    obtain ⟨hopen, hψ, hψs, -⟩ :=
      isOpenSubspace_etale_surjective_lift_openSubspaceOfPoints_range_yoneda B S hS hY U g
        (presheaf_etale_of_isEtale B S hS hg)
    set Y' := openSubspaceOfPoints B S hS Y (Set.range (pointsMap B S hS (yoneda.obj U) g))
    refine ⟨Y', hopen, by rwa [range_pointsMap_ι_openSubspaceOfPoints], ?_⟩
    have sq := (IsPullback.of_hasPullback (pullback.snd f Y'.ι) (Subfunctor.lift g
      (range_le_openSubspaceOfPoints_range_pointsMap g))).paste_horiz
        (IsPullback.of_hasPullback f Y'.ι)
    rw [Subfunctor.lift_ι] at sq
    exact isFinite_of_surjectiveEtaleChart B S hS
      (isAlgebraicSpace_pullback B S hS f Y'.ι hX hopen.1 hY) hopen.1 _ hψs
      (isEtale_of_presheaf_etale B S hS hψ) (hgf sq)
  choose Y' hopen hmem hfin using key
  obtain ⟨A, φ, hφ, -⟩ := hY.exists_atlas
  refine (isFinite_iff_zariskiCover B S hS f hX hY).2 ⟨(BigFppfOver.toScheme B S hS).obj A,
    fun a ↦ Y' (pointsMap B S hS _ φ ((pointsEquivScheme B S hS A).symm a)), ?_, fun a ↦ hfin _⟩
  refine (isZariskiCover_iff_iUnion_points B S hS Y hY _ _ fun a ↦ hopen _).2
    (Set.eq_univ_of_forall fun z ↦ ?_)
  obtain ⟨w, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY A φ).1 hφ z
  exact Set.mem_iUnion.2 ⟨pointsEquivScheme B S hS A w, by
    rw [Equiv.symm_apply_apply]
    exact hmem _⟩

/-- A finite morphism of algebraic spaces is proper and locally quasi-finite. -/
@[stacks 0A4X "condition (1) implies condition (2)"]
theorem isProper_and_isLocallyQuasiFinite_of_isFinite
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsFinite B S hS f) :
    IsProper B S hS f ∧ IsLocallyQuasiFinite B S hS f :=
  ⟨((isFinite_iff_isAffineHom_and_isProper B S hS hX hY f).mp hf).2,
    (isQuasiFinite_of_isFinite B S hS f hX hY hf).1⟩

/-- For a morphism `f` of algebraic spaces the following are equivalent: `f` is finite; `f` is
proper and locally quasi-finite; `f` is proper with discrete fibres; `f` is universally closed,
separated and locally of finite type, with discrete fibres. -/
@[stacks 0A4X "the four conditions collected as a TFAE",
  ega "IV 18.12.4",
  ega "III 4.4.11" "proper q-finite ⇒ finite", ega "III 4.4.2" "a) <=> c)"]
theorem isFinite_tfae (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) :
    List.TFAE
      [IsFinite B S hS f,
        IsProper B S hS f ∧ IsLocallyQuasiFinite B S hS f,
        IsProper B S hS f ∧ ∀ p : FieldValuedPoint B S hS Y,
          DiscreteTopology (points B S hS (pullback (yonedaEquiv.symm p.value) f)),
        UniversallyClosed B S hS f ∧ IsSeparated B S hS f ∧ IsLocallyOfFiniteType B S hS f ∧
          ∀ p : FieldValuedPoint B S hS Y,
            DiscreteTopology (points B S hS (pullback (yonedaEquiv.symm p.value) f))] := by
  tfae_have 1 → 2 := isProper_and_isLocallyQuasiFinite_of_isFinite B S hS hX hY f
  tfae_have 2 → 1 := fun h ↦ isFinite_of_isProper_of_isLocallyQuasiFinite B S hS hX hY f h.1 h.2
  tfae_have 2 ↔ 3 :=
    isProper_and_isLocallyQuasiFinite_iff_isProper_and_discreteFibres B S hS hX hY f
  tfae_have 3 ↔ 4 := by
    rw [isProper_iff_universallyClosed_isSeparated_isLocallyOfFiniteType B S hS hX hY f,
      and_assoc, and_assoc]
  tfae_finish

end AlgebraicGeometry.Space
