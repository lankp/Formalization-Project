/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/FindingAffineOpens/
CommonAffineOpenOfDimensionOnePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import SchemeTheory.Varieties.DimensionOne.GlueFinite
public import SchemeTheory.Varieties.DimensionOne.TensorProductCriterion
public import SchemeTheory.Varieties.FindingAffineOpens.CommonAffineOpenOfStalks

/-!
# A finite family of one-dimensional points lies in a common affine open

Let `X` be an integral separated scheme and let `x₁, …, x_r` be finitely many points of `X`
whose local rings are Noetherian of Krull dimension at most one. Then a single affine open
subscheme of `X` contains all of them.

## Main results

* `AlgebraicGeometry.exists_isAffineOpen_containing_of_stalk_krullDimLE_one`: the common affine
  open.

## References

* [Stacks Project, Tag 09NJ](https://stacks.math.columbia.edu/tag/09NJ)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- On an integral scheme the local ring at a point other than the generic point is not a
field. -/
private lemma not_isField_stalk_of_ne_genericPoint (X : Scheme.{u}) [IsIntegral X]
    {x : X} (hx : x ≠ genericPoint X) :
    ¬ IsField (X.presheaf.stalk x) := by
  intro hfield
  let := hfield.toField
  have hsub : Subsingleton (PrimeSpectrum (X.presheaf.stalk x)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.2 hfield
  have hgen : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec X).specializes trivial
  obtain ⟨y, hy⟩ := hgen
  have hy' : y = IsLocalRing.closedPoint (X.presheaf.stalk x) := hsub.elim _ _
  apply hx
  simpa [hy'] using hy

/-- On an integral scheme the local ring at a point other than the generic point, if of Krull
dimension at most one, has Krull dimension exactly one. -/
private lemma ringKrullDim_stalk_eq_one_of_ne_genericPoint (X : Scheme.{u}) [IsIntegral X]
    {x : X} (hx : x ≠ genericPoint X)
    (h_dimension : Ring.KrullDimLE 1 (X.presheaf.stalk x)) :
    ringKrullDim (X.presheaf.stalk x) = 1 := by
  let R := X.presheaf.stalk x
  have hnot : ¬ ringKrullDim R ≤ 0 := by
    intro h0
    apply not_isField_stalk_of_ne_genericPoint X hx
    let : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h0
    exact Ring.KrullDimLE.isField_of_isDomain
  exact le_antisymm (Ring.krullDimLE_iff.mp h_dimension) (Order.succ_le_of_lt (lt_of_not_ge hnot))

/-- For subrings `A ≤ O` of a field `K` with `K` the fraction field of `A`, if the nonzero elements
of `A` are units of `O` then `O` is a field. -/
private lemma isField_of_forall_isUnit_inclusion {K : Type u} [Field K] {A O : Subring K}
    [IsFractionRing A K] (hAO : A ≤ O) (h : ∀ b : A, b ≠ 0 → IsUnit (Subring.inclusion hAO b)) :
    IsField O := by
  have hsurj : Function.Surjective (O.subtype : O →+* K) := fun z ↦ by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A z
    obtain ⟨u, hu⟩ := h b (nonZeroDivisors.ne_zero hb)
    have hmul : (((u⁻¹ : Units O) : O) : K) * (b : K) = 1 :=
      (congrArg (fun x : O ↦ (((u⁻¹ : Units O) : O) : K) * (x : K)) hu).symm.trans
        (congrArg Subtype.val (Units.inv_mul u))
    refine ⟨Subring.inclusion hAO a * ↑u⁻¹, ?_⟩
    change (a : K) * (((u⁻¹ : Units O) : O) : K) = (a : K) / (b : K)
    rw [eq_inv_of_mul_eq_one_left hmul, div_eq_mul_inv]
  let e : O ≃+* K := RingEquiv.ofBijective O.subtype ⟨Subring.subtype_injective O, hsurj⟩
  exact e.toMulEquiv.isField (Field.toIsField K)

/-- For local subrings `A ≤ O` of a field `K` with `K` the fraction field of `A` and `A` of
Krull dimension at most one, the inclusion is a local homomorphism as soon as `O` is not a
field. -/
private lemma isLocalHom_subringInclusion_of_krullDimLE_one
    {K : Type u} [Field K] {A O : Subring K} [IsFractionRing A K]
    [IsLocalRing A] [IsLocalRing O] (h_dim : Ring.KrullDimLE 1 A)
    (hO : ¬ IsField O)
    (hAO : A ≤ O) : IsLocalHom (Subring.inclusion hAO) := by
  let f := Subring.inclusion hAO
  have hPne : (IsLocalRing.maximalIdeal O).comap f ≠ ⊥ := fun hPbot ↦
    hO <| isField_of_forall_isUnit_inclusion hAO fun b hb ↦
      IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ hb <| by
        simpa [hPbot] using show b ∈ (IsLocalRing.maximalIdeal O).comap f from hmem
  have hPprime : ((IsLocalRing.maximalIdeal O).comap f).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal O).isPrime.comap f
  let : Ring.KrullDimLE 1 A := h_dim
  have hPmax : ((IsLocalRing.maximalIdeal O).comap f).IsMaximal :=
    hPprime.isMaximal_of_ne_bot hPne
  have hP : (IsLocalRing.maximalIdeal O).comap f = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal hPmax
  refine ⟨fun a hfa ↦ IsLocalRing.notMem_maximalIdeal.1 fun ha ↦
    IsLocalRing.notMem_maximalIdeal.2 hfa ?_⟩
  change a ∈ (IsLocalRing.maximalIdeal O).comap f
  rwa [hP]

/-- The image of a ring in its field of fractions has that field as its own field of
fractions. -/
private lemma isFractionRing_range_algebraMap {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsFractionRing (algebraMap R K).range K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective R z
  exact ⟨⟨algebraMap R K a, ⟨a, rfl⟩⟩, ⟨algebraMap R K b, ⟨b, rfl⟩⟩, hdiv.symm⟩

/-- A subring of a field containing a subring with that field as fraction field again has it
as fraction field. -/
private lemma isFractionRing_of_subring_le {K : Type*} [Field K] {A O : Subring K}
    [IsFractionRing A K] (hAO : A ≤ O) : IsFractionRing O K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A z
  exact ⟨⟨a.1, hAO a.2⟩, ⟨b.1, hAO b.2⟩, hab.symm⟩

/-- The local ring at a point of an integral scheme, as a subring of the function field. -/
private noncomputable abbrev stalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- The isomorphism from the local ring at a point of an integral scheme to its image in the
function field. -/
private noncomputable def stalkRangeEquiv (X : Scheme.{u}) [IsIntegral X] (x : X) :
    X.presheaf.stalk x ≃+* stalkSubring X x :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨(fun _ _ hab ↦ IsFractionRing.injective _ _ (congrArg Subtype.val hab)),
      RingHom.rangeRestrict_surjective (algebraMap (X.presheaf.stalk x) X.functionField)⟩

/-- The canonical morphism to an integral scheme from the spectrum of the local ring at a point,
the local ring being taken in the function field. -/
private noncomputable def fromSpecStalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Spec (.of (stalkSubring X x)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (stalkRangeEquiv X x).toRingHom) ≫ X.fromSpecStalk x

private instance (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsFractionRing (stalkSubring X x) X.functionField :=
  isFractionRing_range_algebraMap

private instance (X : Scheme.{u}) [IsIntegral X] (x : X) : IsLocalRing (stalkSubring X x) :=
  (stalkRangeEquiv X x).isLocalRing

/-- The composition of the morphism from the spectrum of the function field to the spectrum of the
local ring at `x` with the canonical morphism to `X` is the canonical morphism at the generic point.
-/
private lemma specMap_algebraMap_comp_fromSpecStalkSubring (X : Scheme.{u}) [IsIntegral X]
    (x : X) :
    Spec.map (CommRingCat.ofHom (algebraMap (stalkSubring X x) X.functionField)) ≫
      fromSpecStalkSubring X x = X.fromSpecStalk (genericPoint X) := by
  have h : (algebraMap (stalkSubring X x) X.functionField).comp (stalkRangeEquiv X x).toRingHom =
      algebraMap (X.presheaf.stalk x) X.functionField := rfl
  rw [fromSpecStalkSubring, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec X).specializes trivial)

/-- The isomorphism between the spectra of the local ring at `x` and of its image in the function
field maps the closed point to the closed point. -/
private lemma specMap_stalkRangeEquiv_closedPoint (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Spec.map (CommRingCat.ofHom (stalkRangeEquiv X x).toRingHom)
      (IsLocalRing.closedPoint (stalkSubring X x)) =
        IsLocalRing.closedPoint (X.presheaf.stalk x) := by
  have : IsLocalHom (stalkRangeEquiv X x).toRingHom := isLocalHom_toRingHom (stalkRangeEquiv X x)
  exact IsLocalRing.comap_closedPoint (stalkRangeEquiv X x).toRingHom

/-- The closed point of the spectrum of the local ring at `x` goes to `x`. -/
private lemma fromSpecStalkSubring_closedPoint (X : Scheme.{u}) [IsIntegral X] (x : X) :
    fromSpecStalkSubring X x (IsLocalRing.closedPoint (stalkSubring X x)) = x := by
  exact (congrArg (X.fromSpecStalk x) (specMap_stalkRangeEquiv_closedPoint X x)).trans
    Scheme.fromSpecStalk_closedPoint

/-- A composite of morphisms of schemes induces an isomorphism on the stalk at a point whenever
both factors do. -/
private lemma isIso_stalkMap_comp_of_isIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (hg : IsIso (g.stalkMap (f x))) (hf : IsIso (f.stalkMap x)) :
    IsIso ((f ≫ g).stalkMap x) := by
  rw [Scheme.Hom.stalkMap_comp]
  exact IsIso.comp_isIso' hg hf

/-- If the composite of an open immersion `f` and a morphism `g` induces an isomorphism on the stalk
at `x`, then so does `g` at `f x`. -/
private lemma isIso_stalkMap_of_isIso_stalkMap_comp_of_isOpenImmersion {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (hf : IsOpenImmersion f) (h : IsIso ((f ≫ g).stalkMap x)) :
    IsIso (g.stalkMap (f x)) := by
  have : IsIso (g.stalkMap (f x) ≫ f.stalkMap x) := by rwa [← Scheme.Hom.stalkMap_comp]
  have : IsIso (f.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp hf).2 x
  exact IsIso.of_isIso_comp_right _ (f.stalkMap x)

/-- The canonical morphism to `X` from the spectrum of the local ring at a point, taken in the
function field, is an isomorphism on the stalks at the closed point. -/
private lemma isIso_stalkMap_fromSpecStalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsIso ((fromSpecStalkSubring X x).stalkMap
      (IsLocalRing.closedPoint (stalkSubring X x))) := by
  let s := Spec.map (CommRingCat.ofHom (stalkRangeEquiv X x).toRingHom)
  have : IsIso s :=
    (Scheme.Spec.mapIso (stalkRangeEquiv X x).toCommRingCatIso.op).isIso_hom
  have hs : s (IsLocalRing.closedPoint (stalkSubring X x)) =
      IsLocalRing.closedPoint (X.presheaf.stalk x) := specMap_stalkRangeEquiv_closedPoint X x
  refine isIso_stalkMap_comp_of_isIso s (X.fromSpecStalk x) _ ?_
    (((isIso_iff_isIso_stalkMap s).mp inferInstance).2 _)
  rw [hs]
  have : IsIso ((X.fromSpecStalk x).stalkMap (IsLocalRing.closedPoint (X.presheaf.stalk x)) ≫
      (stalkClosedPointIso (X.presheaf.stalk x)).hom) := by
    rw [← Scheme.stalkClosedPointTo, Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (stalkClosedPointIso (X.presheaf.stalk x)).hom

/-- If the local ring at a point, of dimension at most one, lies in a discrete valuation ring `O`
of the function field, then the morphism from the generic point extends to the spectrum of `O`,
with the closed point going to the given point. -/
private lemma exists_specMap_of_stalkSubring_le (X : Scheme.{u}) [IsIntegral X]
    {O : Subring X.functionField} [IsDiscreteValuationRing O] (x : X)
    (hdim : Ring.KrullDimLE 1 (stalkSubring X x)) (hO : stalkSubring X x ≤ O) :
    ∃ l : Spec (.of O) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ l =
          X.fromSpecStalk (genericPoint X) ∧
        l (IsLocalRing.closedPoint O) = x := by
  have : IsLocalHom (Subring.inclusion hO) :=
    isLocalHom_subringInclusion_of_krullDimLE_one hdim
      (IsDiscreteValuationRing.not_isField O) hO
  refine ⟨Spec.map (CommRingCat.ofHom (Subring.inclusion hO)) ≫ fromSpecStalkSubring X x, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    exact specMap_algebraMap_comp_fromSpecStalkSubring X x
  · exact (congrArg (fromSpecStalkSubring X x)
      (IsLocalRing.comap_closedPoint (Subring.inclusion hO))).trans
        (fromSpecStalkSubring_closedPoint X x)

/-- On an integral separated scheme, two points of codimension at most one whose local rings lie
in one discrete valuation ring of the function field are equal, by the valuative criterion. -/
private lemma eq_of_stalkSubring_le (X : Scheme.{u}) [IsIntegral X] [X.IsSeparated]
    {O : Subring X.functionField} [IsDiscreteValuationRing O] {x y : X}
    (hx : Ring.KrullDimLE 1 (stalkSubring X x)) (hy : Ring.KrullDimLE 1 (stalkSubring X y))
    (hxO : stalkSubring X x ≤ O) (hyO : stalkSubring X y ≤ O) : x = y := by
  have : IsFractionRing O X.functionField := isFractionRing_of_subring_le hxO
  obtain ⟨l, hl, hlx⟩ := exists_specMap_of_stalkSubring_le X x hx hxO
  obtain ⟨m, hm, hmy⟩ := exists_specMap_of_stalkSubring_le X y hy hyO
  let S : ValuativeCommSq (terminal.from X) :=
    { R := O
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := terminal.from _
      commSq := ⟨Subsingleton.elim _ _⟩ }
  have : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  have h : l = m := congrArg CommSq.LiftStruct.l (Subsingleton.elim
    (⟨l, hl, Subsingleton.elim _ _⟩ : S.commSq.LiftStruct) ⟨m, hm, Subsingleton.elim _ _⟩)
  rw [← hlx, ← hmy, h]

section Glue

variable {K : Type u} [Field K] {J : Type u} [Finite J] [Nonempty J] (B : J → Subring K)
  [∀ j, IsFractionRing (B j) K] [∀ j, IsNoetherianRing (B j)]
  [∀ j, Finite (MaximalSpectrum (B j))]

/-- The spectra of the rings `B j` as an open cover of the spectrum of their intersection. -/
private noncomputable def gluedCover (hdim : ∀ j, ringKrullDim (B j) = 1)
    (hsurj : ∀ j k : J, j ≠ k → Function.Surjective
      (Algebra.TensorProduct.lift (B := B k) (B j).subtype.toIntAlgHom
        (B k).subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) :
    (Spec (.of (Subring.gluedSubring B))).OpenCover :=
  Scheme.Cover.mkOfCovers J (fun j ↦ Spec (.of (B j)))
    (fun j ↦ Spec.map (CommRingCat.ofHom (Subring.gluedSubringInclusion B j)))
    (fun x ↦ by
      obtain ⟨j, q, hq⟩ := Set.mem_iUnion.mp
        ((Subring.iUnion_range_comap_gluedSubringInclusion B hdim hsurj).ge (Set.mem_univ x))
      exact ⟨j, q, hq⟩)
    (Subring.isOpenImmersion_specMap_gluedSubringInclusion B hdim hsurj)

omit [Finite J] [Nonempty J] [∀ j, IsFractionRing (B j) K] [∀ j, IsNoetherianRing (B j)]
  [∀ j, Finite (MaximalSpectrum (B j))] in
/-- The morphism from the spectrum of `K` to the spectrum of the intersection of the `B j` factors
through the spectrum of each `B j`. -/
private lemma specMap_algebraMap_comp_gluedSubringInclusion (j : J) :
    Spec.map (CommRingCat.ofHom (algebraMap (B j) K)) ≫
        Spec.map (CommRingCat.ofHom (Subring.gluedSubringInclusion B j)) =
      Spec.map (CommRingCat.ofHom (algebraMap (Subring.gluedSubring B) K)) :=
  (Spec.map_comp _ _).symm

/-- The morphism from the spectrum of a field to the spectrum of a subring is dominant. -/
private lemma isDominant_specMap_algebraMap_subring (R : Subring K) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  rw [isDominant_iff]
  exact PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _ |>.mpr
    ((RingHom.injective_iff_ker_eq_bot (algebraMap R K)).mp Subtype.val_injective ▸ bot_le)

/-- Morphisms from the spectra of the rings `B j` to a separated scheme that agree on the spectrum
of the common field of fractions glue to the spectrum of the intersection of the `B j`. -/
private lemma exists_glued_hom {X : Scheme.{u}} [X.IsSeparated]
    (hdim : ∀ j, ringKrullDim (B j) = 1)
    (hsurj : ∀ j k : J, j ≠ k → Function.Surjective
      (Algebra.TensorProduct.lift (B := B k) (B j).subtype.toIntAlgHom
        (B k).subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)))
    (l : ∀ j, Spec (.of (B j)) ⟶ X) (η : Spec (.of K) ⟶ X)
    (hl : ∀ j, Spec.map (CommRingCat.ofHom (algebraMap (B j) K)) ≫ l j = η) :
    ∃ f : Spec (.of (Subring.gluedSubring B)) ⟶ X, ∀ j,
      Spec.map (CommRingCat.ofHom (Subring.gluedSubringInclusion B j)) ≫ f = l j := by
  let 𝒰 := gluedCover B hdim hsurj
  refine ⟨𝒰.glueMorphisms l fun j k ↦ ?_, 𝒰.ι_glueMorphisms l _⟩
  let q (j : J) : Spec (.of K) ⟶ 𝒰.X j := Spec.map (CommRingCat.ofHom (algebraMap (B j) K))
  have hq (j : J) : q j ≫ 𝒰.f j =
      Spec.map (CommRingCat.ofHom (algebraMap (Subring.gluedSubring B) K)) :=
    specMap_algebraMap_comp_gluedSubringInclusion B j
  let q' : Spec (.of K) ⟶ pullback (𝒰.f j) (𝒰.f k) :=
    pullback.lift (q j) (q k) ((hq j).trans (hq k).symm)
  have : IsReduced (pullback (𝒰.f j) (𝒰.f k)) :=
    isReduced_of_isOpenImmersion (pullback.fst (𝒰.f j) (𝒰.f k) ≫ 𝒰.f j)
  have h : q' ≫ pullback.fst (𝒰.f j) (𝒰.f k) ≫ 𝒰.f j =
      Spec.map (CommRingCat.ofHom (algebraMap (Subring.gluedSubring B) K)) :=
    (pullback.lift_fst_assoc ..).trans (hq j)
  have : IsDominant (q' ≫ pullback.fst (𝒰.f j) (𝒰.f k) ≫ 𝒰.f j) := by
    rw [h]
    exact isDominant_specMap_algebraMap_subring _
  have : IsDominant q' := IsDominant.of_comp_of_isOpenImmersion q' (pullback.fst _ _ ≫ 𝒰.f j)
  apply ext_of_isDominant q'
  exact (pullback.lift_fst_assoc ..).trans
    (((hl j).trans (hl k).symm).trans (pullback.lift_snd_assoc ..).symm)

end Glue

/-- Let `R` be a subring of the function field of an integral scheme `X`. A morphism from the
spectrum of `R` to `X` that restricts to the canonical morphism on the spectrum of the function
field maps the generic point to the generic point. -/
private lemma apply_genericPoint_of_specMap_algebraMap_comp {X : Scheme.{u}} [IsIntegral X]
    {R : Subring X.functionField} (f : Spec (.of R) ⟶ X)
    (hf : Spec.map (CommRingCat.ofHom (algebraMap R X.functionField)) ≫ f =
      X.fromSpecStalk (genericPoint X)) : f (genericPoint (Spec (.of R))) = genericPoint X := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap R X.functionField))
      (IsLocalRing.closedPoint X.functionField) = genericPoint (Spec (.of R)) := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change (IsLocalRing.maximalIdeal X.functionField).comap (algebraMap R X.functionField) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact Ideal.comap_bot_of_injective _ Subtype.val_injective
  rw [← h]
  exact (congrArg (fun g : Spec X.functionField ⟶ X ↦ g (IsLocalRing.closedPoint _)) hf).trans
    Scheme.fromSpecStalk_closedPoint

/-- Let `x ≠ y` be points of an integral separated scheme whose local rings have dimension one. The
function field contains no discrete valuation ring that contains both local rings, so the
multiplication `𝒪_{X, x} ⊗ 𝒪_{X, y} ⟶ K(X)` is surjective. -/
private lemma surjective_lift_stalkSubring (X : Scheme.{u}) [IsIntegral X] [X.IsSeparated]
    {x y : X} [IsNoetherianRing (stalkSubring X x)] (hdim : ringKrullDim (stalkSubring X x) = 1)
    (hx : Ring.KrullDimLE 1 (stalkSubring X x)) (hy : Ring.KrullDimLE 1 (stalkSubring X y))
    (hxy : x ≠ y) : Function.Surjective
      (Algebra.TensorProduct.lift (B := stalkSubring X y) (stalkSubring X x).subtype.toIntAlgHom
        (stalkSubring X y).subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)) := by
  by_contra h
  obtain ⟨O, _, hO, hO'⟩ :=
    (Subring.not_surjective_tensorProduct_iff_exists_isDiscreteValuationRing _ _ hdim).mp h
  exact hxy (eq_of_stalkSubring_le X hx hy hO hO')

/-- Finitely many distinct points of an integral separated scheme whose local rings are Noetherian
of dimension one lie in a common affine open. -/
private lemma exists_isAffineOpen_containing_of_stalkSubring (X : Scheme.{u}) [IsIntegral X]
    [X.IsSeparated] {J : Type u} [Finite J] [Nonempty J] (x : J → X)
    (hx : Function.Injective x) (hN : ∀ j, IsNoetherianRing (stalkSubring X (x j)))
    (hdim : ∀ j, ringKrullDim (stalkSubring X (x j)) = 1) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ j, x j ∈ U := by
  let B (j : J) := stalkSubring X (x j)
  have (j : J) : Finite (MaximalSpectrum (B j)) := inferInstance
  have hle (j : J) : Ring.KrullDimLE 1 (B j) := Ring.krullDimLE_iff.mpr (hdim j).le
  have hsurj (j k : J) (hjk : j ≠ k) :=
    surjective_lift_stalkSubring X (hdim j) (hle j) (hle k) (hx.ne hjk)
  obtain ⟨f, hf⟩ := exists_glued_hom B hdim hsurj
    (fun j ↦ fromSpecStalkSubring X (x j)) _
    fun j ↦ specMap_algebraMap_comp_fromSpecStalkSubring X (x j)
  let g (j : J) := Spec.map (CommRingCat.ofHom (Subring.gluedSubringInclusion B j))
  have hgen : f (genericPoint _) = genericPoint X := by
    obtain ⟨j⟩ := ‹Nonempty J›
    refine apply_genericPoint_of_specMap_algebraMap_comp f ?_
    rw [← specMap_algebraMap_comp_gluedSubringInclusion B j, Category.assoc, hf]
    exact specMap_algebraMap_comp_fromSpecStalkSubring X (x j)
  obtain ⟨U, hU, h⟩ := exists_isAffineOpen_containing_image_of_genericPoints_injOn f
    (by simp [genericPoints_eq_singleton])
    (by simpa only [genericPoints_eq_singleton, Set.mapsTo_singleton, Set.mem_singleton_iff]
      using hgen)
    (by simp only [genericPoints_eq_singleton, Set.injOn_singleton])
    (fun j ↦ g j (IsLocalRing.closedPoint (B j)))
    (fun j ↦ isIso_stalkMap_of_isIso_stalkMap_comp_of_isOpenImmersion (g j) f _
      (Subring.isOpenImmersion_specMap_gluedSubringInclusion B hdim hsurj j) (by
        rw [hf]
        exact isIso_stalkMap_fromSpecStalkSubring X (x j)))
  refine ⟨U, hU, fun j ↦ ?_⟩
  have hj : f (g j (IsLocalRing.closedPoint (B j))) = x j :=
    (congrArg (fun q : Spec (.of (B j)) ⟶ X ↦ q (IsLocalRing.closedPoint (B j))) (hf j)).trans
      (fromSpecStalkSubring_closedPoint X (x j))
  exact hj ▸ h j

/-- [Stacks, Tag 09NJ] A finite family of points on an integral separated scheme, whose local rings
are Noetherian of Krull dimension at most one, lies in a common affine open. -/
@[stacks 09NJ]
theorem exists_isAffineOpen_containing_of_stalk_krullDimLE_one
    (X : Scheme.{u}) [IsIntegral X] [X.IsSeparated]
    {ι : Type v} [Finite ι] (x : ι → X)
    (h_noetherian : ∀ i, IsNoetherianRing (X.presheaf.stalk (x i)))
    (h_dimension : ∀ i, Ring.KrullDimLE 1 (X.presheaf.stalk (x i))) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  by_cases hgeneric : ∀ i, x i = genericPoint X
  · obtain ⟨U, hU, hηU, _⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := genericPoint X) (by simp)
    exact ⟨U, hU, fun i ↦ by simpa [hgeneric i] using hηU⟩
  let J : Type u := {y : X // y ∈ Set.range x ∧ y ≠ genericPoint X}
  have : Finite J := ((Set.finite_range x).subset fun _ h ↦ h.1).to_subtype
  have : Nonempty J := by
    obtain ⟨i, hi⟩ := not_forall.mp hgeneric
    exact ⟨⟨x i, ⟨i, rfl⟩, hi⟩⟩
  obtain ⟨U, hU, h⟩ := exists_isAffineOpen_containing_of_stalkSubring X (fun y : J ↦ y.1)
    Subtype.val_injective
    (fun ⟨_, ⟨i, rfl⟩, _⟩ ↦
      have := h_noetherian i
      isNoetherianRing_of_ringEquiv _ (stalkRangeEquiv X (x i)))
    (fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ (ringKrullDim_eq_of_ringEquiv (stalkRangeEquiv X (x i))).symm.trans
      (ringKrullDim_stalk_eq_one_of_ne_genericPoint X hi (h_dimension i)))
  refine ⟨U, hU, fun i ↦ ?_⟩
  by_cases hi : x i = genericPoint X
  · obtain ⟨j⟩ := ‹Nonempty J›
    exact hi ▸ ((genericPoint_spec X).specializes trivial).mem_open U.2 (h j)
  · exact h ⟨x i, ⟨i, rfl⟩, hi⟩

end AlgebraicGeometry
