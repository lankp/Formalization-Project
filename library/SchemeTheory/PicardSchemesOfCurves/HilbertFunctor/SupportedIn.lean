/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorSupportedInOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FibreCardinality
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Basic

/-!
# Hilbert families supported in an open

Let $X$ be a scheme over $S$ and $U \subseteq X$ an open. The Hilbert families in $X$ whose closed
subschemes map into $U$ form a subfunctor of the Hilbert functor.

## Main definitions

* `DCAG.Hilbert.HilbertFamily.toAmbient`, `DCAG.Hilbert.HilbertFamily.structural`: the morphisms
  from the closed subscheme of a Hilbert family over $T$ to $X$ and to $T$.
* `DCAG.Hilbert.HilbertFamily.SupportedIn`, `DCAG.Hilbert.supportedIn`: the families supported in
  $U$, and the subfunctor that they form.
* `DCAG.Hilbert.HilbertFamily.notSupportedLocus`: the points of $T$ over which a family is not
  supported in $U$.

## Main results

* `DCAG.Hilbert.HilbertFamily.isClosed_notSupportedLocus`,
  `DCAG.Hilbert.HilbertFamily.baseChange_supportedIn_iff`: this set is closed, and the base change
  to $T'$ is supported in $U$ if and only if the image of $T'$ does not meet it.
* `DCAG.Hilbert.exists_isAffineOpen_supportedIn_of_specField`: a degree-$d$ family over a field is
  supported in an affine open if any $d$ points of a fibre of $X \to S$ lie in one.

## References

* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Hilbert

/-! ### Families supported in an open of the ambient scheme -/

/-- The projection `X ×_S T ⟶ X`. -/
def familyProjection {S : Scheme.{u}} (X T : Over S) :
    ((Over.pullback T.hom).obj X).left ⟶ X.left :=
  pullback.fst X.hom T.hom

/-- The morphisms `X ×_S T ⟶ X ⟶ S` and `X ×_S T ⟶ T ⟶ S` agree. -/
theorem familyProjection_comp {S : Scheme.{u}} (X T : Over S) :
    familyProjection X T ≫ X.hom = ((Over.pullback T.hom).obj X).hom ≫ T.hom :=
  pullback.condition

/-- The map `X ×_S T' ⟶ X ×_S T` is compatible with the projections to `X`. -/
theorem familyBaseChangeMap_comp_familyProjection {S : Scheme.{u}} (X : Over S) {T' T : Over S}
    (g : T' ⟶ T) :
    familyBaseChangeMap X g ≫ familyProjection X T = familyProjection X T' := by
  simp only [familyBaseChangeMap, familyProjection, pullback.map, pullback.lift_fst,
    Category.comp_id]

/-- The morphism to `X` from the closed subscheme of a Hilbert family. -/
def HilbertFamily.toAmbient {S : Scheme.{u}} {X T : Over S} {d : ℕ} (Z : HilbertFamily X T d) :
    Z.ideal.subscheme ⟶ X.left :=
  Z.ideal.subschemeι ≫ familyProjection X T

/-- A Hilbert family in `X` is *supported in* an open `U ⊆ X` if its closed subscheme maps into
`U`. -/
def HilbertFamily.SupportedIn {S : Scheme.{u}} {X T : Over S} {d : ℕ}
    (Z : HilbertFamily X T d) (U : X.left.Opens) : Prop :=
  ∀ z : Z.ideal.subscheme, Z.toAmbient z ∈ U

/-! ### Stability under base change -/

/-- The morphism from the closed subscheme of the base change of a Hilbert family to that of the
family. -/
def HilbertFamily.baseChangeMap {S : Scheme.{u}} {X : Over S} {T' T : Over S} {d : ℕ}
    (g : T' ⟶ T) (Z : HilbertFamily X T d) :
    (baseChange X g Z).ideal.subscheme ⟶ Z.ideal.subscheme :=
  (Z.ideal.comapIso (familyBaseChangeMap X g)).hom ≫
    pullback.snd (familyBaseChangeMap X g) Z.ideal.subschemeι

/-- `baseChangeMap` is compatible with the inclusions into `X ×_S T'` and `X ×_S T`. -/
theorem HilbertFamily.baseChangeMap_comp_subschemeι {S : Scheme.{u}} {X : Over S}
    {T' T : Over S} {d : ℕ} (g : T' ⟶ T) (Z : HilbertFamily X T d) :
    (baseChange X g Z).ideal.subschemeι ≫ familyBaseChangeMap X g =
      Z.baseChangeMap g ≫ Z.ideal.subschemeι := by
  change (Z.ideal.comap (familyBaseChangeMap X g)).subschemeι ≫ familyBaseChangeMap X g =
    ((Z.ideal.comapIso (familyBaseChangeMap X g)).hom ≫
      pullback.snd (familyBaseChangeMap X g) Z.ideal.subschemeι) ≫ Z.ideal.subschemeι
  rw [← Scheme.IdealSheafData.comapIso_hom_fst Z.ideal (familyBaseChangeMap X g),
    Category.assoc, Category.assoc, pullback.condition]

/-- `baseChangeMap` is compatible with the morphisms to `X`. -/
theorem HilbertFamily.baseChange_toAmbient {S : Scheme.{u}} {X : Over S} {T' T : Over S} {d : ℕ}
    (g : T' ⟶ T) (Z : HilbertFamily X T d) :
    (baseChange X g Z).toAmbient = Z.baseChangeMap g ≫ Z.toAmbient := by
  rw [HilbertFamily.toAmbient, HilbertFamily.toAmbient,
    ← familyBaseChangeMap_comp_familyProjection X g,
    ← Category.assoc ((baseChange X g Z).ideal.subschemeι),
    HilbertFamily.baseChangeMap_comp_subschemeι, Category.assoc]

/-- Being supported in an open of `X` is stable under base change. -/
theorem HilbertFamily.SupportedIn.baseChange {S : Scheme.{u}} {X : Over S} {T' T : Over S}
    {d : ℕ} {Z : HilbertFamily X T d} {U : X.left.Opens} (h : Z.SupportedIn U) (g : T' ⟶ T) :
    (DCAG.Hilbert.baseChange X g Z).SupportedIn U := by
  intro z
  simpa [HilbertFamily.baseChange_toAmbient] using h _

/-- **The subfunctor of the Hilbert families supported in an open `U ⊆ X`.** -/
def supportedIn {S : Scheme.{u}} (X : Over S) (d : ℕ) (U : X.left.Opens) :
    Subfunctor (hilbertFunctorOfRank X d) where
  obj _ := {Z | Z.SupportedIn U}
  map _ _ hZ := hZ.baseChange _

/-! ### The locus in the base over which a family is supported in an open -/

/-- The morphism to `T` from the closed subscheme of a Hilbert family over `T`. -/
def HilbertFamily.structural {S : Scheme.{u}} {X T : Over S} {d : ℕ} (Z : HilbertFamily X T d) :
    Z.ideal.subscheme ⟶ T.left :=
  Z.ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom

/-- The closed subscheme of a degree-`d` Hilbert family over `T` is finite locally free of rank `d`
over `T`. -/
instance HilbertFamily.isFiniteLocallyFreeOfRank_structural {S : Scheme.{u}} {X T : Over S}
    {d : ℕ} (Z : HilbertFamily X T d) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank Z.structural d :=
  Z.isFiniteLocallyFreeOfRank

/-- The closed subscheme of a Hilbert family over `T` is finite over `T`. -/
instance HilbertFamily.isFinite_structural {S : Scheme.{u}} {X T : Over S} {d : ℕ}
    (Z : HilbertFamily X T d) : IsFinite Z.structural :=
  ((DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    Z.structural).mp
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree Z.structural d)).1

/-- The set of points of `T` over which a Hilbert family is not supported in an open `U ⊆ X`: the
image in `T` of the points of its closed subscheme that do not map into `U`. -/
def HilbertFamily.notSupportedLocus {S : Scheme.{u}} {X T : Over S} {d : ℕ}
    (Z : HilbertFamily X T d) (U : X.left.Opens) : Set T.left :=
  Z.structural.base '' {z | Z.toAmbient z ∉ U}

/-- **The set of points of `T` over which a Hilbert family is not supported in `U` is closed.** -/
theorem HilbertFamily.isClosed_notSupportedLocus {S : Scheme.{u}} {X T : Over S} {d : ℕ}
    (Z : HilbertFamily X T d) (U : X.left.Opens) : IsClosed (Z.notSupportedLocus U) :=
  Z.structural.isClosedMap _ (U.2.preimage Z.toAmbient.continuous).isClosed_compl

/-- The closed subscheme of the base change of a Hilbert family is the base change of its closed
subscheme. -/
theorem HilbertFamily.isPullback_baseChangeMap {S : Scheme.{u}} {X : Over S} {T' T : Over S}
    {d : ℕ} (g : T' ⟶ T) (Z : HilbertFamily X T d) :
    IsPullback (Z.baseChangeMap g) (baseChange X g Z).structural Z.structural g.left :=
  isPullback_familyBaseChangeMap_subschemeι X g Z.ideal

/-- **The base change of a Hilbert family along `T' ⟶ T` is supported in `U` if and only if the
image of `T'` does not meet the set over which the family is not supported in `U`.** -/
theorem HilbertFamily.baseChange_supportedIn_iff {S : Scheme.{u}} {X : Over S} {T' T : Over S}
    {d : ℕ} (g : T' ⟶ T) (Z : HilbertFamily X T d) (U : X.left.Opens) :
    (baseChange X g Z).SupportedIn U ↔ ∀ t : T'.left, g.left t ∉ Z.notSupportedLocus U := by
  constructor
  · intro h t ⟨z, hz, hzt⟩
    obtain ⟨w, hw, -⟩ :=
      Scheme.exists_preimage_of_isPullback (Z.isPullback_baseChangeMap g) z t hzt
    subst hw
    exact hz (by simpa [HilbertFamily.baseChange_toAmbient] using h w)
  · intro h w
    by_contra hw
    refine h ((baseChange X g Z).structural w) ⟨Z.baseChangeMap g w, ?_, ?_⟩
    · simpa [HilbertFamily.baseChange_toAmbient] using hw
    · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        (Z.isPullback_baseChangeMap g).w]

/-! ### Families over a field -/

/-- A scheme that is finite locally free of rank `d` over a field has at most `d` points. -/
private theorem cardinalMk_le_of_isFiniteLocallyFreeOfRank (k : Type u) [Field k]
    {Z : Scheme.{u}} (d : ℕ) (p : Z ⟶ Spec (CommRingCat.of k))
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank p d] : Cardinal.mk Z ≤ d := by
  have key := cardinalMk_pullback_le_of_degree_le p d
    (fun k' _ g ↦ ⟨d, le_rfl, DCAG.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
      (IsPullback.of_hasPullback g p).flip⟩) k (𝟙 _)
  have hsq : IsPullback p (𝟙 Z) (𝟙 (Spec (CommRingCat.of k))) p := IsPullback.of_id_snd
  exact (Cardinal.mk_congr (Equiv.ofBijective _
    (ConcreteCategory.bijective_of_isIso hsq.isoPullback.hom.base))).trans_le key

/-- **A degree-`d` Hilbert family over a field is supported in an affine open of `X`** if any `d`
points of a fibre of `X ⟶ S` lie in an affine open of `X` [Stacks, proof of Tag 0B9A]. -/
theorem exists_isAffineOpen_supportedIn_of_specField {S : Scheme.{u}} (X : Over S) (d : ℕ)
    (hX : ∀ (s : S) (x : Fin d → X.left), (∀ i, X.hom (x i) = s) →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U)
    (k : Type u) [Field k] (g : Spec (CommRingCat.of k) ⟶ S)
    (Z : HilbertFamily X (Over.mk g) d) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ Z.SupportedIn U := by
  have : Subsingleton ((Over.mk g).left : Type u) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k) : Type u))
  have hcomm : ∀ z, X.hom (Z.toAmbient z) = g (Z.structural z) := by
    intro z
    simp only [HilbertFamily.toAmbient, HilbertFamily.structural, ← Scheme.Hom.comp_apply,
      Category.assoc, familyProjection_comp, Over.mk_hom]
  rcases isEmpty_or_nonempty Z.ideal.subscheme with he | hne
  · exact ⟨⊥, isAffineOpen_bot _, he.elim⟩
  obtain ⟨e⟩ := (Cardinal.lift_mk_le'.{u, 0} (α := Z.ideal.subscheme) (β := Fin d)).mp
    (by simpa using cardinalMk_le_of_isFiniteLocallyFreeOfRank k d Z.structural)
  obtain ⟨U, hU, hmem⟩ := hX (g (Z.structural hne.some))
    (fun i ↦ Z.toAmbient (Function.invFun e i)) fun i ↦ by
      rw [hcomm]
      exact congrArg _ (Subsingleton.elim _ _)
  exact ⟨U, hU, fun z ↦ by simpa only [Function.leftInverse_invFun e.injective z] using hmem (e z)⟩

/-- A family over the spectrum of a field lies in the subfunctor of the families supported in `U`
for an affine open `U` of `X`. -/
theorem exists_isAffineOpen_mem_supportedIn_of_specField {S : Scheme.{u}} (X : Over S) (d : ℕ)
    (hX : ∀ (s : S) (x : Fin d → X.left), (∀ i, X.hom (x i) = s) →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U)
    (k : Type u) [Field k] (g : Spec (CommRingCat.of k) ⟶ S)
    (Z : (hilbertFunctorOfRank X d).obj (Opposite.op (Over.mk g))) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧
      Z ∈ (supportedIn X d U).obj (Opposite.op (Over.mk g)) :=
  exists_isAffineOpen_supportedIn_of_specField X d hX k g Z

end DCAG.Hilbert

end
