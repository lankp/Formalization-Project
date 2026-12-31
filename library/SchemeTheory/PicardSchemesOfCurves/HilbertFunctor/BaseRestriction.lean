/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorBaseRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.SupportedInIso
public import SchemeTheory.Schemes.PicardScheme.Jacobian.OpenSubfunctor

/-!
# The Hilbert functor over an open of the base

Let $X$ be a scheme over $S$ and $V \subseteq S$ an open. The Hilbert families in $X$ over schemes
$T$ over $S$ that map into $V$ form a subfunctor of the Hilbert functor. It is the Hilbert functor
of $X \times_S V$ over $V$.

## Main definitions

* `DCAG.Hilbert.overOpen`: the subfunctor.
* `DCAG.Hilbert.baseRestrict`: the scheme $X \times_S V$ over $V$.
* `DCAG.Hilbert.liftToOpen`: a scheme over $S$ that maps into $V$, as a scheme over $V$.
* `DCAG.Hilbert.familyLiftEquiv`: the bijection between the Hilbert families in $X \times_S V$ and
  in $X$ over such a scheme.

## Main results

* `DCAG.Hilbert.isOpenSubfunctor_overOpen`: the subfunctor is open.
* `DCAG.Hilbert.exists_mem_overOpen_of_specField`: for an open covering of $S$, each Hilbert family
  over a field lies in one of the subfunctors.
* `DCAG.Hilbert.overOpenRepresentableBy`: a scheme that represents the Hilbert functor of
  $X \times_S V$ over $V$ represents the subfunctor.

## References

* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}}

/-! ### The subfunctor, its openness and the covering property -/

/-- **The subfunctor of the Hilbert families over schemes `T` over `S` that map into an open
`V ⊆ S`.** -/
def overOpen (X : Over S) (d : ℕ) (V : S.Opens) : Subfunctor (hilbertFunctorOfRank X d) where
  obj T := {_Z | Set.range T.unop.hom ⊆ V}
  map g _ h := by
    rintro _ ⟨t, rfl⟩
    rw [← Over.w g.unop, Scheme.Hom.comp_apply]
    exact h ⟨_, rfl⟩

/-- **The subfunctor `overOpen X d V` is open.** -/
theorem isOpenSubfunctor_overOpen (X : Over S) (d : ℕ) (V : S.Opens) :
    IsOpenSubfunctor (overOpen X d V) := by
  intro T (Z : HilbertFamily X T d)
  refine ⟨T.hom ⁻¹ᵁ V, fun T' g ↦ ?_⟩
  change Set.range T'.hom ⊆ V ↔ _
  rw [← Over.w g]
  constructor <;> rintro h _ ⟨t, rfl⟩ <;> exact h ⟨t, rfl⟩

/-- If the opens `V i` cover `S`, then each Hilbert family over a field lies in one of the
subfunctors `overOpen X d (V i)`. -/
theorem exists_mem_overOpen_of_specField (X : Over S) (d : ℕ) {ι : Type*} (V : ι → S.Opens)
    (hV : ∀ s : S, ∃ i, s ∈ V i) (k : Type u) [Field k] (g : Spec (CommRingCat.of k) ⟶ S)
    (Z : HilbertFamily X (Over.mk g) d) : ∃ i, Z ∈ (overOpen X d (V i)).obj (op (Over.mk g)) := by
  have : Subsingleton (Spec (CommRingCat.of k) : Type u) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of k) : Type u) :=
    inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨i, hi⟩ := hV (g x)
  refine ⟨i, ?_⟩
  rintro _ ⟨y, rfl⟩
  change g y ∈ V i
  rwa [Subsingleton.elim (α := (Spec (CommRingCat.of k) : Type u)) y x]

/-! ### Schemes over an open of the base -/

/-- The scheme `X ×_S V` over an open `V ⊆ S`; reducible, since it is `Over.pullback`. -/
abbrev baseRestrict (X : Over S) (V : S.Opens) : Over V.toScheme :=
  (Over.pullback V.ι).obj X

/-- A scheme over `S` that maps into an open `V ⊆ S`, as a scheme over `V`. -/
def liftToOpen {V : S.Opens} (T : Over S) (h : Set.range T.hom ⊆ V) : Over V.toScheme :=
  Over.mk (IsOpenImmersion.lift V.ι T.hom (by rwa [Scheme.Opens.range_ι]))

/-- The underlying scheme of `liftToOpen T h` is that of `T`. -/
@[simp]
theorem liftToOpen_left {V : S.Opens} (T : Over S) (h : Set.range T.hom ⊆ V) :
    (liftToOpen T h).left = T.left :=
  rfl

/-- The structure morphism of `liftToOpen T h` followed by `V ⟶ S` is the structure morphism of
`T`. -/
@[reassoc (attr := simp)]
theorem liftToOpen_hom_ι {V : S.Opens} (T : Over S) (h : Set.range T.hom ⊆ V) :
    (liftToOpen T h).hom ≫ V.ι = T.hom :=
  IsOpenImmersion.lift_fac _ _ _

/-- A scheme over `S` with a morphism to a scheme over `V` maps into `V`. -/
theorem range_subset_of_hom {V : S.Opens} {H : Over V.toScheme} {T : Over S}
    (a : T ⟶ (Over.map V.ι).obj H) : Set.range T.hom ⊆ V := by
  rintro _ ⟨t, rfl⟩
  rw [← Over.w a, Over.map_obj_hom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (Scheme.Opens.range_ι V).subset ⟨_, rfl⟩

/-- A morphism over `S` between schemes that map into `V`, as a morphism over `V`. -/
def liftToOpenMap {V : S.Opens} {T' T : Over S} (f : T' ⟶ T) (h' : Set.range T'.hom ⊆ V)
    (h : Set.range T.hom ⊆ V) : liftToOpen T' h' ⟶ liftToOpen T h :=
  Over.homMk f.left (by
    change f.left ≫ IsOpenImmersion.lift V.ι T.hom _ = IsOpenImmersion.lift V.ι T'.hom _
    exact IsOpenImmersion.lift_uniq _ _ _ _
      ((Category.assoc _ _ _).trans ((congrArg (f.left ≫ ·) (liftToOpen_hom_ι T h)).trans
        (Over.w f))))

/-- Morphisms over `S` into a scheme over `V` regarded over `S` are morphisms over `V`. -/
def homLiftEquiv {V : S.Opens} {H : Over V.toScheme} (T : Over S) (h : Set.range T.hom ⊆ V) :
    (T ⟶ (Over.map V.ι).obj H) ≃ (liftToOpen T h ⟶ H) where
  toFun a := Over.homMk a.left (by
    change a.left ≫ H.hom = IsOpenImmersion.lift V.ι T.hom _
    exact IsOpenImmersion.lift_uniq _ _ _ _ ((Category.assoc _ _ _).trans (by
      simpa using Over.w a)))
  invFun b := Over.homMk b.left (by
    change b.left ≫ H.hom ≫ V.ι = T.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ V.ι) (Over.w b)).trans (liftToOpen_hom_ι T h)))
  left_inv a := Over.OverMorphism.ext rfl
  right_inv b := Over.OverMorphism.ext rfl

/-- The bijection `homLiftEquiv` is compatible with precomposition by a morphism `f : T' ⟶ T`. -/
theorem homLiftEquiv_comp {V : S.Opens} {H : Over V.toScheme} {T' T : Over S} (f : T' ⟶ T)
    (a : T ⟶ (Over.map V.ι).obj H) (h' : Set.range T'.hom ⊆ V) (h : Set.range T.hom ⊆ V) :
    homLiftEquiv T' h' (f ≫ a) = liftToOpenMap f h' h ≫ homLiftEquiv T h a :=
  Over.OverMorphism.ext rfl

/-! ### Families over schemes over `V` -/

/-- `(X ×_S V) ×_V T` is the fibre product of `X` and `T` over `S`. -/
theorem isPullback_liftToOpen (X : Over S) {V : S.Opens} (T : Over S) (h : Set.range T.hom ⊆ V) :
    IsPullback (familyProjection (baseRestrict X V) (liftToOpen T h) ≫ pullback.fst X.hom V.ι)
      ((Over.pullback (liftToOpen T h).hom).obj (baseRestrict X V)).hom X.hom T.hom := by
  have := (IsPullback.of_hasPullback (pullback.snd X.hom V.ι) (liftToOpen T h).hom).paste_horiz
    (IsPullback.of_hasPullback X.hom V.ι)
  rwa [liftToOpen_hom_ι] at this

/-- The isomorphism `(X ×_S V) ×_V T ≅ X ×_S T`. -/
def ambientLiftIso (X : Over S) {V : S.Opens} (T : Over S) (h : Set.range T.hom ⊆ V) :
    ((Over.pullback (liftToOpen T h).hom).obj (baseRestrict X V)).left ≅
      ((Over.pullback T.hom).obj X).left :=
  (isPullback_liftToOpen X T h).isoPullback

/-- The isomorphism `(X ×_S V) ×_V T ≅ X ×_S T` commutes with the projections to `T`. -/
@[reassoc (attr := simp)]
theorem ambientLiftIso_hom_hom (X : Over S) {V : S.Opens} (T : Over S)
    (h : Set.range T.hom ⊆ V) :
    (ambientLiftIso X T h).hom ≫ ((Over.pullback T.hom).obj X).hom =
      ((Over.pullback (liftToOpen T h).hom).obj (baseRestrict X V)).hom :=
  (isPullback_liftToOpen X T h).isoPullback_hom_snd

/-- The isomorphism `(X ×_S V) ×_V T ≅ X ×_S T` commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem ambientLiftIso_hom_familyProjection (X : Over S) {V : S.Opens} (T : Over S)
    (h : Set.range T.hom ⊆ V) :
    (ambientLiftIso X T h).hom ≫ familyProjection X T =
      familyProjection (baseRestrict X V) (liftToOpen T h) ≫ pullback.fst X.hom V.ι :=
  (isPullback_liftToOpen X T h).isoPullback_hom_fst

/-- The isomorphisms `(X ×_S V) ×_V T ≅ X ×_S T` commute with base change. -/
theorem familyBaseChangeMap_ambientLiftIso (X : Over S) {V : S.Opens} {T' T : Over S}
    (f : T' ⟶ T) (h' : Set.range T'.hom ⊆ V) (h : Set.range T.hom ⊆ V) :
    familyBaseChangeMap (baseRestrict X V) (liftToOpenMap f h' h) ≫ (ambientLiftIso X T h).hom =
      (ambientLiftIso X T' h').hom ≫ familyBaseChangeMap X f := by
  refine pullback.hom_ext ?_ ?_
  · change _ ≫ _ ≫ familyProjection X T = _ ≫ _ ≫ familyProjection X T
    rw [ambientLiftIso_hom_familyProjection, ← Category.assoc,
      familyBaseChangeMap_comp_familyProjection, familyBaseChangeMap_comp_familyProjection,
      ambientLiftIso_hom_familyProjection]
  · change _ ≫ _ ≫ ((Over.pullback T.hom).obj X).hom = _ ≫ _ ≫ ((Over.pullback T.hom).obj X).hom
    rw [ambientLiftIso_hom_hom, (isPullback_familyBaseChangeMap X f).w,
      ambientLiftIso_hom_hom_assoc]
    exact (isPullback_familyBaseChangeMap (baseRestrict X V) (liftToOpenMap f h' h)).w

variable {X : Over S} {d : ℕ} {V : S.Opens}

/-- The bijection between the Hilbert families in `X ×_S V` and in `X` over a scheme `T` that maps
into `V`. -/
def familyLiftEquiv (T : Over S) (h : Set.range T.hom ⊆ V) :
    HilbertFamily (baseRestrict X V) (liftToOpen T h) d ≃ HilbertFamily X T d where
  toFun W := ⟨W.ideal.comap (ambientLiftIso X T h).inv,
    Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_comap _
      ⟨W.ideal.subschemeι ≫ (ambientLiftIso X T h).hom, (Iso.comp_inv_eq _).mpr rfl⟩
      ((Iso.inv_comp_eq _).mpr (ambientLiftIso_hom_hom X T h).symm) W.isFiniteLocallyFreeOfRank⟩
  invFun Z := ⟨Z.ideal.comap (ambientLiftIso X T h).hom,
    Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_comap _
      ⟨Z.ideal.subschemeι ≫ (ambientLiftIso X T h).inv, (Iso.eq_comp_inv _).mp rfl⟩
      (ambientLiftIso_hom_hom X T h)
      Z.isFiniteLocallyFreeOfRank⟩
  left_inv W := HilbertFamily.ext (by
    simp only [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id])
  right_inv Z := HilbertFamily.ext (by
    simp only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id])

/-- The ideal sheaf of `familyLiftEquiv T h W` is the inverse image of that of `W`. -/
theorem familyLiftEquiv_ideal (T : Over S) (h : Set.range T.hom ⊆ V)
    (W : HilbertFamily (baseRestrict X V) (liftToOpen T h) d) :
    (familyLiftEquiv T h W).ideal = W.ideal.comap (ambientLiftIso X T h).inv :=
  rfl

/-- The bijection `familyLiftEquiv` is compatible with base change. -/
theorem familyLiftEquiv_baseChange {T' T : Over S} (f : T' ⟶ T) (h' : Set.range T'.hom ⊆ V)
    (h : Set.range T.hom ⊆ V) (W : HilbertFamily (baseRestrict X V) (liftToOpen T h) d) :
    familyLiftEquiv T' h' (baseChange (baseRestrict X V) (liftToOpenMap f h' h) W) =
      baseChange X f (familyLiftEquiv T h W) := by
  refine HilbertFamily.ext ?_
  simp only [familyLiftEquiv_ideal, baseChange_ideal, ← Scheme.IdealSheafData.comap_comp]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, ← familyBaseChangeMap_ambientLiftIso, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **A scheme over `V` that represents the Hilbert functor of `X ×_S V` over `V` represents, as a
scheme over `S`, the subfunctor `overOpen X d V`.** -/
def overOpenRepresentableBy {H : Over V.toScheme}
    (hH : (hilbertFunctorOfRank (baseRestrict X V) d).RepresentableBy H) :
    (overOpen X d V).toFunctor.RepresentableBy ((Over.map V.ι).obj H) where
  homEquiv {T} :=
    { toFun a := ⟨familyLiftEquiv T (range_subset_of_hom a)
        (hH.homEquiv (homLiftEquiv T (range_subset_of_hom a) a)), range_subset_of_hom a⟩
      invFun Z := (homLiftEquiv T Z.2).symm (hH.homEquiv.symm ((familyLiftEquiv T Z.2).symm Z.1))
      left_inv a := by
        have h := range_subset_of_hom a
        exact (congrArg (homLiftEquiv T h).symm ((congrArg hH.homEquiv.symm
          ((familyLiftEquiv T h).symm_apply_apply _)).trans
            (hH.homEquiv.symm_apply_apply _))).trans ((homLiftEquiv T h).symm_apply_apply a)
      right_inv Z := Subtype.ext ((congrArg (familyLiftEquiv T Z.2)
        (hH.homEquiv.apply_symm_apply _)).trans ((familyLiftEquiv T Z.2).apply_symm_apply _)) }
  homEquiv_comp {T' T} f a := by
    refine Subtype.ext ?_
    have e₁ := homLiftEquiv_comp f a (range_subset_of_hom (f ≫ a)) (range_subset_of_hom a)
    have e₂ := hH.homEquiv_comp (liftToOpenMap f (range_subset_of_hom (f ≫ a))
      (range_subset_of_hom a)) (homLiftEquiv T (range_subset_of_hom a) a)
    exact (congrArg (fun b ↦ familyLiftEquiv T' (range_subset_of_hom (f ≫ a)) (hH.homEquiv b))
      e₁).trans ((congrArg (familyLiftEquiv T' (range_subset_of_hom (f ≫ a))) e₂).trans
        (familyLiftEquiv_baseChange f _ _ _))

end DCAG.Hilbert

end
