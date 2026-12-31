/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/Sheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcLocalAtTarget
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.SitesAndSheaves.CoverLifting
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence

/-!
# Limit-preserving presheaves and fppf sheafification

## Main definitions

* `AlgebraicGeometry.AffineCoversDescend`, `AlgebraicGeometry.FiniteAffineRefinements`: coverings
  of a limit of affine objects, and of an affine object, are refined by finite affine ones, for the
  limit from a stage.
* `AlgebraicGeometry.ImagesEventuallyEqual`: sections whose images agree at the limit have images
  that agree at a later stage.

## Main results

* `AlgebraicGeometry.limitPreserving_of_isLocallyBijective`: an fppf sheaf with a locally bijective
  map from a limit-preserving presheaf is limit preserving.
* `AlgebraicGeometry.affineCoversDescend_bigFppfOver`: a covering of a cofiltered limit of affine
  schemes is refined by the base change of a finite affine covering of a stage.

## References

* [Stacks Project, Tag 049O](https://stacks.math.columbia.edu/tag/049O)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w w' z z'

namespace AlgebraicGeometry

/-- Finitely many morphisms to one object of a cofiltered category have a common refinement. -/
theorem exists_cofiltered_common_refinement
    {I : Type w} [Category.{w'} I] [IsCofiltered I]
    {K : Type z} [Finite K] (i : I) (j : K → I) (f : ∀ k, j k ⟶ i) :
    ∃ (l : I) (g : l ⟶ i) (h : ∀ k, l ⟶ j k), ∀ k, h k ≫ f k = g := by
  classical
  let := Fintype.ofFinite K
  let O : Finset I := insert i (Finset.univ.image j)
  have hi : i ∈ O := Finset.mem_insert_self _ _
  have hj (k : K) : j k ∈ O := by simp [O]
  let H : Finset (Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image (fun k : K ↦ ⟨j k, i, hj k, hi, f k⟩)
  exact ⟨IsCofiltered.inf O H, IsCofiltered.infTo O H hi,
    fun k ↦ IsCofiltered.infTo O H (hj k), fun k ↦
      IsCofiltered.infTo_commutes O H (hj k) hi
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩

/-- Finitely many elements, one in each of finitely many filtered colimits, come from one stage. -/
theorem jointly_surjective_of_isColimit_finite
    {I : Type w} [Category.{w'} I] [IsFiltered I]
    {K : Type z} [Finite K] (F : K → I ⥤ Type v)
    (c : ∀ k, Cocone (F k)) (hc : ∀ k, IsColimit (c k))
    (x : ∀ k, (c k).pt) :
    ∃ (i : I) (y : ∀ k, (F k).obj i), ∀ k, (c k).ι.app i (y k) = x k := by
  classical
  let := Fintype.ofFinite K
  choose i y hy using fun k ↦ Types.jointly_surjective_of_isColimit (hc k) (x k)
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let f (k : K) : i k ⟶ j := (hj (Finset.mem_image_of_mem i (Finset.mem_univ k))).some
  exact ⟨j, fun k ↦ (F k).map (f k) (y k), fun k ↦
    (ConcreteCategory.congr_hom ((c k).w (f k)) (y k)).trans (hy k)⟩

/-- The base change of a morphism over `Y` along `f : X ⟶ Y` is a cartesian square. -/
theorem isPullback_pullback_map
    {C : Type z} [Category.{w} C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) {A B : Over Y} (g : A ⟶ B) :
    IsPullback ((Over.pullback f).map g).left
      (pullback.fst A.hom f) (pullback.fst B.hom f) g.left := by
  apply IsPullback.of_right (h₁₂ := pullback.snd B.hom f) (h₂₂ := B.hom) (v₁₃ := f)
  · simpa [Over.pullback, pullback.lift_snd, Over.w g] using
      (IsPullback.of_hasPullback A.hom f).flip
  · simp [Over.pullback]
  · exact (IsPullback.of_hasPullback B.hom f).flip

/-- The base change of a cofiltered limit cone of schemes along a morphism to a stage is a limit
cone. -/
@[no_expose]
noncomputable def isLimitMapConePullbackOverPost
    {C : Type z} [Category.{v} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    {I : Type w} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (i : I) {X : C} (f : X ⟶ D.obj i) :
    IsLimit (T.mapCone ((Over.forget X).mapCone
      ((Over.pullback f).mapCone (c.overPost i)))) := by
  letI : IsConnected (Over i) := IsCofiltered.isConnected (Over i)
  let E : Over i ⥤ C := Over.post D ⋙ Over.pullback f ⋙ Over.forget X
  let cb : Cone E := (Over.forget X).mapCone ((Over.pullback f).mapCone (c.overPost i))
  let α : E ⟶ Over.forget i ⋙ D :=
    { app := fun j ↦ pullback.fst (D.map j.hom) f
      naturality := by
        intro j k g
        dsimp [E, Over.pullback]
        exact pullback.lift_fst _ _ _ }
  let p : (Cone.postcompose α).obj cb ⟶ c.whisker (Over.forget i) :=
    { hom := pullback.fst (c.π.app i) f
      w := by
        intro j
        dsimp [cb, α, Over.pullback, Cone.overPost]
        exact (pullback.lift_fst _ _ _).symm }
  have hp (j : Over i) :
      IsPullback (cb.π.app j) p.hom (α.app j) (c.π.app j.left) :=
    isPullback_pullback_map f ((c.overPost i).π.app j)
  let q : (Cone.postcompose (Functor.whiskerRight α T)).obj (T.mapCone cb) ⟶
      (T.mapCone c).whisker (Over.forget i) :=
    { hom := T.map p.hom
      w := by intro j; simpa using congrArg T.map (p.w j) }
  exact isLimitOfIsPullbackOfIsConnected (Functor.whiskerRight α T)
    (T.mapCone cb) ((T.mapCone c).whisker (Over.forget i)) q
    (fun j ↦ (hp j).map T)
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) (T.mapCone c)).symm hc)

/-- A fibre product of affine objects over an affine object is affine. -/
theorem isAffine_obj_pullback
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsAffine (T.obj X)] [IsAffine (T.obj Y)] [IsAffine (T.obj Z)] :
    IsAffine (T.obj (pullback f g)) :=
  .of_isIso (PreservesPullback.iso T f g).hom

/-- A limit-preserving presheaf sends the base change of a limit cone along a morphism from an
affine object to a colimit. -/
theorem isColimit_pullback_overPost_of_limitPreserving
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (F : Cᵒᵖ ⥤ Type v)
    (hF : LimitPreserving.{u, v, w, w', z} T F)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (i : I) {X : C} (f : X ⟶ D.obj i) (hX : IsAffine (T.obj X)) :
    Nonempty (IsColimit (F.mapCocone
      ((Over.forget X).mapCone ((Over.pullback f).mapCone (c.overPost i))).op)) := by
  exact hF (Over i) (Over.post D ⋙ Over.pullback f ⋙ Over.forget X)
    ((Over.forget X).mapCone ((Over.pullback f).mapCone (c.overPost i)))
    (isLimitMapConePullbackOverPost T D c hc i f)
    (fun j ↦ isAffine_obj_pullback T (D.map j.hom) f)
    (isAffine_obj_pullback T (show c.pt ⟶ D.obj i from c.π.app i) f)

/-- Finitely many sections of a limit-preserving presheaf over base changes of the limit come from
one stage. -/
theorem exists_sections_pullback_of_limitPreserving
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (F : Cᵒᵖ ⥤ Type v)
    (hF : LimitPreserving.{u, v, w, w', z} T F)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (i : I) {K : Type*} [Finite K] (X : K → C)
    (f : ∀ k, X k ⟶ D.obj i) (hX : ∀ k, IsAffine (T.obj (X k)))
    (x : ∀ k, F.obj (Opposite.op (pullback (c.π.app i) (f k)))) :
    ∃ (j : Over i) (y : ∀ k, F.obj (Opposite.op (pullback (D.map j.hom) (f k)))),
      ∀ k, F.map (((Over.pullback (f k)).map ((c.overPost i).π.app j)).left.op)
        (y k) = x k := by
  let H (k : K) := (Over.post D ⋙ Over.pullback (f k) ⋙ Over.forget (X k)).op ⋙ F
  let cc (k : K) : Cocone (H k) := F.mapCocone
    ((Over.forget (X k)).mapCone ((Over.pullback (f k)).mapCone (c.overPost i))).op
  have hcc (k : K) : Nonempty (IsColimit (cc k)) :=
    isColimit_pullback_overPost_of_limitPreserving T F hF D c hc hD hC i (f k) (hX k)
  obtain ⟨j, y, hy⟩ := jointly_surjective_of_isColimit_finite H cc
    (fun k ↦ (hcc k).some) x
  exact ⟨j.unop, y, hy⟩

/-- A covering of an affine object of the big fppf site over `S` is refined by a standard fppf
covering. -/
private theorem exists_standard_refinement_over
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj X)]
    (U : (BigFppfOver.topology B S hS).Cover X) :
    ∃ (V : PreZeroHypercover.{u + 1} X.left),
      B.IsCovering ⟨X.left, V⟩ ∧
      IsStandardFppfCovering
        (fun i ↦ B.inclusion.obj (V.X i))
        (fun i ↦ B.inclusion.map (V.f i)) ∧
    ∀ i : V.I₀,
        U (Over.homMk (V.f i) : Over.mk (V.f i ≫ X.hom) ⟶ X) := by
  have : IsAffine (B.inclusion.obj X.left) := by
    change IsAffine ((BigFppfOver.toScheme B S hS).obj X)
    infer_instance
  have hU : (Sieve.overEquiv X) U.1 ∈ B.topology X.left :=
    (CategoryTheory.GrothendieckTopology.mem_over_iff _ U.1).mp U.2
  obtain ⟨V, hV, hVstd, hVU⟩ :=
    exists_standardFppf_refinement B hU
  exact ⟨V, hV, hVstd, fun i ↦ (Sieve.overEquiv_iff U.1 (V.f i)).mp (hVU _ _ ⟨i⟩)⟩

/-- A covering of a cofiltered limit of affine objects is refined by the base change of a standard
fppf covering of a stage. -/
private theorem exists_descended_standard_refinement_over
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type w} [Category.{w'} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ BigFppfOver B S hS)
    (c : Cone D)
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c))
    (hDi : ∀ i, IsAffine
      ((BigFppfOver.toScheme B S hS).obj (D.obj i)))
    (hC : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt))
    (U : (BigFppfOver.topology B S hS).Cover c.pt) :
    ∃ (Q : PreZeroHypercover.{u + 1} c.pt.left)
      (i : I) (Uᵢ : Q.I₀ → Scheme.{u}) (fᵢ : ∀ j, Uᵢ j ⟶
        (BigFppfOver.toScheme B S hS).obj (D.obj i)),
      IsStandardFppfCovering Uᵢ fᵢ ∧
      B.IsCovering ⟨c.pt.left, Q⟩ ∧
      (∀ j : Q.I₀,
        Nonempty ((Over.pullback
          ((BigFppfOver.toScheme B S hS).map (c.π.app i))).obj
            (Over.mk (fᵢ j)) ≅
          Over.mk (B.inclusion.map (Q.f j)))) ∧
      (∀ j : Q.I₀,
        U (Over.homMk (Q.f j) :
          Over.mk (Q.f j ≫ c.pt.hom) ⟶ c.pt)) := by
  obtain ⟨Q, hQ, hQstd, hQU⟩ := exists_standard_refinement_over B S hS c.pt U
  have : Finite Q.I₀ := hQstd.finite_index
  let e : I ≌ SmallModel.{u} I := equivSmallModel I
  have : IsCofiltered (SmallModel.{u} I) := IsCofiltered.of_equivalence e
  let Ds := e.inverse ⋙ D ⋙ BigFppfOver.toScheme B S hS
  let cs := ((BigFppfOver.toScheme B S hS).mapCone c).whisker e.inverse
  have hcs : IsLimit cs := hc.whiskerEquivalence e.symm
  have : IsAffine cs.pt := hC
  have : ∀ i, IsAffine (Ds.obj i) := fun i ↦ hDi (e.inverse.obj i)
  obtain ⟨i, Uᵢ, fᵢ, hUᵢ, hiso⟩ :=
    exists_standardFppfCovering_of_isLimit
      Ds cs hcs (fun j ↦ B.inclusion.obj (Q.X j))
      (fun j ↦ B.inclusion.map (Q.f j)) hQstd
  exact ⟨Q, e.inverse.obj i, Uᵢ, fᵢ, hUᵢ, hQ, hiso, hQU⟩

/-- A family over `S` whose underlying family is a covering generates a covering sieve. -/
private theorem sieve₀_mem_topology_of_isCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : BigFppfOver B S hS} (E : PreZeroHypercover.{u + 1} X)
    (hE : B.IsCovering ⟨X.left, E.map (Over.forget (B.obj hS))⟩) :
    E.sieve₀ ∈ BigFppfOver.topology B S hS X := by
  rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨E.map (Over.forget (B.obj hS)), rfl, hE⟩

/-- A covering of an affine object of the big fppf site over `S` is refined by a finite affine
covering. -/
private theorem exists_finite_isAffine_refinement
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : BigFppfOver B S hS)
    (hX : IsAffine ((BigFppfOver.toScheme B S hS).obj X))
    (R : (BigFppfOver.topology B S hS).Cover X) :
    ∃ E : PreZeroHypercover.{u + 1} X, Finite E.I₀ ∧
      (∀ k, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.X k))) ∧
      E.sieve₀ ∈ BigFppfOver.topology B S hS X ∧ ∀ k, R (E.f k) := by
  obtain ⟨Q, hQ, hstd, hQR⟩ := exists_standard_refinement_over B S hS X R
  let E : PreZeroHypercover X :=
    ⟨Q.I₀, fun k ↦ Over.mk (Q.f k ≫ X.hom), fun k ↦ Over.homMk (Q.f k)⟩
  exact ⟨E, hstd.finite_index, hstd.affine_source,
    sieve₀_mem_topology_of_isCovering B S hS E hQ, hQR⟩

/-- If the base change of `e : E ⟶ Y` along `q : X ⟶ Y` is, on schemes, `g : V ⟶ X`, then the first
projection of the fibre product of `q` and `e` in the site factors through `g`. -/
private theorem exists_comp_eq_pullback_fst
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y E : BigFppfOver B S hS} (q : X ⟶ Y) (e : E ⟶ Y) {V : B.Schemes} (g : V ⟶ X.left)
    (i : (Over.pullback ((BigFppfOver.toScheme B S hS).map q)).obj
      (Over.mk ((BigFppfOver.toScheme B S hS).map e)) ≅ Over.mk (B.inclusion.map g)) :
    ∃ a : pullback q e ⟶ Over.mk (g ≫ X.hom),
      a ≫ (Over.homMk g : Over.mk (g ≫ X.hom) ⟶ X) = pullback.fst q e := by
  let T := BigFppfOver.toScheme B S hS
  let h : T.obj (pullback q e) ⟶ B.inclusion.obj V :=
    (PreservesPullback.iso T q e).hom ≫ (pullbackSymmetry _ _).hom ≫ i.hom.left
  have hh : h ≫ B.inclusion.map g = T.map (pullback.fst q e) := by
    have hi : i.hom.left ≫ B.inclusion.map g = pullback.snd (T.map e) (T.map q) := Over.w i.hom
    simp only [h, Category.assoc, hi, pullbackSymmetry_hom_comp_snd]
    exact pullbackComparison_comp_fst T _ _
  let a : (pullback q e).left ⟶ V := B.inclusion.preimage h
  have ha : a ≫ g = (pullback.fst q e).left := B.inclusion.map_injective (by
    rw [B.inclusion.map_comp, B.inclusion.map_preimage]
    exact hh)
  exact ⟨Over.homMk a ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ X.hom) ha).trans (Over.w (pullback.fst q e)))), Over.OverMorphism.ext ha⟩

/-- A standard fppf covering of the underlying scheme of `X`, with at most as many members as the
bound of the site, is the image of a family over `S` that generates a covering sieve. -/
private theorem exists_preZeroHypercover_of_isStandardFppfCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : BigFppfOver B S hS)
    {K : Type (u + 1)} (hK : Cardinal.mk K ≤ B.coveringBound) {U : K → Scheme.{u}}
    {f : ∀ k, U k ⟶ (BigFppfOver.toScheme B S hS).obj X} (h : IsStandardFppfCovering U f) :
    ∃ (E : K → BigFppfOver B S hS) (e : ∀ k, E k ⟶ X)
      (hE : ∀ k, (BigFppfOver.toScheme B S hS).obj (E k) = U k),
      (∀ k, (BigFppfOver.toScheme B S hS).map (e k) = eqToHom (hE k) ≫ f k) ∧
      (PreZeroHypercover.mk K E e).sieve₀ ∈ BigFppfOver.topology B S hS X := by
  have hU (k : K) : B.Contains (U k) := by
    have : LocallyOfFinitePresentation (f k) := (h.finite_presentation k).1
    have : QuasiCompact (f k) := (h.finite_presentation k).2.1
    exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (f k) X.left.property
  let fB (k : K) : B.obj (hU k) ⟶ X.left := B.inclusion.preimage (f k)
  have hfB (k) : B.inclusion.map (fB k) = f k := B.inclusion.map_preimage _
  let E : PreZeroHypercover.{u + 1} X :=
    ⟨K, fun k ↦ Over.mk (fB k ≫ X.hom), fun k ↦ Over.homMk (fB k)⟩
  refine ⟨E.X, E.f, fun _ ↦ rfl, fun k ↦ (hfB k).trans (Category.id_comp _).symm,
    sieve₀_mem_topology_of_isCovering B S hS E ⟨?_, hK⟩⟩
  change (E.map (Over.forget (B.obj hS))).presieve₀ ∈
    Scheme.fppfPrecoverage.comap B.inclusion X.left
  rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
  apply (Scheme.presieve₀_mem_precoverage_iff _).2
  change (∀ x, ∃ k y, B.inclusion.map (fB k) y = x) ∧
    ∀ k, Flat (B.inclusion.map (fB k)) ∧ LocallyOfFinitePresentation (B.inclusion.map (fB k))
  simp only [hfB]
  exact ⟨fun x ↦ Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp h.jointly_surjective x),
    fun k ↦ ⟨h.flat k, (h.finite_presentation k).1⟩⟩

/-- A covering of a cofiltered limit of affine objects is refined by the base change of a finite
affine covering of a stage. -/
private theorem exists_finite_isAffine_cover_stage
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type w} [Category.{w'} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ BigFppfOver B S hS) (c : Cone D)
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c))
    (hD : ∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (D.obj i)))
    (hC : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt))
    (R : (BigFppfOver.topology B S hS).Cover c.pt) :
    ∃ (i : I) (E : PreZeroHypercover.{u + 1} (D.obj i)), Finite E.I₀ ∧
      (∀ k, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.X k))) ∧
      E.sieve₀ ∈ BigFppfOver.topology B S hS (D.obj i) ∧
      ∀ k, R (pullback.fst (c.π.app i) (E.f k)) := by
  obtain ⟨Q, i, U, f, hstd, hQ, he, hQR⟩ :=
    exists_descended_standard_refinement_over B S hS D c hc hD hC R
  obtain ⟨E, e, hE, hef, hmem⟩ :=
    exists_preZeroHypercover_of_isStandardFppfCovering B S hS (D.obj i) hQ.2 hstd
  obtain rfl : (fun k ↦ (BigFppfOver.toScheme B S hS).obj (E k)) = U := funext hE
  obtain rfl : (fun k ↦ (BigFppfOver.toScheme B S hS).map (e k)) = f :=
    funext fun k ↦ (hef k).trans (Category.id_comp _)
  refine ⟨i, ⟨Q.I₀, E, e⟩, hstd.finite_index, hstd.affine_source, hmem, fun k ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_comp_eq_pullback_fst B S hS (c.π.app i) (e k) (Q.f k) (he k).some
  simpa only [ha] using R.1.downward_closed (hQR k) a

/-- The base change of a family generating a covering sieve again generates one. -/
theorem pullback_cover_mem
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (J : GrothendieckTopology C) {X Y : C} (E : PreZeroHypercover X)
    (hE : E.sieve₀ ∈ J X) (f : Y ⟶ X) : (E.pullback₁ f).sieve₀ ∈ J Y := by
  apply J.superset_covering _ (J.pullback_stable f hE)
  rintro Z g ⟨W, a, _, ⟨k⟩, ha⟩
  exact ⟨_, pullback.lift g a ha.symm, _, ⟨k⟩, pullback.lift_fst _ _ _⟩

/-- Two sections of a sheaf that agree on every member of a covering family are equal. -/
theorem sheaf_eq_of_cover
    {C : Type z} [Category.{z'} C] (J : GrothendieckTopology C)
    (G : Cᵒᵖ ⥤ Type v) (hG : Presieve.IsSheaf J G)
    {X : C} (E : PreZeroHypercover X) (hE : E.sieve₀ ∈ J X)
    {x y : G.obj (Opposite.op X)}
    (hxy : ∀ k, G.map (E.f k).op x = G.map (E.f k).op y) : x = y :=
  ((Presieve.isSheafFor_iff_generate _).mpr (hG _ hE)).isSeparatedFor.ext fun _ _ ⟨k⟩ ↦ hxy k

/-- For each cofiltered system of affine objects, two sections at a stage whose images under `η`
agree at the limit have images that agree at a later stage. -/
abbrev ImagesEventuallyEqual
    {C : Type z} [Category.{z'} C] (T : C ⥤ Scheme.{u})
    {F G : Cᵒᵖ ⥤ Type v} (η : F ⟶ G) : Prop :=
  ∀ (I : Type (max w w')) [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D), IsLimit (T.mapCone c) →
    (∀ i, IsAffine (T.obj (D.obj i))) → IsAffine (T.obj c.pt) →
    ∀ (i : I) (x y : F.obj (Opposite.op (D.obj i))),
      G.map (c.π.app i).op (η.app _ x) = G.map (c.π.app i).op (η.app _ y) →
      ∃ (j : I) (f : j ⟶ i), G.map (D.map f).op (η.app _ x) =
        G.map (D.map f).op (η.app _ y)

/-- Each covering of a cofiltered limit of affine objects is refined by the base change of a finite
affine covering of a stage. -/
abbrev AffineCoversDescend
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) (J : GrothendieckTopology C) : Prop :=
  ∀ (I : Type (max w w')) [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D), IsLimit (T.mapCone c) →
    (∀ i, IsAffine (T.obj (D.obj i))) → IsAffine (T.obj c.pt) →
    ∀ R : J.Cover c.pt, ∃ (i : I) (E : PreZeroHypercover.{z} (D.obj i)),
      Finite E.I₀ ∧ (∀ k, IsAffine (T.obj (E.X k))) ∧ E.sieve₀ ∈ J (D.obj i) ∧
      ∀ k, R (pullback.fst (c.π.app i) (E.f k))

/-- Two sections that agree after base change along `g'` agree after base change along each `g`
that factors through `g'`. -/
private theorem pullback_snd_eq_of_factor
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (G : Cᵒᵖ ⥤ Type v) {A B B' X : C} (f : X ⟶ A) (g : B ⟶ A) (g' : B' ⟶ A) (a : B ⟶ B')
    (hag : a ≫ g' = g) {x y : G.obj (Opposite.op X)}
    (h : G.map (pullback.snd g' f).op x = G.map (pullback.snd g' f).op y) :
    G.map (pullback.snd g f).op x = G.map (pullback.snd g f).op y := by
  subst hag
  have := congrArg (G.map (pullback.map (a ≫ g') f g' f a (𝟙 _) (𝟙 _) (by simp) (by simp)).op) h
  simpa only [← Functor.map_comp_apply, ← op_comp, pullback.lift_snd, Category.comp_id] using this

/-- Two sections over an affine `X` over a stage whose images agree over the base change of the
limit have images that agree over the base change of a later stage. -/
theorem ImagesEventuallyEqual.exists_map_pullback_snd_eq
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    {T : C ⥤ Scheme.{u}} [PreservesLimitsOfShape WalkingCospan T]
    {F G : Cᵒᵖ ⥤ Type v} {η : F ⟶ G}
    (hη : ImagesEventuallyEqual.{u, v, w, w'} T η)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (i : I) {X : C} (f : X ⟶ D.obj i) (hX : IsAffine (T.obj X))
    (x y : F.obj (Opposite.op X))
    (hxy : G.map (pullback.snd (c.π.app i) f).op (η.app _ x) =
      G.map (pullback.snd (c.π.app i) f).op (η.app _ y)) :
    ∃ j : Over i, G.map (pullback.snd (D.map j.hom) f).op (η.app _ x) =
      G.map (pullback.snd (D.map j.hom) f).op (η.app _ y) := by
  let E := Over.post D ⋙ Over.pullback f ⋙ Over.forget X
  let cb := (Over.forget X).mapCone ((Over.pullback f).mapCone (c.overPost i))
  let j₀ : Over i := Over.mk (𝟙 i)
  let a := pullback.snd (D.map j₀.hom) f
  obtain ⟨j, e, he⟩ := hη (Over i) E cb
    (isLimitMapConePullbackOverPost T D c hc i f)
    (fun j ↦ isAffine_obj_pullback T (D.map j.hom) f)
    (isAffine_obj_pullback T (show c.pt ⟶ D.obj i from c.π.app i) f) j₀
    (F.map a.op x) (F.map a.op y) (by
      let b : pullback (c.π.app i) f ⟶ pullback (D.map j₀.hom) f :=
        ((Over.pullback f).map ((c.overPost i).π.app j₀)).left
      change G.map b.op (η.app _ (F.map a.op x)) = G.map b.op (η.app _ (F.map a.op y))
      rw [η.naturality_apply a.op, η.naturality_apply a.op]
      simp only [← Functor.map_comp_apply, ← op_comp]
      have hh : b ≫ a = pullback.snd (c.π.app i) f := pullback.lift_snd _ _ _
      rwa [hh])
  refine ⟨j, ?_⟩
  let b : pullback (D.map j.hom) f ⟶ pullback (D.map j₀.hom) f :=
    ((Over.pullback f).map ((Over.post D).map e)).left
  change G.map b.op (η.app _ (F.map a.op x)) = G.map b.op (η.app _ (F.map a.op y)) at he
  rw [η.naturality_apply a.op, η.naturality_apply a.op] at he
  simp only [← Functor.map_comp_apply, ← op_comp] at he
  have hh : b ≫ a = pullback.snd (D.map j.hom) f := pullback.lift_snd _ _ _
  rwa [hh] at he

/-- Two sections of a limit-preserving presheaf over an affine `X` over a stage that agree over the
base change of the limit agree over the base change of a later stage. -/
theorem eventually_eq_pullback_sections
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (F : Cᵒᵖ ⥤ Type v)
    (hF : LimitPreserving.{u, v, w, w', z} T F)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (i : I) {X : C} (f : X ⟶ D.obj i) (hX : IsAffine (T.obj X))
    (x y : F.obj (Opposite.op X))
    (hxy : F.map (pullback.snd (c.π.app i) f).op x =
      F.map (pullback.snd (c.π.app i) f).op y) :
    ∃ j : Over i, F.map (pullback.snd (D.map j.hom) f).op x =
      F.map (pullback.snd (D.map j.hom) f).op y :=
  ImagesEventuallyEqual.exists_map_pullback_snd_eq (T := T) (η := 𝟙 F)
    (fun _ _ _ D c hc hD hC i x y hxy ↦
      eventually_eq_of_limitPreserving T F hF D c hc hD hC i x y hxy)
    D c hc hD hC i f hX x y hxy

/-- Let `x` and `y` be sections over a stage `D i` that agree on the base change of the limit to
`X`, for a morphism from an affine `X` to a later stage. Then they agree on the base change of a
stage to `X`. -/
theorem eventually_eq_restrict_of_eq
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (F : Cᵒᵖ ⥤ Type v) (hF : LimitPreserving.{u, v, w, w', z} T F)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    {i : I} (j : Over i) {X : C} (f : X ⟶ D.obj j.left) (hX : IsAffine (T.obj X))
    (x y : F.obj (Opposite.op (D.obj i)))
    (h : F.map (pullback.fst (c.π.app j.left) f).op (F.map (c.π.app i).op x) =
      F.map (pullback.fst (c.π.app j.left) f).op (F.map (c.π.app i).op y)) :
    ∃ l : Over j.left,
      F.map (pullback.snd (D.map l.hom) f).op (F.map f.op (F.map (D.map j.hom).op x)) =
        F.map (pullback.snd (D.map l.hom) f).op (F.map f.op (F.map (D.map j.hom).op y)) := by
  apply eventually_eq_pullback_sections T F hF D c hc hD hC j.left f hX
  have hh : pullback.snd (c.π.app j.left) f ≫ f ≫ D.map j.hom =
      pullback.fst (c.π.app j.left) f ≫ c.π.app i := by
    rw [← pullback.condition_assoc, c.w j.hom]
  simpa only [← Functor.map_comp_apply, ← op_comp, Category.assoc, hh] using h

/-- A locally injective transformation from a limit-preserving presheaf to a sheaf has eventually
equal images. -/
theorem imagesEventuallyEqual_of_isLocallyInjective
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (J : GrothendieckTopology C)
    (hdesc : AffineCoversDescend.{u, w, w'} T J)
    {F G : Cᵒᵖ ⥤ Type v} (η : F ⟶ G)
    [Presheaf.IsLocallyInjective J η] (hG : Presieve.IsSheaf J G)
    (hF : LimitPreserving.{u, v, w, w', z} T F) :
    ImagesEventuallyEqual.{u, v, w, w'} T η := by
  intro I _ _ D c hc hD hC i x y hxy
  have heq : η.app _ (F.map (c.π.app i).op x) = η.app _ (F.map (c.π.app i).op y) := by
    simpa only [← NatTrans.naturality_apply] using hxy
  let R : J.Cover c.pt := ⟨_, Presheaf.equalizerSieve_mem J η _ _ heq⟩
  obtain ⟨j, E, hfin, haff, hE, hER⟩ := hdesc (Over i) (Over.forget i ⋙ D)
    (c.whisker (Over.forget i))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) (T.mapCone c)).symm hc)
    (fun j ↦ hD j.left) hC R
  have hk (k : E.I₀) := eventually_eq_restrict_of_eq T F hF D c hc hD hC j (E.f k) (haff k) x y
    (hER k)
  choose l hl using hk
  obtain ⟨m, g, a, ha⟩ := exists_cofiltered_common_refinement j.left (fun k ↦ (l k).left)
    (fun k ↦ (l k).hom)
  refine ⟨m, g ≫ j.hom, ?_⟩
  apply sheaf_eq_of_cover J G hG (E.pullback₁ (D.map g)) (pullback_cover_mem J E hE _)
  intro k
  change E.I₀ at k
  have h'' := congrArg (η.app _) (pullback_snd_eq_of_factor F (E.f k) (D.map g)
    (D.map (l k).hom) (D.map (a k)) (by rw [← D.map_comp, ha k]) (hl k))
  change G.map (pullback.fst (D.map g) (E.f k)).op
    (G.map (D.map (g ≫ j.hom)).op (η.app _ x)) =
    G.map (pullback.fst (D.map g) (E.f k)).op
      (G.map (D.map (g ≫ j.hom)).op (η.app _ y))
  have hh : pullback.snd (D.map g) (E.f k) ≫ E.f k ≫ D.map j.hom =
      pullback.fst (D.map g) (E.f k) ≫ D.map (g ≫ j.hom) := by
    rw [← pullback.condition_assoc, D.map_comp]
  simpa only [NatTrans.naturality_apply, ← Functor.map_comp_apply,
    ← op_comp, Category.assoc, hh] using h''

/-- Each covering of an affine object is refined by a finite affine covering. -/
abbrev FiniteAffineRefinements
    {C : Type z} [Category.{z'} C]
    (T : C ⥤ Scheme.{u}) (J : GrothendieckTopology C) : Prop :=
  ∀ (X : C), IsAffine (T.obj X) → ∀ R : J.Cover X,
    ∃ E : PreZeroHypercover.{z} X, Finite E.I₀ ∧
      (∀ k, IsAffine (T.obj (E.X k))) ∧ E.sieve₀ ∈ J X ∧ ∀ k, R (E.f k)

/-- Finitely many pairs of sections over affine objects over a stage, whose images agree over the
base changes of the limit, have images that agree over the base changes of one later stage. -/
theorem ImagesEventuallyEqual.exists_map_pullback_snd_eq_of_finite
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    {T : C ⥤ Scheme.{u}} [PreservesLimitsOfShape WalkingCospan T]
    {F G : Cᵒᵖ ⥤ Type v} {η : F ⟶ G}
    (hη : ImagesEventuallyEqual.{u, v, w, w'} T η)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (i : I) {K : Type*} [Finite K] (X : K → C)
    (f : ∀ k, X k ⟶ D.obj i) (hX : ∀ k, IsAffine (T.obj (X k)))
    (x y : ∀ k, F.obj (Opposite.op (X k)))
    (hxy : ∀ k, G.map (pullback.snd (c.π.app i) (f k)).op (η.app _ (x k)) =
      G.map (pullback.snd (c.π.app i) (f k)).op (η.app _ (y k))) :
    ∃ j : Over i, ∀ k, G.map (pullback.snd (D.map j.hom) (f k)).op (η.app _ (x k)) =
      G.map (pullback.snd (D.map j.hom) (f k)).op (η.app _ (y k)) := by
  choose j hj using fun k ↦ ImagesEventuallyEqual.exists_map_pullback_snd_eq hη
    D c hc hD hC i (f k) (hX k) (x k) (y k) (hxy k)
  obtain ⟨m, g, a, ha⟩ := exists_cofiltered_common_refinement i (fun k ↦ (j k).left)
    (fun k ↦ (j k).hom)
  exact ⟨Over.mk g, fun k ↦ pullback_snd_eq_of_factor G (f k) (D.map g) (D.map (j k).hom)
    (D.map (a k)) (by rw [← D.map_comp, ha k]) (hj k)⟩

/-- If a locally surjective transformation to a sheaf has eventually equal images, then so has the
identity of the sheaf. -/
theorem imagesEventuallyEqual_id_of_isLocallySurjective
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (J : GrothendieckTopology C) (hfin : FiniteAffineRefinements T J)
    {F G : Cᵒᵖ ⥤ Type v} (η : F ⟶ G)
    [Presheaf.IsLocallySurjective J η] (hG : Presieve.IsSheaf J G)
    (hη : ImagesEventuallyEqual.{u, v, w, w'} T η) :
    ImagesEventuallyEqual.{u, v, w, w'} T (𝟙 G) := by
  intro I _ _ D c hc hD hC i x y hxy
  change G.map (c.π.app i).op x = G.map (c.π.app i).op y at hxy
  let R : J.Cover (D.obj i) := ⟨Presheaf.imageSieve η x ⊓ Presheaf.imageSieve η y,
    J.intersection_covering (Presheaf.imageSieve_mem J η x)
      (Presheaf.imageSieve_mem J η y)⟩
  obtain ⟨E, hEfin, hEaff, hE, hER⟩ := hfin (D.obj i) (hD i) R
  choose a ha using fun k ↦ (hER k).1
  choose b hb using fun k ↦ (hER k).2
  obtain ⟨j, hj⟩ := ImagesEventuallyEqual.exists_map_pullback_snd_eq_of_finite hη
    D c hc hD hC i E.X E.f hEaff a b (fun k ↦ by
      rw [ha k, hb k]
      simpa only [← Functor.map_comp_apply, ← op_comp, ← pullback.condition]
        using congrArg (G.map (pullback.fst (c.π.app i) (E.f k)).op) hxy)
  refine ⟨j.left, j.hom, ?_⟩
  change G.map (D.map j.hom).op x = G.map (D.map j.hom).op y
  apply sheaf_eq_of_cover J G hG (E.pullback₁ (D.map j.hom)) (pullback_cover_mem J E hE _)
  intro k
  change E.I₀ at k
  change G.map (pullback.fst (D.map j.hom) (E.f k)).op
    (G.map (D.map j.hom).op x) = G.map (pullback.fst (D.map j.hom) (E.f k)).op
    (G.map (D.map j.hom).op y)
  have h := hj k
  rw [ha k, hb k] at h
  simpa only [← Functor.map_comp_apply, ← op_comp, ← pullback.condition,
    PreZeroHypercover.pullback₁_f] using h

/-- Two sections that agree on the vertex of a cartesian square agree on the fibre product. -/
theorem pullback_restriction_eq_of_isPullback
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (G : Cᵒᵖ ⥤ Type v) {A B X Y : C}
    {a : A ⟶ X} {b : A ⟶ B} {f : X ⟶ Y} {g : B ⟶ Y}
    (h : IsPullback a b f g) (x : G.obj (Opposite.op X)) (y : G.obj (Opposite.op B))
    (hxy : G.map a.op x = G.map b.op y) :
    G.map (pullback.fst f g).op x = G.map (pullback.snd f g).op y := by
  apply ((isIso_iff_bijective (G.map h.isoPullback.hom.op)).mp inferInstance).1
  simpa only [← Functor.map_comp_apply, ← op_comp,
    h.isoPullback_hom_fst, h.isoPullback_hom_snd] using hxy

/-- Two sections that agree on a fibre product agree along each commutative square over it. -/
theorem restrict_eq_of_pullback_eq
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (G : Cᵒᵖ ⥤ Type v) {A X Y Z : C} {f : A ⟶ Y} {g : X ⟶ Y}
    {x : G.obj (Opposite.op A)} {y : G.obj (Opposite.op X)}
    (h : G.map (pullback.fst f g).op x = G.map (pullback.snd f g).op y)
    (p : Z ⟶ A) (q : Z ⟶ X) (hpq : p ≫ f = q ≫ g) :
    G.map p.op x = G.map q.op y := by
  have hh := congrArg (G.map (pullback.lift p q hpq).op) h
  simpa only [← Functor.map_comp_apply, ← op_comp, pullback.lift_fst, pullback.lift_snd] using hh

/-- Sections over a family that agree with one section `x` over the base change along `f` agree on
the overlaps, after base change along `f`. -/
theorem overlap_eq_of_pullback_amalgamation
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (G : Cᵒᵖ ⥤ Type v) {A X : C} (f : A ⟶ X) (E : PreZeroHypercover X)
    (x : G.obj (Opposite.op A)) (y : ∀ k, G.obj (Opposite.op (E.X k)))
    (h : ∀ k, G.map (pullback.fst f (E.f k)).op x =
      G.map (pullback.snd f (E.f k)).op (y k)) (k l : E.I₀) :
    G.map (pullback.snd f (pullback.fst (E.f k) (E.f l) ≫ E.f k)).op
        (G.map (pullback.fst (E.f k) (E.f l)).op (y k)) =
      G.map (pullback.snd f (pullback.fst (E.f k) (E.f l) ≫ E.f k)).op
        (G.map (pullback.snd (E.f k) (E.f l)).op (y l)) := by
  let p := pullback.fst f (pullback.fst (E.f k) (E.f l) ≫ E.f k)
  let q := pullback.snd f (pullback.fst (E.f k) (E.f l) ≫ E.f k)
  have hk := restrict_eq_of_pullback_eq G (h k) p
    (q ≫ pullback.fst (E.f k) (E.f l)) (by
      dsimp [p, q]
      rw [Category.assoc]
      exact pullback.condition)
  have hl := restrict_eq_of_pullback_eq G (h l) p
    (q ≫ pullback.snd (E.f k) (E.f l)) (by
      dsimp [p, q]
      rw [Category.assoc, ← pullback.condition]
      exact pullback.condition)
  simpa only [op_comp, G.map_comp_apply] using hk.symm.trans hl

/-- Sections over a family that agree on the overlaps after base change along `f` are a compatible
family over the base change of the family. -/
theorem pullback_family_compatible
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (G : Cᵒᵖ ⥤ Type v) {A X : C} (f : A ⟶ X) (E : PreZeroHypercover X)
    (y : ∀ k, G.obj (Opposite.op (E.X k)))
    (h : ∀ k l,
      G.map (pullback.snd f (pullback.fst (E.f k) (E.f l) ≫ E.f k)).op
          (G.map (pullback.fst (E.f k) (E.f l)).op (y k)) =
        G.map (pullback.snd f (pullback.fst (E.f k) (E.f l) ≫ E.f k)).op
          (G.map (pullback.snd (E.f k) (E.f l)).op (y l))) :
    Presieve.Arrows.PullbackCompatible G (E.pullback₁ f).f
      (fun k ↦ G.map (pullback.snd f (E.f k)).op (y k)) := by
  intro k l
  change E.I₀ at k l
  let a := pullback.fst (pullback.fst f (E.f k)) (pullback.fst f (E.f l))
  let b := pullback.snd (pullback.fst f (E.f k)) (pullback.fst f (E.f l))
  have hab : (a ≫ pullback.snd f (E.f k)) ≫ E.f k =
      (b ≫ pullback.snd f (E.f l)) ≫ E.f l := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition]
    exact pullback.condition_assoc _
  let q := pullback.lift (a ≫ pullback.snd f (E.f k)) (b ≫ pullback.snd f (E.f l)) hab
  let p := a ≫ pullback.fst f (E.f k)
  have hpq : p ≫ f = q ≫ (pullback.fst (E.f k) (E.f l) ≫ E.f k) := by
    dsimp [p, q]
    rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]
  have hh := congrArg (G.map (pullback.lift p q hpq).op) (h k l)
  change G.map a.op (G.map (pullback.snd f (E.f k)).op (y k)) =
    G.map b.op (G.map (pullback.snd f (E.f l)).op (y l))
  simpa only [← Functor.map_comp_apply, ← op_comp, pullback.lift_snd_assoc,
    q, pullback.lift_fst, pullback.lift_snd] using hh

/-- A section of the sheaf over a cofiltered limit of affine objects comes, locally, from sections
over a finite affine covering of a stage. -/
theorem exists_local_sections_at_stage
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (J : GrothendieckTopology C) (hdesc : AffineCoversDescend.{u, w, w'} T J)
    {F G : Cᵒᵖ ⥤ Type v} (η : F ⟶ G) [Presheaf.IsLocallySurjective J η]
    (hF : LimitPreserving.{u, v, w, w', z} T F)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (x : G.obj (Opposite.op c.pt)) :
    ∃ (i : I) (E : PreZeroHypercover.{z} (D.obj i)) (z : ∀ k, G.obj (Opposite.op (E.X k))),
      Finite E.I₀ ∧ (∀ k, IsAffine (T.obj (E.X k))) ∧ E.sieve₀ ∈ J (D.obj i) ∧
      ∀ k, G.map (pullback.fst (c.π.app i) (E.f k)).op x =
        G.map (pullback.snd (c.π.app i) (E.f k)).op (z k) := by
  obtain ⟨i, E, hEfin, hEaff, hE, hER⟩ := hdesc I D c hc hD hC
    ⟨Presheaf.imageSieve η x, Presheaf.imageSieve_mem J η x⟩
  choose a ha using hER
  obtain ⟨j, y, hy⟩ := exists_sections_pullback_of_limitPreserving
    T F hF D c hc hD hC i E.X E.f hEaff a
  refine ⟨j.left, E.pullback₁ (D.map j.hom), fun k ↦ η.app _ (y k), hEfin, fun k ↦ ?_,
    pullback_cover_mem J E hE _, fun k ↦ ?_⟩
  · have := hEaff k
    exact isAffine_obj_pullback T (D.map j.hom) (E.f k)
  · change E.I₀ at k
    let b : pullback (c.π.app i) (E.f k) ⟶ pullback (D.map j.hom) (E.f k) :=
      ((Over.pullback (E.f k)).map ((c.overPost i).π.app j)).left
    have hh : G.map (pullback.fst (c.π.app i) (E.f k)).op x = G.map b.op (η.app _ (y k)) :=
      (ha k).symm.trans ((congrArg (η.app _) (hy k).symm).trans (η.naturality_apply b.op (y k)))
    exact pullback_restriction_eq_of_isPullback G
      (isPullback_pullback_map (E.f k) ((c.overPost i).π.app j)).flip x _ hh

/-- Sections over a finite affine covering of a stage that are the restrictions of a section over
the limit glue over a later stage. -/
theorem exists_glued_section_at_stage
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (J : GrothendieckTopology C)
    {G : Cᵒᵖ ⥤ Type v} (hG : Presieve.IsSheaf J G)
    (hinj : ImagesEventuallyEqual.{u, v, w, w'} T (𝟙 G))
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (x : G.obj (Opposite.op c.pt))
    {i : I} (E : PreZeroHypercover.{z} (D.obj i)) [Finite E.I₀]
    (hEaff : ∀ k, IsAffine (T.obj (E.X k)))
    (hE : E.sieve₀ ∈ J (D.obj i)) (z : ∀ k, G.obj (Opposite.op (E.X k)))
    (hz : ∀ k, G.map (pullback.fst (c.π.app i) (E.f k)).op x =
      G.map (pullback.snd (c.π.app i) (E.f k)).op (z k)) :
    ∃ (m : Over i) (s : G.obj (Opposite.op (D.obj m.left))),
      ∀ k, G.map (pullback.fst (D.map m.hom) (E.f k)).op s =
        G.map (pullback.snd (D.map m.hom) (E.f k)).op (z k) := by
  obtain ⟨m, hm⟩ := ImagesEventuallyEqual.exists_map_pullback_snd_eq_of_finite (η := 𝟙 G) hinj
    D c hc hD hC i (fun kl : E.I₀ × E.I₀ ↦ pullback (E.f kl.1) (E.f kl.2))
    (fun kl ↦ pullback.fst (E.f kl.1) (E.f kl.2) ≫ E.f kl.1)
    (fun kl ↦ isAffine_obj_pullback T (E.f kl.1) (E.f kl.2))
    (fun kl ↦ G.map (pullback.fst (E.f kl.1) (E.f kl.2)).op (z kl.1))
    (fun kl ↦ G.map (pullback.snd (E.f kl.1) (E.f kl.2)).op (z kl.2))
    (fun kl ↦ overlap_eq_of_pullback_amalgamation G (c.π.app i) E x z hz kl.1 kl.2)
  obtain ⟨s, hs, -⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks G (E.pullback₁ (D.map m.hom)).f).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hG _ (pullback_cover_mem J E hE (D.map m.hom)))) _
    (pullback_family_compatible G (D.map m.hom) E z fun k l ↦ hm (k, l))
  exact ⟨m, s, hs⟩

/-- Each section of the sheaf over a cofiltered limit of affine objects comes from a stage. -/
theorem exists_sheaf_section_at_stage
    {C : Type z} [Category.{z'} C] [HasPullbacks C]
    (T : C ⥤ Scheme.{u}) [PreservesLimitsOfShape WalkingCospan T]
    (J : GrothendieckTopology C) (hdesc : AffineCoversDescend.{u, w, w'} T J)
    {F G : Cᵒᵖ ⥤ Type v} (η : F ⟶ G) [Presheaf.IsLocallySurjective J η]
    (hG : Presieve.IsSheaf J G)
    (hF : LimitPreserving.{u, v, w, w', z} T F)
    (hinj : ImagesEventuallyEqual.{u, v, w, w'} T (𝟙 G))
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (T.mapCone c))
    (hD : ∀ i, IsAffine (T.obj (D.obj i))) (hC : IsAffine (T.obj c.pt))
    (x : G.obj (Opposite.op c.pt)) :
    ∃ (i : I) (y : G.obj (Opposite.op (D.obj i))), G.map (c.π.app i).op y = x := by
  obtain ⟨i, E, z, _, hEaff, hE, hz⟩ :=
    exists_local_sections_at_stage T J hdesc η hF D c hc hD hC x
  obtain ⟨m, s, hs⟩ := exists_glued_section_at_stage T J hG hinj D c hc hD hC x E hEaff hE z hz
  refine ⟨m.left, s, sheaf_eq_of_cover J G hG (E.pullback₁ (c.π.app i))
    (pullback_cover_mem J E hE _) fun k ↦ ?_⟩
  change E.I₀ at k
  let b : pullback (c.π.app i) (E.f k) ⟶ pullback (D.map m.hom) (E.f k) :=
    ((Over.pullback (E.f k)).map ((c.overPost i).π.app m)).left
  have hb : b ≫ pullback.fst (D.map m.hom) (E.f k) =
      pullback.fst (c.π.app i) (E.f k) ≫ c.π.app m.left :=
    (isPullback_pullback_map (E.f k) ((c.overPost i).π.app m)).w
  have hb' : b ≫ pullback.snd (D.map m.hom) (E.f k) = pullback.snd (c.π.app i) (E.f k) :=
    pullback.lift_snd _ _ _
  change G.map (pullback.fst (c.π.app i) (E.f k)).op (G.map (c.π.app m.left).op s) =
    G.map (pullback.fst (c.π.app i) (E.f k)).op x
  rw [← G.map_comp_apply, ← op_comp, ← hb, op_comp, G.map_comp_apply, hs k, ← G.map_comp_apply,
    ← op_comp, hb']
  exact (hz k).symm

/-- A covering of a cofiltered limit of affine objects of the big fppf site over `S` is refined by
the base change of a finite affine covering of a stage. -/
theorem affineCoversDescend_bigFppfOver [UnivLE.{max w w', u}]
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    AffineCoversDescend.{u, w, w'} (BigFppfOver.toScheme B S hS)
      (BigFppfOver.topology B S hS) :=
  have : UnivLE.{w', u} := UnivLE.trans.{w', max w w', u}
  fun _ _ _ D c hc hD hC R ↦ exists_finite_isAffine_cover_stage B S hS D c hc hD hC R

/-- A covering of an affine object of the big fppf site over `S` is refined by a finite affine
covering. -/
theorem finiteAffineRefinements_bigFppfOver
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    FiniteAffineRefinements (BigFppfOver.toScheme B S hS) (BigFppfOver.topology B S hS) :=
  exists_finite_isAffine_refinement B S hS

/-- An fppf sheaf with a locally bijective map from a limit-preserving presheaf is limit
preserving. -/
@[stacks 049O "locally bijective comparison"]
theorem limitPreserving_of_isLocallyBijective [UnivLE.{max w w', u}]
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v} (η : F ⟶ G)
    [Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) η]
    [Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) η]
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    (hF : LimitPreserving.{u, v, w, w', u + 1} (BigFppfOver.toScheme B S hS) F) :
    LimitPreserving.{u, v, w, w', u + 1} (BigFppfOver.toScheme B S hS) G := by
  let T := BigFppfOver.toScheme B S hS
  let J := BigFppfOver.topology B S hS
  have hdesc : AffineCoversDescend.{u, w, w'} T J := affineCoversDescend_bigFppfOver B S hS
  have hfin : FiniteAffineRefinements T J := finiteAffineRefinements_bigFppfOver B S hS
  have hGt : Presieve.IsSheaf J G := (isSheaf_iff_isSheaf_of_type J G).mp hG
  have hη : ImagesEventuallyEqual.{u, v, w, w'} T η :=
    imagesEventuallyEqual_of_isLocallyInjective T J hdesc η hGt hF
  have hinj : ImagesEventuallyEqual.{u, v, w, w'} T (𝟙 G) :=
    imagesEventuallyEqual_id_of_isLocallySurjective T J hfin η hGt hη
  intro I _ _ D c hc hD hC
  exact isColimit_mapCocone_of_exists_of_eventually_eq G D c
    (exists_sheaf_section_at_stage T J hdesc η hGt hF hinj D c hc hD hC)
    (hinj I D c hc hD hC)

end AlgebraicGeometry
