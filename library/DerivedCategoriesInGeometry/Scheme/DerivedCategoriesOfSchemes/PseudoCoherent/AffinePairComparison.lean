/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineOpenSideCondition
public import Preliminaries.CohomologyOfSheaves.AffineOpenLocalization
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairs

/-!
# Relative pseudo-coherence on every pair of affine opens

Let `f : X ⟶ S` be locally of finite type. An object `E` of `D(𝒪_X)` is `m`-pseudo-coherent relative
to `S` if there are affine open coverings of `S` and of the inverse images such that a local
condition holds on the pairs of their members. Then the condition holds on every pair of affine
opens `U ⊆ f⁻¹(V)`. The local condition passes to smaller opens of the source, to smaller and to
larger opens of the target, and is local on the source.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterSomeImmersion`

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom`

## References

* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 09UJ](https://stacks.math.columbia.edu/tag/09UJ)
* [Stacks Project, Tag 09VD](https://stacks.math.columbia.edu/tag/09VD)
* [Stacks Project, Tag 09VE](https://stacks.math.columbia.edu/tag/09VE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace Scheme.Modules

/-! ### The local condition -/

/-- The *local condition* for a morphism `g : A ⟶ B` ([Stacks, Tag 09UI]): there is a closed
immersion `i` of `A` into an affine space over `B` such that the pushforward of `F` along `i` is
`m`-pseudo-coherent. -/
public abbrev IsPseudoCoherentFromAfterSomeImmersion {A B : Scheme.{u}} (g : A ⟶ B)
    (F : DerivedCategory A.Modules) (m : ℤ) : Prop :=
  ∃ (n : ℕ) (i : A ⟶ AffineSpace (ULift.{u} (Fin n)) B),
    IsClosedImmersion i ∧
      i ≫ (AffineSpace.over (ULift.{u} (Fin n)) B).hom = g ∧
        IsPseudoCoherentFromAfterPushforward i F m

/-- Let `p : T' ⟶ T` be a pseudo-coherent morphism of affine schemes. Then the pushforward of the
structure sheaf along every closed immersion `𝔸ⁿ_{T'} ⟶ 𝔸ᴺ_T` over `T` is pseudo-coherent. -/
public theorem pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_pseudoCoherent
    {T' T : Scheme.{u}} [IsAffine T'] [IsAffine T] (p : T' ⟶ T) [PseudoCoherent p] (n : ℕ) :
    PushforwardStructureSheafPseudoCoherentOver T (AffineSpace (ULift.{u} (Fin n)) T')
      ((AffineSpace.over (ULift.{u} (Fin n)) T').hom ≫ p) := by
  have hpc : RingHom.PseudoCoherent (p.appTop).hom :=
    HasRingHomProperty.appTop (P := @PseudoCoherent) _ inferInstance
  let alg : Algebra Γ(T, ⊤) Γ(T', ⊤) := (p.appTop).hom.toAlgebra
  obtain ⟨hFT, hrel⟩ :=
    Algebra.pseudoCoherent_iff_exists_isModuleRelativelyPseudoCoherent.mp
      (RingHom.pseudoCoherent_algebraMap.mp hpc)
  let _ := hFT
  exact pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_relative n p rfl hrel

/-- The composite `𝔸ⁿ_{T'} ⟶ T' ⟶ T` is locally of finite type if `T' ⟶ T` is. -/
private theorem locallyOfFiniteType_affineSpace_over_comp {T' T : Scheme.{u}} (p : T' ⟶ T)
    [LocallyOfFiniteType p] (n : ℕ) :
    LocallyOfFiniteType ((AffineSpace.over (ULift.{u} (Fin n)) T').hom ≫ p) := by
  have : LocallyOfFiniteType ((AffineSpace.over (ULift.{u} (Fin n)) T').hom) := by
    rw [AffineSpace.over_hom_eq]
    infer_instance
  infer_instance

/-- If the local condition holds for `g : A ⟶ T'`, then it holds for `g ≫ p`, for every
pseudo-coherent morphism `p : T' ⟶ T` of affine schemes. -/
public theorem isPseudoCoherentFromAfterSomeImmersion_comp {A T' T : Scheme.{u}} [IsAffine T']
    [IsAffine T] (g : A ⟶ T') (p : T' ⟶ T) [PseudoCoherent p] [LocallyOfFiniteType p]
    (F : DerivedCategory A.Modules) (m : ℤ) (h : IsPseudoCoherentFromAfterSomeImmersion g F m) :
    IsPseudoCoherentFromAfterSomeImmersion (g ≫ p) F m := by
  obtain ⟨n, i, hi, hio, hpc⟩ := h
  have := hi
  have := locallyOfFiniteType_affineSpace_over_comp p n
  obtain ⟨N, j, hj, hjo, hjpc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_of_comp_over i
      ((AffineSpace.over (ULift.{u} (Fin n)) T').hom ≫ p)
      (pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_pseudoCoherent p n) F m hpc
  exact ⟨N, j, hj, by rw [hjo, ← Category.assoc, hio], hjpc⟩

/-- If the local condition holds for `g ≫ p`, where `p : T' ⟶ T` is a pseudo-coherent morphism of
affine schemes, then it holds for `g : A ⟶ T'`. -/
public theorem isPseudoCoherentFromAfterSomeImmersion_of_comp {A T' T : Scheme.{u}} [IsAffine A]
    [IsAffine T'] [IsAffine T] (g : A ⟶ T') [LocallyOfFiniteType g] (p : T' ⟶ T)
    [PseudoCoherent p] [LocallyOfFiniteType p] (F : DerivedCategory A.Modules) (m : ℤ)
    (h : IsPseudoCoherentFromAfterSomeImmersion (g ≫ p) F m) :
    IsPseudoCoherentFromAfterSomeImmersion g F m := by
  obtain ⟨n, d, hd, hdo⟩ := exists_isClosedImmersion_affineSpace g
  have := hd
  have := locallyOfFiniteType_affineSpace_over_comp p n
  obtain ⟨K, q, hq, hqo⟩ :=
    exists_isClosedImmersion_affineSpace ((AffineSpace.over (ULift.{u} (Fin n)) T').hom ≫ p)
  have := hq
  have key : IsPseudoCoherentFromAfterPushforward (d ≫ q) F m :=
    (isPseudoCoherentFrom_some_iff_forall_fin (g ≫ p) F m).mp h K _ inferInstance
      (by rw [Category.assoc, hqo, ← Category.assoc, hdo])
  rw [isPseudoCoherentFromAfterPushforward_comp_iff] at key
  refine ⟨n, d, hd, hdo, ?_⟩
  rw [isPseudoCoherentFromAfterPushforward_iff]
  exact isPseudoCoherentFrom_of_pushforward_mapDerivedCategory q
    (pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_pseudoCoherent p n K q hq hqo) m _
    key

/-- For opens `U ≤ V`, a factorization of `U ⟶ Z` gives one of the inverse image of `U` in `V`. -/
private theorem isoOfLE_hom_comp_comp_eq {X Y Z : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
    (i : U.toScheme ⟶ Y) (k : Y ⟶ Z) (g : X ⟶ Z) (hi : i ≫ k = U.ι ≫ g) :
    (Scheme.Opens.isoOfLE h).hom ≫ i ≫ k = (V.ι ⁻¹ᵁ U).ι ≫ V.ι ≫ g := by
  rw [hi, ← Category.assoc, Scheme.Opens.isoOfLE_hom_ι, Category.assoc]

/-- Let `g : A ⟶ T` be a morphism locally of finite type of affine schemes and `W` an affine open of
`A`. If for some closed immersion of `A` into an affine space over `T` the direct image of `F` is
`m`-pseudo-coherent (`IsPseudoCoherentFromAfterSomeImmersion`), then the same holds for `W ⟶ T` and
`F|_W`. -/
@[stacks 09VD "for V = S"]
public theorem isPseudoCoherentFromAfterSomeImmersion_restrict {T A : Scheme.{u}} [IsAffine T]
    [IsAffine A] (g : A ⟶ T) [LocallyOfFiniteType g] (W : A.affineOpens)
    (F : DerivedCategory A.Modules) (m : ℤ)
    (h : IsPseudoCoherentFromAfterSomeImmersion g F m) :
    IsPseudoCoherentFromAfterSomeImmersion (W.1.ι ≫ g)
      ((restrictFunctor W.1.ι).mapDerivedCategory.obj F) m := by
  have hWaff : IsAffine (W.1 : Scheme.{u}) := W.2
  obtain ⟨N, c, hcW, hccov⟩ := exists_fin_basicOpen_le_cover W.1
  have hpre : ∀ j, W.1.ι ⁻¹ᵁ A.basicOpen (c j) =
      (W.1 : Scheme.{u}).basicOpen (W.1.ι.appTop (c j)) :=
    fun j ↦ Scheme.preimage_basicOpen_top W.1.ι (c j)
  have hcov : (⨆ j, (W.1 : Scheme.{u}).basicOpen (W.1.ι.appTop (c j))) = ⊤ :=
    (iSup_congr fun j ↦ hpre j).symm.trans hccov
  refine exists_isPseudoCoherentFromAfterPushforward_of_forall_basicOpen_over (W.1.ι ≫ g) _ m
    (fun j ↦ W.1.ι.appTop (c j))
    ((Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top _).mpr hcov) fun j ↦ ?_
  obtain ⟨k, l, hl, hlo, hlpc⟩ :=
    exists_isPseudoCoherentFromAfterPushforward_basicOpen_over g F m (c j) h
  have := hl
  rw [← hpre j]
  refine ⟨k, (Scheme.Opens.isoOfLE (hcW j)).hom ≫ l, inferInstance, ?_,
    isPseudoCoherentFromAfterPushforward_isoOfLE (hcW j) l F m hlpc⟩
  exact isoOfLE_hom_comp_comp_eq (hcW j) l _ g hlo

/-- For opens `W ≤ A`, the local condition for `E|_W` is that for the restriction of `E|_A` to `W`
as an open of `A`. -/
public theorem isPseudoCoherentFromAfterPushforward_isoOfLE_iff {X Y : Scheme.{u}}
    {A W : X.Opens} (h : W ≤ A) (l : W.toScheme ⟶ Y) [IsClosedImmersion l]
    (E : DerivedCategory X.Modules) (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward ((Scheme.Opens.isoOfLE h).hom ≫ l)
        ((restrictFunctor (A.ι ⁻¹ᵁ W).ι).mapDerivedCategory.obj
          ((restrictFunctor A.ι).mapDerivedCategory.obj E)) m ↔
      IsPseudoCoherentFromAfterPushforward l
        ((restrictFunctor W.ι).mapDerivedCategory.obj E) m := by
  rw [isPseudoCoherentFromAfterPushforward_precomp_isIso_iff]
  exact isPseudoCoherentFromAfterPushforward_iff_of_iso l (derivedRestrictOfLEObjIso h E) m

end Scheme.Modules

namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]

/-! ### Change of the pair of affine opens -/

/-- The condition on a pair of affine opens passes to a smaller affine open of the source. -/
public theorem IsPseudoCoherentFromOnAffinePair.of_le_source {E : DerivedCategory X.Modules}
    {m : ℤ} {W W' : X.affineOpens} {T : S.affineOpens} (hW : W'.1 ≤ W.1)
    (hWT : W.1 ≤ f ⁻¹ᵁ T.1) (hW'T : W'.1 ≤ f ⁻¹ᵁ T.1)
    (h : f.IsPseudoCoherentFromOnAffinePair E m W T hWT) :
    f.IsPseudoCoherentFromOnAffinePair E m W' T hW'T := by
  have hWaff : IsAffine (W.1 : Scheme.{u}) := W.2
  have hW'aff : IsAffine (W'.1 : Scheme.{u}) := W'.2
  have hTaff : IsAffine (T.1 : Scheme.{u}) := T.2
  have hpreaff : IsAffine ((W.1.ι ⁻¹ᵁ W'.1 : (W.1 : Scheme.{u}).Opens) : Scheme.{u}) :=
    IsAffine.of_isIso (Scheme.Opens.isoOfLE hW).hom
  obtain ⟨n, i, hi, hio, hpc⟩ :=
    Scheme.Modules.isPseudoCoherentFromAfterSomeImmersion_restrict (f.resLE T.1 W.1 hWT)
      ⟨W.1.ι ⁻¹ᵁ W'.1, hpreaff⟩ _ m h
  have := hi
  have hio' : i ≫ (AffineSpace.over (ULift.{u} (Fin n)) (T.1 : Scheme.{u})).hom ≫ T.1.ι =
      (W.1.ι ⁻¹ᵁ W'.1).ι ≫ W.1.ι ≫ f := by
    rw [← Category.assoc, hio, Category.assoc, Scheme.Hom.resLE_comp_ι]
  have hkey : (Scheme.Opens.isoOfLE hW).inv ≫ (W.1.ι ⁻¹ᵁ W'.1).ι ≫ W.1.ι = W'.1.ι := by
    rw [← Scheme.Opens.isoOfLE_hom_ι hW, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hid : (Scheme.Opens.isoOfLE hW).hom ≫ ((Scheme.Opens.isoOfLE hW).inv ≫ i) = i := by
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  refine ⟨n, (Scheme.Opens.isoOfLE hW).inv ≫ i, inferInstance, ?_,
    (Scheme.Modules.isPseudoCoherentFromAfterPushforward_isoOfLE_iff hW
      ((Scheme.Opens.isoOfLE hW).inv ≫ i) E m).mp
      ((Scheme.Modules.isPseudoCoherentFromAfterPushforward_congr hid.symm _ m).mp hpc)⟩
  rw [← cancel_mono T.1.ι, Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc, hio',
    ← hkey, Category.assoc, Category.assoc]

/-- The condition on a pair of affine opens passes to a smaller affine open of the target that
contains the image. -/
public theorem IsPseudoCoherentFromOnAffinePair.of_le_base {E : DerivedCategory X.Modules}
    {m : ℤ} {W : X.affineOpens} {T T' : S.affineOpens} (hT : T'.1 ≤ T.1)
    (hWT : W.1 ≤ f ⁻¹ᵁ T.1) (hWT' : W.1 ≤ f ⁻¹ᵁ T'.1)
    (h : f.IsPseudoCoherentFromOnAffinePair E m W T hWT) :
    f.IsPseudoCoherentFromOnAffinePair E m W T' hWT' := by
  have hWaff : IsAffine (W.1 : Scheme.{u}) := W.2
  have hTaff : IsAffine (T.1 : Scheme.{u}) := T.2
  have hT'aff : IsAffine (T'.1 : Scheme.{u}) := T'.2
  have heq : f.resLE T'.1 W.1 hWT' ≫ S.homOfLE hT = f.resLE T.1 W.1 hWT := by
    rw [← cancel_mono T.1.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι]
  refine Scheme.Modules.isPseudoCoherentFromAfterSomeImmersion_of_comp
    (f.resLE T'.1 W.1 hWT') (S.homOfLE hT) _ m ?_
  rwa [heq]

/-- The condition on a pair of affine opens passes to a larger affine open of the target. -/
public theorem IsPseudoCoherentFromOnAffinePair.of_base_le {E : DerivedCategory X.Modules}
    {m : ℤ} {W : X.affineOpens} {T T' : S.affineOpens} (hT : T.1 ≤ T'.1)
    (hWT : W.1 ≤ f ⁻¹ᵁ T.1) (hWT' : W.1 ≤ f ⁻¹ᵁ T'.1)
    (h : f.IsPseudoCoherentFromOnAffinePair E m W T hWT) :
    f.IsPseudoCoherentFromOnAffinePair E m W T' hWT' := by
  have hWaff : IsAffine (W.1 : Scheme.{u}) := W.2
  have hTaff : IsAffine (T.1 : Scheme.{u}) := T.2
  have hT'aff : IsAffine (T'.1 : Scheme.{u}) := T'.2
  have heq : f.resLE T.1 W.1 hWT ≫ S.homOfLE hT = f.resLE T'.1 W.1 hWT' := by
    rw [← cancel_mono T'.1.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι]
  have hres := Scheme.Modules.isPseudoCoherentFromAfterSomeImmersion_comp
    (f.resLE T.1 W.1 hWT) (S.homOfLE hT) _ m h
  rwa [heq] at hres

/-! ### Gluing the pair condition from a neighbourhood of each point -/

/-- The condition on a pair `U ⊆ f⁻¹(V)` of affine opens holds if every point of `U` has a standard
open neighbourhood in `U` on which it holds. -/
public theorem isPseudoCoherentFromOnAffinePair_of_forall_mem {E : DerivedCategory X.Modules}
    {m : ℤ} (U : X.affineOpens) (V : S.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (h : ∀ x : (U.1 : Scheme.{u}), ∃ a : Γ((U.1 : Scheme.{u}), ⊤),
      x ∈ (U.1 : Scheme.{u}).basicOpen a ∧
        Scheme.Modules.IsPseudoCoherentFromAfterSomeImmersion
          (((U.1 : Scheme.{u}).basicOpen a).ι ≫ f.resLE V.1 U.1 hUV)
          ((Scheme.Modules.restrictFunctor
              ((U.1 : Scheme.{u}).basicOpen a).ι).mapDerivedCategory.obj
            ((Scheme.Modules.restrictFunctor U.1.ι).mapDerivedCategory.obj E)) m) :
    f.IsPseudoCoherentFromOnAffinePair E m U V hUV := by
  classical
  have hUaff : IsAffine (U.1 : Scheme.{u}) := U.2
  have hVaff : IsAffine (V.1 : Scheme.{u}) := V.2
  choose a hxa ha using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ ((U.1 : Scheme.{u}).basicOpen (a x)).1)
    (fun x ↦ ((U.1 : Scheme.{u}).basicOpen (a x)).2)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxa x⟩)
  have hcov : (⨆ j : Fin t.card, (U.1 : Scheme.{u}).basicOpen (a (t.equivFin.symm j).1)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨i, hi⟩, by simpa using hx⟩
  exact (Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_standardCover
    (f.resLE V.1 U.1 hUV) _ m (fun j ↦ a (t.equivFin.symm j).1)
    ((Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top _).mpr hcov)).mp
    fun j ↦ ha _

/-! ### Relative pseudo-coherence -/

/-- Let `E` be `m`-pseudo-coherent relative to `S`, and let `U` and `V` be affine opens with
`U ⊆ f⁻¹(V)`. Every point of `U` has a neighbourhood `D(r) ⊆ U` such that `E` is `m`-pseudo-coherent
on the pair of `D(r)` and `V`. -/
private theorem exists_basicOpen_isPseudoCoherentFromOnAffinePair
    {E : DerivedCategory X.Modules} {m : ℤ} (h : f.IsPseudoCoherentFrom E m)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1) (x : U.1) :
    ∃ (r : Γ(X, U.1)) (_ : x.1 ∈ X.basicOpen r) (hrV : X.basicOpen r ≤ f ⁻¹ᵁ (V.1 : S.Opens)),
      f.IsPseudoCoherentFromOnAffinePair E m ⟨X.basicOpen r, U.2.basicOpen r⟩ V hrV := by
  obtain ⟨ι, Vc, hVcov, hVc⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, f.base x.1 ∈ ((Vc i).1 : S.Opens) :=
    Opens.mem_iSup.mp (hVcov ▸ Opens.mem_top (f.base x.1))
  obtain ⟨κ, Uc, hUcov, hUc⟩ := hVc i
  obtain ⟨j, hj⟩ : ∃ j, x.1 ∈ ((Uc j).1 : X.Opens) :=
    Opens.mem_iSup.mp (hUcov ▸ (hi : x.1 ∈ f ⁻¹ᵁ (Vc i).1))
  obtain ⟨hle, hij⟩ := hUc j
  obtain ⟨b, hbVi, hbx⟩ := V.2.exists_basicOpen_le (V := ((Vc i).1 : S.Opens))
    ⟨f.base x.1, hi⟩ (hUV x.2)
  obtain ⟨r, hrU, hrx⟩ := U.2.exists_basicOpen_le
    (V := ((Uc j).1 : X.Opens) ⊓ f ⁻¹ᵁ S.basicOpen b) ⟨x.1, hj, hbx⟩ x.2
  have hrUj : X.basicOpen r ≤ ((Uc j).1 : X.Opens) := fun _ hz ↦ (hrU hz).1
  have hrVpp : X.basicOpen r ≤ f ⁻¹ᵁ S.basicOpen b := fun _ hz ↦ (hrU hz).2
  have hrUle : X.basicOpen r ≤ (U.1 : X.Opens) := Scheme.basicOpen_le X r
  have hrV : X.basicOpen r ≤ f ⁻¹ᵁ (V.1 : S.Opens) := hrUle.trans hUV
  have hrVi : X.basicOpen r ≤ f ⁻¹ᵁ ((Vc i).1 : S.Opens) := hrUj.trans hle
  refine ⟨r, hrx, hrV, ?_⟩
  refine IsPseudoCoherentFromOnAffinePair.of_base_le f
    (T := ⟨S.basicOpen b, V.2.basicOpen b⟩) (Scheme.basicOpen_le S b) hrVpp hrV ?_
  refine IsPseudoCoherentFromOnAffinePair.of_le_base f (T := Vc i) hbVi hrVi hrVpp ?_
  exact IsPseudoCoherentFromOnAffinePair.of_le_source f (W := Uc j) hrUj hle hrVi hij

/-- If `E` is `m`-pseudo-coherent relative to `S`, then the local condition holds on every pair of
affine opens `U ⊆ f⁻¹(V)` ([Stacks, Tag 09UJ], (1) ⟹ (2)). -/
public theorem isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom
    {E : DerivedCategory X.Modules} {m : ℤ} (h : f.IsPseudoCoherentFrom E m)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1) :
    f.IsPseudoCoherentFromOnAffinePair E m U V hUV := by
  refine isPseudoCoherentFromOnAffinePair_of_forall_mem f U V hUV fun x ↦ ?_
  obtain ⟨r, hrx, hrV, n, i0, hi0, hi0o, hi0pc⟩ :=
    exists_basicOpen_isPseudoCoherentFromOnAffinePair f h U V hUV x
  have hrUle : X.basicOpen r ≤ (U.1 : X.Opens) := Scheme.basicOpen_le X r
  have := hi0
  have hbasic : U.1.ι ⁻¹ᵁ X.basicOpen r =
      (U.1 : Scheme.{u}).basicOpen (U.1.topIso.inv r) := by
    rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv U.1 r,
      U.1.ι.preimage_image_eq ((U.1 : Scheme.{u}).basicOpen (U.1.topIso.inv r))]
  have hi0o' : i0 ≫ (AffineSpace.over (ULift.{u} (Fin n)) (V.1 : Scheme.{u})).hom ≫ V.1.ι =
      (X.basicOpen r).ι ≫ f := by
    rw [← Category.assoc, hi0o, Scheme.Hom.resLE_comp_ι]
  refine ⟨U.1.topIso.inv r, ?_, ?_⟩
  · rwa [← hbasic]
  · rw [← hbasic]
    refine ⟨n, (Scheme.Opens.isoOfLE hrUle).hom ≫ i0, inferInstance, ?_,
      Scheme.Modules.isPseudoCoherentFromAfterPushforward_isoOfLE hrUle i0 E m hi0pc⟩
    rw [← cancel_mono V.1.ι, Category.assoc, Category.assoc, Category.assoc,
      Scheme.Hom.resLE_comp_ι]
    exact Scheme.Modules.isoOfLE_hom_comp_comp_eq hrUle i0 _ f hi0o'

end Scheme.Hom

end AlgebraicGeometry

end
