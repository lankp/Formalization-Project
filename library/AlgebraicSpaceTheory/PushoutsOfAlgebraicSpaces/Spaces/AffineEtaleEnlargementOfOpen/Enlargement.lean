/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleEnlargementOfOpen/Enlargement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseAffineOpen
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.SquareAndCoproductCovers

/-!
# Enlarging an open subspace by an affine étale chart

## Main results

* `AlgebraicGeometry.Space.exists_dense_affine_openImmersion_self`: a Noetherian algebraic space has
  a dense affine open subspace
* `AlgebraicGeometry.Space.exists_affine_etale_isElementaryDistinguishedSquare`: for an open
  subspace `U` of a Noetherian algebraic space `X`, not all of `X`, there are a larger open subspace
  `W` and an affine scheme `V` étale over `X` such that `(U ⊆ W, V ⟶ W)` is an elementary
  distinguished square and the overlap is dense in `U`

## References

* [Stacks Project, Tag 0F4C](https://stacks.math.columbia.edu/tag/0F4C)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let `A` be a sequence in a poset with top, with `A 0 = ⊤`, `A n ≤ U` and `U ≠ ⊤`.  Then there is
`p < n` with `A p ≰ U` and `A (p + 1) ≤ U`. -/
private theorem exists_layer_not_le_then_le
    {X : Type*} [PartialOrder X] [OrderTop X] (A : ℕ → X) (n : ℕ) (U : X)
    (hzero : A 0 = ⊤) (hfinish : A n ≤ U)
    (hproper : U ≠ ⊤) :
    ∃ p < n, ¬ A p ≤ U ∧ A (p + 1) ≤ U := by
  classical
  have hex : ∃ k, k ≤ n ∧ A k ≤ U := ⟨n, le_rfl, hfinish⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra hn
    have hle : A 0 ≤ U := by simpa [k, Nat.eq_zero_of_not_pos hn] using hk.2
    exact hproper (top_unique (by simpa [hzero] using hle))
  refine ⟨k - 1, by lia, ?_, by convert hk.2 using 1; congr 1; lia⟩
  intro hp
  have hmin := Nat.find_min' hex ⟨by lia, hp⟩
  lia

/-- A point of a scheme `U` over `S` which lies in the image of a morphism `j : V ⟶ U`, as a point
of the underlying scheme, is the image of a point of `V`. -/
private theorem exists_pointsMap_yoneda_eq (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {U V : BigFppfOver B S hS} (j : V ⟶ U) (q : points B S hS (yoneda.obj U))
    (hq : pointsToScheme B S hS U q ∈ Set.range ((BigFppfOver.toScheme B S hS).map j)) :
    ∃ z, pointsMap B S hS _ (yoneda.map j) z = q := by
  obtain ⟨v, hv⟩ := hq
  let : TopologicalSpace (points B S hS (yoneda.obj V)) := pointTopology B S hS _
  refine ⟨(schemePointsHomeomorph B S hS V).symm v, injective_pointsToScheme B S hS U ?_⟩
  rw [pointsToScheme_pointsMap_yoneda, ← schemePointsHomeomorph_apply,
    Homeomorph.apply_symm_apply, hv]

/-- A point of a scheme over `S` lies on an affine open subscheme. -/
private theorem exists_isAffine_isOpenImmersion_of_point (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : BigFppfOver B S hS) (q : points B S hS (yoneda.obj U)) :
    ∃ (V : BigFppfOver B S hS) (j : V ⟶ U), IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
        ∃ z, pointsMap B S hS _ (yoneda.map j) z = q := by
  obtain ⟨A, hA, hqA, -⟩ := exists_isAffineOpen_mem_and_subset
    (show pointsToScheme B S hS U q ∈ (⊤ : ((BigFppfOver.toScheme B S hS).obj U).Opens) from
    trivial)
  let V₀ : B.Schemes := ⟨A.toScheme, (Scheme.size_coe_opens_le _ A).trans_lt U.left.2⟩
  let j₀ : V₀ ⟶ U.left := ObjectProperty.homMk A.ι
  let j : (Over.mk (j₀ ≫ U.hom) : BigFppfOver B S hS) ⟶ U := Over.homMk j₀
  have hj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion A.ι)
  exact ⟨_, j, hA, hj, exists_pointsMap_yoneda_eq B S hS j q ⟨⟨_, hqA⟩, rfl⟩⟩

/-- An open subspace whose points lie in another open subspace is contained in it. -/
private theorem le_of_range_pointsMap_subset
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : AlgebraicGeometry.IsAlgebraicSpace B S hS X) {V U : Subfunctor X}
    (hV : AlgebraicGeometry.Space.IsOpenSubspace B S hS V)
    (hU : AlgebraicGeometry.Space.IsOpenSubspace B S hS U)
    (h : Set.range (AlgebraicGeometry.Space.pointsMap B S hS V.toFunctor V.ι) ⊆
      Set.range (AlgebraicGeometry.Space.pointsMap B S hS U.toFunctor U.ι)) : V ≤ U := by
  let := AlgebraicGeometry.Space.pointTopology B S hS X
  let e := AlgebraicGeometry.Space.openSubspacesOrderIso B S hS X hX
  have : (⟨V, hV⟩ : {G : Subfunctor X // AlgebraicGeometry.Space.IsOpenSubspace B S hS G}) ≤
      ⟨U, hU⟩ := by
    apply e.map_rel_iff.mp
    change (e ⟨V, hV⟩).1 ⊆ (e ⟨U, hU⟩).1
    rwa [AlgebraicGeometry.Space.openSubspacesOrderIso_apply,
      AlgebraicGeometry.Space.openSubspacesOrderIso_apply]
  exact this

/-- Let `U` be an open subspace of an algebraic space `X` and `f : Y ⟶ X` étale.  There is an open
subspace `W` which contains `U`, whose points are those of `U` and of the image of `f`, and through
which `f` factors. -/
private theorem exists_openSubspace_union_range
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : AlgebraicGeometry.IsAlgebraicSpace B S hS X)
    (hY : AlgebraicGeometry.IsAlgebraicSpace B S hS Y)
    (U : Subfunctor X) (hU : AlgebraicGeometry.Space.IsOpenSubspace B S hS U)
    (f : Y ⟶ X) (hf : AlgebraicGeometry.Space.IsEtale B S hS f) :
    ∃ (W : Subfunctor X) (_hW : AlgebraicGeometry.Space.IsOpenSubspace B S hS W)
      (_hUW : U ≤ W) (g : Y ⟶ W.toFunctor),
      g ≫ W.ι = f ∧
      Set.range (AlgebraicGeometry.Space.pointsMap B S hS W.toFunctor W.ι) =
        Set.range (AlgebraicGeometry.Space.pointsMap B S hS U.toFunctor U.ι) ∪
          Set.range (AlgebraicGeometry.Space.pointsMap B S hS Y f) := by
  let := AlgebraicGeometry.Space.pointTopology B S hS X
  let := AlgebraicGeometry.Space.pointTopology B S hS Y
  let e := AlgebraicGeometry.Space.openSubspacesOrderIso B S hS X hX
  let uo := e ⟨U, hU⟩
  have hu : uo.1 = Set.range (AlgebraicGeometry.Space.pointsMap B S hS U.toFunctor U.ι) :=
    AlgebraicGeometry.Space.openSubspacesOrderIso_apply B S hS X hX ⟨U, hU⟩
  let w : TopologicalSpace.Opens (AlgebraicGeometry.Space.points B S hS X) :=
    ⟨uo.1 ∪ Set.range (AlgebraicGeometry.Space.pointsMap B S hS Y f),
      uo.2.union
        (AlgebraicGeometry.Space.isOpenMap_pointsMap_of_isEtale
          B S hS f hY hX hf).isOpen_range⟩
  let W := e.symm w
  have hwrange : Set.range (AlgebraicGeometry.Space.pointsMap B S hS W.1.toFunctor W.1.ι) =
      Set.range (AlgebraicGeometry.Space.pointsMap B S hS U.toFunctor U.ι) ∪
        Set.range (AlgebraicGeometry.Space.pointsMap B S hS Y f) := by
    rw [← AlgebraicGeometry.Space.openSubspacesOrderIso_apply B S hS X hX W]
    change (e (e.symm w)).1 = _
    rw [e.apply_symm_apply]
    exact congrArg (fun t ↦ t ∪ Set.range (AlgebraicGeometry.Space.pointsMap B S hS Y f)) hu
  have hUW : U ≤ W.1 :=
    le_of_range_pointsMap_subset B S hS hX hU W.2 (by rw [hwrange]; exact Set.subset_union_left)
  obtain ⟨g, hg⟩ := (AlgebraicGeometry.Space.factorsThrough_openSubspace_iff_points
    B S hS hX hY W.1 W.2 f).2 (by rw [hwrange]; exact Set.subset_union_right)
  exact ⟨W.1, W.2, hUW, g, hg, hwrange⟩

/-- If a morphism `D ⟶ A` with dense image lifts to `A ×_X V`, then the projection `A ×_X V ⟶ A` has
dense image. -/
private theorem denseRange_pullback_fst_of_lift
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A D V X : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hA : AlgebraicGeometry.IsAlgebraicSpace B S hS A)
    (i : A ⟶ X) (f : V ⟶ X) (d : D ⟶ A) (g : D ⟶ V)
    (h : d ≫ i = g ≫ f)
    (hd : letI := AlgebraicGeometry.Space.pointTopology B S hS A
      DenseRange (AlgebraicGeometry.Space.pointsMap B S hS D d)) :
    letI := AlgebraicGeometry.Space.pointTopology B S hS A
    DenseRange (AlgebraicGeometry.Space.pointsMap B S hS (pullback i f) (pullback.fst i f)) := by
  let := AlgebraicGeometry.Space.pointTopology B S hS A
  apply hd.mono
  rintro _ ⟨x, rfl⟩
  refine ⟨AlgebraicGeometry.Space.pointsMap B S hS D (pullback.lift d g h) x, ?_⟩
  rw [← pointsMap_comp_apply, pullback.lift_fst]

/-- The coproduct of two schemes in a big fppf site is in the site. -/
private theorem contains_coprod {B : BigFppfSite.{u}} {A D : Scheme.{u}} (hA : B.Contains A)
    (hD : B.Contains D) : B.Contains (A ⨿ D) := by
  change (A ⨿ D).size < B.cutoff
  rw [Scheme.size_congr (coprodIsoSigma A D)]
  apply Scheme.size_sigmaObj_lt B.aleph0_lt_cutoff B.aleph0_lt_cutoff_cof
  · simp
  · intro i
    cases i.down
    exacts [hA, hD]

/-- Two affine objects of the big fppf site over `S` have an affine coproduct in the site. -/
private theorem exists_affine_coproduct (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (A D : BigFppfOver B S hS) (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A))
    (hD : IsAffine ((BigFppfOver.toScheme B S hS).obj D)) :
    ∃ (E : BigFppfOver B S hS) (i : A ⟶ E) (j : D ⟶ E),
      IsAffine ((BigFppfOver.toScheme B S hS).obj E) ∧
      ∃ e : ((BigFppfOver.toScheme B S hS).obj A ⨿ (BigFppfOver.toScheme B S hS).obj D) ≅
          (BigFppfOver.toScheme B S hS).obj E,
        coprod.inl ≫ e.hom = (BigFppfOver.toScheme B S hS).map i ∧
        coprod.inr ≫ e.hom = (BigFppfOver.toScheme B S hS).map j := by
  let T := BigFppfOver.toScheme B S hS
  let E₀ := B.obj (contains_coprod A.left.2 D.left.2)
  let e₀ : E₀ ⟶ B.obj hS := B.inclusion.preimage
    (coprod.desc (B.inclusion.map A.hom) (B.inclusion.map D.hom))
  let E : BigFppfOver B S hS := Over.mk e₀
  let i₀ : A.left ⟶ E₀ := B.inclusion.preimage coprod.inl
  let j₀ : D.left ⟶ E₀ := B.inclusion.preimage coprod.inr
  let i : A ⟶ E := Over.homMk i₀ (B.inclusion.map_injective (by
    simp only [E, Over.mk_hom, i₀, e₀, Functor.map_comp, Functor.map_preimage, coprod.inl_desc]))
  let j : D ⟶ E := Over.homMk j₀ (B.inclusion.map_injective (by
    simp only [E, Over.mk_hom, j₀, e₀, Functor.map_comp, Functor.map_preimage, coprod.inr_desc]))
  have hi : T.map i = (coprod.inl : T.obj A ⟶ T.obj A ⨿ T.obj D) := B.inclusion.map_preimage _
  have hj : T.map j = (coprod.inr : T.obj D ⟶ T.obj A ⨿ T.obj D) := B.inclusion.map_preimage _
  refine ⟨E, i, j, (inferInstance : IsAffine (T.obj A ⨿ T.obj D)), Iso.refl _, ?_, ?_⟩
  · exact (Category.comp_id _).trans hi.symm
  · exact (Category.comp_id _).trans hj.symm

/-- Morphisms from the members of a covering family of pairwise disjoint monomorphisms to a sheaf
glue. -/
private theorem exists_yoneda_desc_of_disjoint_cover
    {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    {I : Type*} (A : I → C) (E : C) (j : ∀ i, A i ⟶ E)
    (hm : ∀ i, Mono (j i)) (hj : Sieve.ofArrows A j ∈ J E)
    (hd : ∀ {i k}, i ≠ k → ∀ {Y : C} (a : Y ⟶ A i) (b : Y ⟶ A k),
      a ≫ j i = b ≫ j k → ⊥ ∈ J Y)
    (F : Cᵒᵖ ⥤ Type u) (hF : Presheaf.IsSheaf J F)
    (f : ∀ i, yoneda.obj (A i) ⟶ F) :
    ∃ g : yoneda.obj E ⟶ F, ∀ i, yoneda.map (j i) ≫ g = f i := by
  let x (i : I) : PUnit ⟶ F.obj (Opposite.op (A i)) := ↾fun _ ↦ yonedaEquiv (f i)
  have hx : ∀ ⦃Y : C⦄ ⦃i k : I⦄ (a : Y ⟶ A i) (b : Y ⟶ A k),
      a ≫ j i = b ≫ j k → x i ≫ F.map a.op = x k ≫ F.map b.op := by
    intro Y i k a b hab
    by_cases hik : i = k
    · subst k
      let := hm i
      have : a = b := (cancel_mono (j i)).mp hab
      subst b
      rfl
    · apply hF.hom_ext_ofArrows (X := fun e : PEmpty.{1} ↦ e.elim) (fun e ↦ e.elim)
        (by simpa [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty] using hd hik a b hab)
      intro e
      exact e.elim
  obtain ⟨g, hg, -⟩ := hF.existsUnique_amalgamation_ofArrows j hj x hx
  refine ⟨yonedaEquiv.symm (g PUnit.unit), ?_⟩
  intro i
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (hg i) PUnit.unit

/-- Let `g : E ⟶ X` be a morphism and `i : A ⟶ E` an open immersion which contains the points of `E`
over the closed subspace `Z` of `X`.  If `i ≫ g` is an isomorphism over `Z`, then so is `g`. -/
private theorem isIso_fromPreimage_of_factorsThrough_open (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A E X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hE : IsAlgebraicSpace B S hS E) {Z : Subfunctor X} (hZ : IsClosedSubspace B S hS Z) {i : A ⟶ E}
    (hi : IsOpenImmersion B S hS i) {f : A ⟶ X} {g : E ⟶ X} (hfg : i ≫ g = f)
    (hpoints : Set.range (pointsMap B S hS _ (Z.preimage g).ι) ⊆ Set.range (pointsMap B S hS A i))
    [IsIso (Z.fromPreimage f)] : IsIso (Z.fromPreimage g) := by
  obtain ⟨a, ha⟩ := factorsThrough_isOpenImmersion B S hS hE
    (isClosedSubspace_preimage B S hS g Z hX hE hZ).1 i hi (Z.preimage g).ι hpoints
  have hsM := Subfunctor.isPullback_preimage f Z
  have hn : Z.fromPreimage g ≫ Z.ι = a ≫ f := by
    rw [← hfg, reassoc_of% ha, Subfunctor.fromPreimage_ι]
  refine isIso_fromPreimage_of_section g Z (inv (Z.fromPreimage f) ≫ (Z.preimage f).ι ≫ i) ?_ ?_
  · rw [Category.assoc, Category.assoc, hfg, ← Subfunctor.fromPreimage_ι, IsIso.inv_hom_id_assoc]
  · rw [← hsM.lift_fst _ a hn, Category.assoc, IsIso.hom_inv_id_assoc, hsM.lift_snd_assoc, ha]

attribute [local instance] pointTopology in
/-- A Noetherian algebraic space has a dense affine open subspace. -/
theorem exists_dense_affine_openImmersion_self
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : AlgebraicGeometry.IsAlgebraicSpace B S hS X)
    (hN : AlgebraicGeometry.Space.IsNoetherian B S hS X) :
    ∃ (D : AlgebraicGeometry.BigFppfOver B S hS) (u : yoneda.obj D ⟶ X),
      IsAffine ((AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj D) ∧
      AlgebraicGeometry.Space.IsOpenImmersion B S hS u ∧
      DenseRange (AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj D) u) := by
  classical
  have hUtop : AlgebraicGeometry.Space.IsOpenSubspace B S hS (⊤ : Subfunctor X) :=
    AlgebraicGeometry.Space.isOpenSubspace_top (B := B) (S := S) (hS := hS) (F := X) hX
  obtain ⟨D, j, hDaff, hjopen, hjdense⟩ :=
    exists_dense_affine_openImmersion B S hS X hX hN ⊤ hUtop
  refine ⟨D, j ≫ (⊤ : Subfunctor X).ι, hDaff, ?_, ?_⟩
  · exact AlgebraicGeometry.Space.isOpenImmersion_comp B S hS _ _ hjopen
      (AlgebraicGeometry.Space.isOpenImmersion_of_isIso B S hS _)
  · rw [AlgebraicGeometry.Space.pointsMap_comp]
    exact DenseRange.comp
      (pointsMap_surjective_of_isIso B S hS (⊤ : Subfunctor X).ι).denseRange hjdense
      (AlgebraicGeometry.Space.continuous_pointsMap B S hS _)

/-- If an open subspace `V` of an algebraic space is not contained in an open subspace `U`, then
some point of `V` is not a point of `U`. -/
theorem exists_point_of_not_le
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : AlgebraicGeometry.IsAlgebraicSpace B S hS X) {V U : Subfunctor X}
    (hV : AlgebraicGeometry.Space.IsOpenSubspace B S hS V)
    (hU : AlgebraicGeometry.Space.IsOpenSubspace B S hS U) (hVU : ¬ V ≤ U) :
    ∃ x : AlgebraicGeometry.Space.points B S hS X,
      x ∈ Set.range (AlgebraicGeometry.Space.pointsMap B S hS V.toFunctor V.ι) ∧
      x ∉ Set.range (AlgebraicGeometry.Space.pointsMap B S hS U.toFunctor U.ι) :=
  Set.not_subset.mp fun h ↦ hVU (le_of_range_pointsMap_subset B S hS hX hV hU h)

/-- Let `U` be an open subspace of a Noetherian algebraic space `X`, not all of `X`.  There are an
open subspace `P` not contained in `U`, a closed subspace `T` of `P` which contains the points of
`P` off `U`, and a scheme étale over `P` which is isomorphic to `P` over `T`. -/
private theorem exists_stratum_not_le {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hXN : IsNoetherian B S hS X) {U : Subfunctor X}
    (hU : IsOpenSubspace B S hS U) (hne : U ≠ ⊤) :
    ∃ (P : Subfunctor X) (T : Subfunctor P.toFunctor) (V : BigFppfOver B S hS)
      (f : yoneda.obj V ⟶ P.toFunctor), IsOpenSubspace B S hS P ∧ ¬ P ≤ U ∧
        IsClosedSubspace B S hS T ∧ IsEtale B S hS f ∧ IsIso (pullback.fst T.ι f) ∧
          Set.range (pointsMap B S hS _ P.ι) \ Set.range (pointsMap B S hS _ U.ι) ⊆
            Set.range (pointsMap B S hS _ (T.ι ≫ P.ι)) := by
  obtain ⟨n, A, -, hA₀, hAn, hA, -, T, V, f, hT⟩ :=
    exists_finiteFiltration_of_isQuasiCompactSpace B S hS X hX hXN.1 hXN.2.1
  have hAU : A n ≤ U := by
    rw [hAn]
    exact Subfunctor.sheafify_le (J := BigFppfOver.topology B S hS) (G := ⊥) (G' := U)
      (fun _ _ hx ↦ hx.elim) ((isSheaf_iff_isSheaf_of_type _ _).1 hX.isSheaf)
      ((isSheaf_iff_isSheaf_of_type _ _).1 hU.1.isSheaf)
  obtain ⟨p, hp, hpU, hpU'⟩ := exists_layer_not_le_then_le A n U hA₀ hAU hne
  obtain ⟨hTc, hTr, -, -, -, -, hf, hiso⟩ := hT ⟨p, hp⟩
  refine ⟨A p, T ⟨p, hp⟩, V ⟨p, hp⟩, f ⟨p, hp⟩, hA p hp.le, hpU, hTc, hf, hiso, ?_⟩
  rw [hTr]
  refine Set.sdiff_subset_sdiff_right ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨pointsMap B S hS _ (Subfunctor.homOfLe hpU') z,
    by rw [← pointsMap_comp_apply, Subfunctor.homOfLe_ι]⟩

/-- Let `U` be an open subspace of a Noetherian algebraic space `X`, not all of `X`.  There are a
larger open subspace `W` and an affine scheme `V` étale over `X` such that `(U ⊆ W, V ⟶ W)` is an
elementary distinguished square. -/
private theorem exists_affine_isElementaryDistinguishedSquare_of_ne_top {B : BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hXN : IsNoetherian B S hS X) {U : Subfunctor X} (hU : IsOpenSubspace B S hS U)
    (hne : U ≠ ⊤) :
    ∃ (V : BigFppfOver B S hS) (W : Subfunctor X) (hW : IsOpenSubspace B S hS W) (hUW : U < W)
      (f : yoneda.obj V ⟶ W.toFunctor), IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        Set.range (pointsMap B S hS _ W.ι) =
          Set.range (pointsMap B S hS _ U.ι) ∪ Set.range (pointsMap B S hS _ (f ≫ W.ι)) ∧
        IsElementaryDistinguishedSquare B S hS hW.1
          (Subfunctor.range (Subfunctor.homOfLe hUW.le)) f := by
  obtain ⟨P, T, V₀, f, hP, hPU, hT, hf, hiso, hs⟩ := exists_stratum_not_le hX hXN hU hne
  obtain ⟨_, hxP, hxU⟩ := exists_point_of_not_le B S hS hX hP hU hPU
  obtain ⟨t, rfl⟩ := hs ⟨hxP, hxU⟩
  have hpq : (inv (pullback.fst T.ι f) ≫ pullback.snd T.ι f) ≫ f ≫ P.ι = T.ι ≫ P.ι := by
    rw [Category.assoc, ← pullback.condition_assoc, IsIso.inv_hom_id_assoc]
  obtain ⟨V, j, hV, hj, z, hz⟩ := exists_isAffine_isOpenImmersion_of_point B S hS V₀
    (pointsMap B S hS _ (inv (pullback.fst T.ι f) ≫ pullback.snd T.ι f) t)
  have hjo := isOpenImmersion_yoneda_map B S hS j hj
  have het := isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hjo)
    (isEtale_comp B S hS hf (isEtale_of_isOpenImmersion B S hS hP.2))
  obtain ⟨W, hW, hUW, g, hg, hr⟩ := exists_openSubspace_union_range B S hS hX
    (isAlgebraicSpace_yoneda B S hS V) U hU _ het
  rw [← hg] at hr
  have hlt : U < W := by
    refine lt_of_le_of_ne hUW fun h ↦ hxU ?_
    rw [h, hr, hg]
    exact Or.inr ⟨z, by rw [pointsMap_comp_apply, hz, ← pointsMap_comp_apply, hpq]⟩
  exact ⟨V, W, hW, hlt, g, hV, hr, isElementaryDistinguishedSquare_of_isIso_pullback_fst hX
    (isAlgebraicSpace_yoneda B S hS V₀) (isAlgebraicSpace_yoneda B S hS V) hU hP hW hUW hT hf hjo hg
    hr hs⟩

/-- An open immersion of schemes is flat and locally of finite presentation. -/
private theorem flat_and_locallyOfFinitePresentation_of_isOpenImmersion {X Y : Scheme.{u}}
    {f : X ⟶ Y} (_ : AlgebraicGeometry.IsOpenImmersion f) :
    Flat f ∧ LocallyOfFinitePresentation f :=
  ⟨inferInstance, inferInstance⟩

/-- Two étale morphisms from affine schemes `V` and `D` to an algebraic space `F` extend to one from
an affine scheme `E` which is covered by `V` and `D`, in which `V` is open. -/
private theorem exists_affine_isEtale_desc {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {V D : BigFppfOver B S hS}
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (hD : IsAffine ((BigFppfOver.toScheme B S hS).obj D)) {f : yoneda.obj V ⟶ F}
    (hf : IsEtale B S hS f) {d : yoneda.obj D ⟶ F} (hd : IsEtale B S hS d) :
    ∃ (E : BigFppfOver B S hS) (i : V ⟶ E) (j : D ⟶ E) (g : yoneda.obj E ⟶ F),
      IsAffine ((BigFppfOver.toScheme B S hS).obj E) ∧
      AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) ∧ IsEtale B S hS g ∧
      yoneda.map i ≫ g = f ∧ yoneda.map j ≫ g = d ∧
      ∀ z, z ∈ Set.range (pointsMap B S hS _ (yoneda.map i)) ∨
        z ∈ Set.range (pointsMap B S hS _ (yoneda.map j)) := by
  obtain ⟨E, i, j, hE, e, hi, hj⟩ := exists_affine_coproduct B S hS V D hV hD
  let K : Bool → BigFppfOver B S hS := fun b ↦ cond b V D
  let k : ∀ b, K b ⟶ E := fun b ↦ Bool.rec j i b
  have hk : ∀ b, AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (k b)) := by
    rintro (_ | _)
    · exact hj ▸ inferInstance
    · exact hi ▸ inferInstance
  have hcov (x) : ∃ b y, (BigFppfOver.toScheme B S hS).map (k b) y = x := by
    obtain ⟨x, rfl⟩ := e.hom.homeomorph.surjective x
    obtain ⟨v | d, rfl⟩ := (coprodMk _ _).surjective x
    · exact ⟨true, v, by
        rw [Scheme.Hom.homeomorph_apply, coprodMk_inl, ← Scheme.Hom.comp_apply, hi]⟩
    · exact ⟨false, d, by
        rw [Scheme.Hom.homeomorph_apply, coprodMk_inr, ← Scheme.Hom.comp_apply, hj]⟩
  obtain ⟨g, hg⟩ := exists_yoneda_desc_of_disjoint_cover (BigFppfOver.topology B S hS) K E k
    (fun b ↦ (BigFppfOver.toScheme B S hS).mono_of_mono_map
      (AlgebraicGeometry.IsOpenImmersion.le_monomorphisms _ (hk b)))
    (BigFppfOver.ofArrows_mem_topology k
      (fun b ↦ (flat_and_locallyOfFinitePresentation_of_isOpenImmersion (hk b)).1)
      (fun b ↦ (flat_and_locallyOfFinitePresentation_of_isOpenImmersion (hk b)).2) hcov)
    (by
      rintro (_ | _) (_ | _) h Y a b hab
      exacts [(h rfl).elim, BigFppfOver.bot_mem_topology_of_coprod e hi hj hab.symm,
        BigFppfOver.bot_mem_topology_of_coprod e hi hj hab, (h rfl).elim])
    F hF.isSheaf (fun b ↦ Bool.rec d f b)
  refine ⟨E, i, j, g, hE, hk true, isEtale_of_scheme_openCover B S hS hF g K k hk hcov ?_, hg true,
    hg false, mem_range_pointsMap_or_of_iso_coprod B S hS i j e hi hj⟩
  rintro (_ | _)
  exacts [(hg false).symm ▸ hd, (hg true).symm ▸ hf]

/-- Let `(C ⊆ W, f : V ⟶ W)` be an elementary distinguished square and `g : E ⟶ W` étale, with `E`
covered by the open `V`, over `f`, and by a scheme which maps to `C`.  Then `(C ⊆ W, g)` is an
elementary distinguished square. -/
private theorem isElementaryDistinguishedSquare_of_cover {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    {C : Subfunctor W} {V D E : BigFppfOver B S hS} {f : yoneda.obj V ⟶ W}
    (hsq : IsElementaryDistinguishedSquare B S hS hW C f) {i : V ⟶ E} {j : D ⟶ E}
    {g : yoneda.obj E ⟶ W}
    (hio : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i))
    (hg : IsEtale B S hS g) (hi : yoneda.map i ≫ g = f)
    (hj : Subfunctor.range (yoneda.map j ≫ g) ≤ C)
    (hcov : ∀ z, z ∈ Set.range (pointsMap B S hS _ (yoneda.map i)) ∨
      z ∈ Set.range (pointsMap B S hS _ (yoneda.map j))) :
    IsElementaryDistinguishedSquare B S hS hW C g := by
  refine ⟨isAlgebraicSpace_yoneda B S hS E, hsq.isOpenSubspace, hg, hsq.isClosedComplement, ?_⟩
  have := hsq.isIsoOverComplement
  refine isIso_fromPreimage_of_factorsThrough_open B S hS hW (isAlgebraicSpace_yoneda B S hS E)
    (isClosedSubspace_reducedClosedSubspace B S hS W hW _ hsq.isClosedComplement)
    (isOpenImmersion_yoneda_map B S hS i hio) hi ?_
  rintro _ ⟨v, rfl⟩
  refine (hcov _).resolve_right ?_
  rintro ⟨d, hd⟩
  refine (range_pointsMap_ι_reducedClosedSubspace B S hS W hW _ hsq.isClosedComplement).subset
    ⟨pointsMap B S hS _ (Subfunctor.fromPreimage _ g) v, rfl⟩ ?_
  rw [← pointsMap_comp_apply, Subfunctor.fromPreimage_ι, pointsMap_comp_apply, ← hd,
    ← pointsMap_comp_apply]
  exact ⟨pointsMap B S hS _ (Subfunctor.lift _ hj) d,
    by rw [← pointsMap_comp_apply, Subfunctor.lift_ι]⟩

/-- Let `U` be an open subspace of a Noetherian algebraic space `X`, not all of `X`.  There are an
open subspace `W` which strictly contains `U` and an affine scheme `V` étale over `X` such that `W`
is the union of `U` and the image of `V`, `(U ⊆ W, V ⟶ W)` is an elementary distinguished square,
and `U ×_X V` has dense image in `U`.  The Stacks Project states this for `U` dense in `X`. -/
@[stacks 0F4C]
theorem exists_affine_etale_isElementaryDistinguishedSquare (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (hXnoeth : IsNoetherian B S hS X) (U : Subfunctor X)
    (hU : IsOpenSubspace B S hS U) (hUproper : U ≠ ⊤) :
    ∃ (V : BigFppfOver B S hS) (W : Subfunctor X) (hW : IsOpenSubspace B S hS W) (hUW : U < W)
      (f : yoneda.obj V ⟶ W.toFunctor),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ IsEtale B S hS (f ≫ W.ι) ∧
      (Set.range (pointsMap B S hS W.toFunctor W.ι) = Set.range (pointsMap B S hS U.toFunctor U.ι) ∪
        Set.range (pointsMap B S hS (yoneda.obj V) (f ≫ W.ι))) ∧
      IsElementaryDistinguishedSquare B S hS hW.1
        (Subfunctor.range (Subfunctor.homOfLe hUW.le)) f ∧
      (letI := pointTopology B S hS U.toFunctor
       DenseRange (pointsMap B S hS (pullback U.ι (f ≫ W.ι)) (pullback.fst U.ι (f ≫ W.ι)))) := by
  obtain ⟨V, W, hW, hUW, f, hV, hr, hsq⟩ :=
    exists_affine_isElementaryDistinguishedSquare_of_ne_top hX hXnoeth hU hUproper
  obtain ⟨D, d, hD, hdo, hdd⟩ := exists_dense_affine_openImmersion B S hS X hX hXnoeth U hU
  have hdW : (d ≫ Subfunctor.homOfLe hUW.le) ≫ W.ι = d ≫ U.ι := by
    rw [Category.assoc, Subfunctor.homOfLe_ι]
  have hW' := isEtale_of_isOpenImmersion B S hS hW.2
  have hde := isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS D) hW.1 hX _ _ W.ι
    (isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hdo)
      (isEtale_of_isOpenImmersion B S hS hU.2)) hW' hdW
  obtain ⟨E, i, j, g, hE, hio, hg, hi, hj, hcov⟩ :=
    exists_affine_isEtale_desc hW.1 hV hD hsq.isEtale hde
  refine ⟨E, W, hW, hUW, g, hE, isEtale_comp B S hS hg hW', ?_,
    isElementaryDistinguishedSquare_of_cover hW.1 hsq hio hg hi
      (by rw [hj]; exact Subfunctor.range_comp_le _ _) hcov,
    denseRange_pullback_fst_of_lift B S hS hU.1 U.ι (g ≫ W.ι) d (yoneda.map j)
      (by rw [reassoc_of% hj, Subfunctor.homOfLe_ι]) hdd⟩
  refine Set.Subset.antisymm (hr.subset.trans (Set.union_subset_union_right _ ?_))
    (Set.union_subset (hr ▸ Set.subset_union_left) ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨pointsMap B S hS _ (yoneda.map i) v, by rw [← pointsMap_comp_apply, reassoc_of% hi]⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨pointsMap B S hS _ g v, (pointsMap_comp_apply B S hS g W.ι v).symm⟩

end AlgebraicGeometry.Space
