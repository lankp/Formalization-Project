/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleEnlargementOfOpen/SquareAndCoproductCovers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.Strata
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseAffineOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOpenEmbedding

/-!
# Elementary distinguished squares from étale charts, and coverings by a coproduct

## Main results

* `AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_isIso_pullback_fst`: an étale chart of
  an open subspace which is an isomorphism over the part off `U` gives an elementary distinguished
  square
* `AlgebraicGeometry.BigFppfOver.ofArrows_mem_topology`,
  `AlgebraicGeometry.BigFppfOver.bot_mem_topology_of_coprod`: a jointly surjective family of flat
  morphisms of finite presentation is a covering, and the two summands of a coproduct are disjoint
* `AlgebraicGeometry.Space.isEtale_of_scheme_openCover`: a morphism from a scheme to an algebraic
  space is étale if it is so on an open covering

## References

* [Stacks Project, Tag 0F4C](https://stacks.math.columbia.edu/tag/0F4C)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

section Square

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y Y' Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `A ⊆ X` be an open and `T ⊆ A` a closed subspace.  A morphism from a reduced algebraic space
to `X` whose points lie in `T` factors through `T`. -/
private theorem exists_comp_ι_comp_ι_eq (hX : IsAlgebraicSpace B S hS X) {A : Subfunctor X}
    (hA : IsOpenSubspace B S hS A) {T : Subfunctor A.toFunctor} (hT : IsClosedSubspace B S hS T)
    (hZ : IsAlgebraicSpace B S hS Z)
    (hZr : HasEtaleLocalProperty B S hS Z (fun Y : Scheme.{u} ↦ IsReduced Y)) {z : Z ⟶ X}
    (hz : Set.range (pointsMap B S hS Z z) ⊆ Set.range (pointsMap B S hS _ (T.ι ≫ A.ι))) :
    ∃ b : Z ⟶ T.toFunctor, b ≫ T.ι ≫ A.ι = z := by
  obtain ⟨a, ha⟩ := (factorsThrough_openSubspace_iff_points B S hS hX hZ A hA z).2 (hz.trans (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, (pointsMap_comp_apply B S hS T.ι A.ι t).symm⟩))
  obtain ⟨b, hb⟩ := (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hA.1 hZ T hT hZr
    a).2 (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := hz ⟨x, rfl⟩
      refine ⟨t, pointsMap_injective_of_mono B S hS A.ι ?_⟩
      rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, ha, ht])
  exact ⟨b, by rw [reassoc_of% hb, ha]⟩

/-- Let `f : Y ⟶ A` be an isomorphism over `t : T ⟶ A`, and `j : Y' ⟶ Y` an open immersion.  A
morphism `b : Z ⟶ T` whose image in `A` lies in that of `Y'` gives a morphism `Z ⟶ Y'` over `A`. -/
private theorem exists_comp_eq_of_isIso_pullback_fst {A T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) {t : T ⟶ A} {f : Y ⟶ A}
    [IsIso (pullback.fst t f)] {j : Y' ⟶ Y} (hj : IsOpenImmersion B S hS j) {b : Z ⟶ T}
    (hb : ∀ z, pointsMap B S hS Z (b ≫ t) z ∈ Set.range (pointsMap B S hS Y' (j ≫ f))) :
    ∃ g : Z ⟶ Y', g ≫ j = b ≫ inv (pullback.fst t f) ≫ pullback.snd t f := by
  refine factorsThrough_isOpenImmersion B S hS hY hZ j hj _ ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨v, hv⟩ := hb z
  obtain ⟨r, hr₁, hr₂⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback t f)
    (pointsMap B S hS Z b z) (pointsMap B S hS Y' j v)
    (by rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, hv])
  refine ⟨v, ?_⟩
  rw [pointsMap_comp_apply, pointsMap_comp_apply, ← hr₁, ← pointsMap_comp_apply _ _ _ _ _ r,
    IsIso.hom_inv_id, pointsMap_id, id, hr₂]

/-- Let the first projection of `T ×_A Y` be an isomorphism.  A pair of morphisms `c : N ⟶ T` and
`y : N ⟶ Y` over `A` is determined by `c`. -/
private theorem comp_inv_fst_comp_snd {C : Type*} [Category C] [HasPullbacks C] {T A Y N : C}
    {t : T ⟶ A} {f : Y ⟶ A} [IsIso (pullback.fst t f)] {c : N ⟶ T} {y : N ⟶ Y}
    (h : c ≫ t = y ≫ f) : c ≫ inv (pullback.fst t f) ≫ pullback.snd t f = y := by
  have : c ≫ inv (pullback.fst t f) = pullback.lift c y h := by
    rw [IsIso.comp_inv_eq, pullback.lift_fst]
  rw [← Category.assoc, this, pullback.lift_snd]

/-- Let `A` and `W` be open subspaces of `X`, `T ⊆ A` closed, `f : Y ⟶ A` an isomorphism over `T`,
`j : Y' ⟶ Y` an open immersion and `f' : Y' ⟶ W` a morphism over `X`.  Then `f'` is an isomorphism
over every reduced closed subspace of `W` whose points lie in `T` and in the image of `Y'`. -/
private theorem isIso_fromPreimage_of_isIso_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {A W : Subfunctor X} (hA : IsOpenSubspace B S hS A)
    {T : Subfunctor A.toFunctor} (hT : IsClosedSubspace B S hS T) {f : Y ⟶ A.toFunctor}
    [IsIso (pullback.fst T.ι f)] {j : Y' ⟶ Y} (hj : IsOpenImmersion B S hS j)
    {f' : Y' ⟶ W.toFunctor}
    (hfac : f' ≫ W.ι = j ≫ f ≫ A.ι) {Z : Subfunctor W.toFunctor} (hZ : IsClosedSubspace B S hS Z)
    (hZr : HasEtaleLocalProperty B S hS Z.toFunctor (fun Y : Scheme.{u} ↦ IsReduced Y))
    (hZT : Set.range (pointsMap B S hS _ (Z.ι ≫ W.ι)) ⊆
      Set.range (pointsMap B S hS _ (T.ι ≫ A.ι)))
    (hZY : Set.range (pointsMap B S hS _ (Z.ι ≫ W.ι)) ⊆
      Set.range (pointsMap B S hS _ (f' ≫ W.ι))) : IsIso (Z.fromPreimage f') := by
  obtain ⟨b, hb⟩ := exists_comp_ι_comp_ι_eq hX hA hT hZ.1 hZr hZT
  have : Mono j := mono_of_isOpenImmersion B S hS j hj
  obtain ⟨g, hg⟩ := exists_comp_eq_of_isIso_pullback_fst hY hZ.1 (f := f) hj (b := b) (fun z ↦ by
    obtain ⟨v, hv⟩ := hZY ⟨z, rfl⟩
    refine ⟨v, pointsMap_injective_of_mono B S hS A.ι ?_⟩
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Category.assoc, ← hfac, hv, Category.assoc,
      hb])
  have hgf : g ≫ f' = Z.ι := by
    rw [← cancel_mono W.ι, Category.assoc, hfac, reassoc_of% hg, ← pullback.condition_assoc,
      IsIso.inv_hom_id_assoc, hb]
  refine isIso_fromPreimage_of_section f' Z g hgf ?_
  rw [← cancel_mono j, Category.assoc, hg, ← Category.assoc]
  refine comp_inv_fst_comp_snd ?_
  rw [← cancel_mono A.ι, Category.assoc, Category.assoc, hb, Category.assoc, Category.assoc, ← hfac,
    ← Category.assoc, ← Category.assoc, Subfunctor.fromPreimage_ι]

/-- For open subspaces `U ⊆ W` of `X`, a point of `W` off the copy of `U` in `W` is not a point of
`U`. -/
private theorem pointsMap_ι_notMem_range {U W : Subfunctor X} (hUW : U ≤ W)
    {w : points B S hS W.toFunctor}
    (hw : w ∉ Set.range (pointsMap B S hS _ (Subfunctor.range (Subfunctor.homOfLe hUW)).ι)) :
    pointsMap B S hS _ W.ι w ∉ Set.range (pointsMap B S hS _ U.ι) := by
  rintro ⟨v, hv⟩
  refine hw ⟨pointsMap B S hS _ (Subfunctor.toRange (Subfunctor.homOfLe hUW)) v,
    pointsMap_injective_of_mono B S hS W.ι ?_⟩
  rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, ← Category.assoc, Subfunctor.toRange_ι,
    Subfunctor.homOfLe_ι, hv]

/-- Let `U ⊆ W` and `A` be open subspaces of `X`, and `T` a closed subspace of `A` which contains
the points of `A` off `U`.  Let `f : Y ⟶ A` be étale and an isomorphism over `T`, `Y' ⊆ Y` open, and
`f' : Y' ⟶ W` a morphism over `X` such that `W` is covered by `U` and `Y'`.  Then `(U ⊆ W, f')` is
an elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_of_isIso_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hY' : IsAlgebraicSpace B S hS Y') {U A W : Subfunctor X}
    (hU : IsOpenSubspace B S hS U) (hA : IsOpenSubspace B S hS A) (hW : IsOpenSubspace B S hS W)
    (hUW : U ≤ W) {T : Subfunctor A.toFunctor} (hT : IsClosedSubspace B S hS T)
    {f : Y ⟶ A.toFunctor} (hf : IsEtale B S hS f) {j : Y' ⟶ Y} (hj : IsOpenImmersion B S hS j)
    {f' : Y' ⟶ W.toFunctor} (hfac : f' ≫ W.ι = j ≫ f ≫ A.ι)
    (hcover : Set.range (pointsMap B S hS _ W.ι) =
      Set.range (pointsMap B S hS _ U.ι) ∪ Set.range (pointsMap B S hS _ (f' ≫ W.ι)))
    (hstratum : Set.range (pointsMap B S hS _ A.ι) \ Set.range (pointsMap B S hS _ U.ι) ⊆
      Set.range (pointsMap B S hS _ (T.ι ≫ A.ι))) [IsIso (pullback.fst T.ι f)] :
    IsElementaryDistinguishedSquare B S hS hW.1 (Subfunctor.range (Subfunctor.homOfLe hUW)) f' := by
  have hC := isOpenSubspace_of_le B S hS U W hU hUW
  have hcl := (isOpenEmbedding_pointsMap B S hS _ hC.2).isOpen_range.isClosed_compl
  have hZ (z) : pointsMap B S hS _ ((reducedClosedSubspace B S hS _ hW.1 _ hcl).ι ≫ W.ι) z ∉
      Set.range (pointsMap B S hS _ U.ι) := by
    rw [pointsMap_comp_apply]
    exact pointsMap_ι_notMem_range hUW
      ((range_pointsMap_ι_reducedClosedSubspace B S hS _ hW.1 _ hcl).subset ⟨z, rfl⟩)
  have hZY : Set.range (pointsMap B S hS _ ((reducedClosedSubspace B S hS _ hW.1 _ hcl).ι ≫ W.ι)) ⊆
      Set.range (pointsMap B S hS _ (f' ≫ W.ι)) := by
    rintro _ ⟨z, rfl⟩
    exact (hcover.subset ⟨_, (pointsMap_comp_apply B S hS _ W.ι z).symm⟩).resolve_left (hZ z)
  refine ⟨hY', hC, isEtale_of_isEtale_over B S hS hY' hW.1 hX f' _ W.ι
      (isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hj)
        (isEtale_comp B S hS hf (isEtale_of_isOpenImmersion B S hS hA.2)))
      (isEtale_of_isOpenImmersion B S hS hW.2) hfac, hcl, ?_⟩
  refine isIso_fromPreimage_of_isIso_pullback_fst hX hY hA hT hj hfac
    (isClosedSubspace_reducedClosedSubspace B S hS _ hW.1 _ hcl)
    (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS _ hW.1 _ hcl) ?_ hZY
  rintro _ ⟨z, rfl⟩
  obtain ⟨v, hv⟩ := hZY ⟨z, rfl⟩
  exact hstratum ⟨⟨pointsMap B S hS _ (j ≫ f) v, by
    rw [← pointsMap_comp_apply, Category.assoc, ← hfac, hv]⟩, hZ z⟩

end Square

/-- A family of morphisms of the big fppf site over `S` whose family of schemes is an fppf covering
generates a covering sieve. -/
private lemma sieve_mem_of_fppf
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V : AlgebraicGeometry.BigFppfOver B S hS} (E : PreZeroHypercover.{u + 1} V)
    (hE : (E.map (AlgebraicGeometry.BigFppfOver.toScheme B S hS)).presieve₀ ∈
      Scheme.fppfPrecoverage ((AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)) :
    E.sieve₀ ∈ AlgebraicGeometry.BigFppfOver.topology B S hS V := by
  let D := E.map (Over.forget (B.obj hS))
  have hD : AlgebraicGeometry.IsFppfCovering ⟨V.left, D⟩ := by
    rw [AlgebraicGeometry.IsFppfCovering, Precoverage.mem_comap_iff,
      ← PreZeroHypercover.presieve₀_map]
    exact hE
  obtain ⟨⟨T', D'⟩, hD', ht, heq⟩ := B.fppf_has_representative ⟨V.left, D⟩ hD
  cases ht
  obtain ⟨_, ⟨β, hX, hf⟩⟩ := heq
  have hle : D'.sieve₀ ≤ D.sieve₀ := by
    rw [Sieve.generate_le_iff]
    rintro Z f ⟨i⟩
    rw [hf i]
    exact D.sieve₀.downward_closed (D.sieve₀_f (β i)) (eqToHom (hX i))
  have hD'top : D'.sieve₀ ∈ B.topology V.left :=
    Precoverage.generate_mem_toGrothendieck
      (show D'.presieve₀ ∈ B.precoverage V.left from ⟨D', rfl, hD'⟩)
  apply (B.topology.mem_over_iff E.sieve₀).mpr
  change Sieve.overEquiv V (Sieve.ofArrows E.X E.f) ∈ _
  rw [Sieve.overEquiv_ofArrows]
  exact B.topology.superset_covering hle hD'top

/-- The empty sieve covers an object whose scheme is empty. -/
private lemma bot_mem_of_isEmpty
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (V : AlgebraicGeometry.BigFppfOver B S hS)
    [IsEmpty ((AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)] :
    ⊥ ∈ AlgebraicGeometry.BigFppfOver.topology B S hS V := by
  let E : PreZeroHypercover.{u + 1} V :=
    { I₀ := PEmpty, X := PEmpty.elim, f := fun i ↦ i.elim }
  have he : (E.map (AlgebraicGeometry.BigFppfOver.toScheme B S hS)).presieve₀ ∈
      Scheme.fppfPrecoverage ((AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V) := by
    rw [PreZeroHypercover.presieve₀, Scheme.fppfPrecoverage,
      Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x ↦ isEmptyElim x, fun i ↦ PEmpty.elim i⟩
  simpa [E, PreZeroHypercover.sieve₀, Sieve.ofArrows, Presieve.ofArrows_of_isEmpty] using
    sieve_mem_of_fppf B S hS E he

/-- The images of the two coproduct inclusions of schemes are disjoint. -/
private theorem coprod_inl_apply_ne_inr_apply {X Y : Scheme.{u}} (x : X) (y : Y) :
    (coprod.inl : X ⟶ X ⨿ Y) x ≠ (coprod.inr : Y ⟶ X ⨿ Y) y := fun h ↦ by
  have h' : (Sum.inl x : X ⊕ Y) = Sum.inr y :=
    (coprodMk X Y).injective (by simpa only [coprodMk_inl, coprodMk_inr] using h)
  cases h'

/-- A finite family of flat morphisms locally of finite presentation in the big fppf site over `S`
which is jointly surjective generates a covering sieve. -/
theorem _root_.AlgebraicGeometry.BigFppfOver.ofArrows_mem_topology {B : BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S} {I : Type} {E : BigFppfOver B S hS}
    {K : I → BigFppfOver B S hS}
    (k : ∀ b, K b ⟶ E) (hf : ∀ b, Flat ((BigFppfOver.toScheme B S hS).map (k b)))
    (hp : ∀ b, LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map (k b)))
    (hk : ∀ x, ∃ b y, (BigFppfOver.toScheme B S hS).map (k b) y = x) :
    Sieve.ofArrows K k ∈ BigFppfOver.topology B S hS E := by
  let C : PreZeroHypercover.{u + 1} E :=
    { I₀ := ULift.{u + 1} I, X := fun b ↦ K b.down, f := fun b ↦ k b.down }
  have hC : (C.map (BigFppfOver.toScheme B S hS)).presieve₀ ∈
      Scheme.fppfPrecoverage ((BigFppfOver.toScheme B S hS).obj E) := by
    rw [PreZeroHypercover.presieve₀, Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun b ↦ ⟨hf b.down, hp b.down⟩⟩
    obtain ⟨b, y, hy⟩ := hk x
    exact ⟨⟨b⟩, y, hy⟩
  have hc := sieve_mem_of_fppf B S hS C hC
  have heq : C.sieve₀ = Sieve.ofArrows K k := by
    apply le_antisymm <;> rw [Sieve.generate_le_iff]
    · rintro Z f ⟨b⟩
      exact Sieve.ofArrows_mk K k b.down
    · rintro Z f ⟨b⟩
      exact C.sieve₀_f ⟨b⟩
  rwa [heq] at hc

/-- Let `E` be a coproduct of `A` and `D` in the big fppf site over `S`.  An object with morphisms
to `A` and `D` over `E` is covered by the empty sieve. -/
theorem _root_.AlgebraicGeometry.BigFppfOver.bot_mem_topology_of_coprod {B : BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S} {A D E Y : BigFppfOver B S hS} {i : A ⟶ E} {j : D ⟶ E}
    (e : ((BigFppfOver.toScheme B S hS).obj A ⨿ (BigFppfOver.toScheme B S hS).obj D) ≅
      (BigFppfOver.toScheme B S hS).obj E)
    (hi : coprod.inl ≫ e.hom = (BigFppfOver.toScheme B S hS).map i)
    (hj : coprod.inr ≫ e.hom = (BigFppfOver.toScheme B S hS).map j) {a : Y ⟶ A} {d : Y ⟶ D}
    (h : a ≫ i = d ≫ j) : ⊥ ∈ BigFppfOver.topology B S hS Y := by
  have : IsEmpty ((BigFppfOver.toScheme B S hS).obj Y) := by
    refine ⟨fun y ↦ ?_⟩
    have hy := congrArg (fun f ↦ (BigFppfOver.toScheme B S hS).map f y) h
    simp only [Functor.map_comp, ← hi, ← hj, Scheme.Hom.comp_apply] at hy
    exact coprod_inl_apply_ne_inr_apply _ _ (e.hom.homeomorph.injective (by
      simpa only [Scheme.Hom.homeomorph_apply] using hy))
  exact bot_mem_of_isEmpty B S hS Y

/-- An étale morphism from a scheme to a presheaf is relatively representable by étale morphisms. -/
private theorem relative_etale_of_isEtale
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {E : AlgebraicGeometry.BigFppfOver B S hS}
    {X : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : yoneda.obj E ⟶ X) (hf : AlgebraicGeometry.Space.IsEtale B S hS f) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (AlgebraicGeometry.BigFppfOver.toScheme B S hS)).presheaf f := by
  let T := AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  let : P.IsStableUnderBaseChange := etale_inverseImage_isStableUnderBaseChange B S hS
  have hid : P.presheaf (𝟙 (yoneda.obj E)) := by
    rw [← yoneda.map_id]
    apply MorphismProperty.relative_map
    change Etale (T.map (𝟙 E))
    rw [T.map_id]
    infer_instance
  simpa using hf E (𝟙 _) hid

/-- A morphism which is relatively representable by étale morphisms is étale. -/
private theorem isEtale_of_relative_etale
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F X : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ X)
    (hf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (AlgebraicGeometry.BigFppfOver.toScheme B S hS)).presheaf f) :
    AlgebraicGeometry.Space.IsEtale B S hS f := by
  let T := AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  let : P.IsStableUnderComposition := MorphismProperty.IsStableUnderComposition.inverseImage T
  let : P.presheaf.IsStableUnderComposition := MorphismProperty.relative_isStableUnderComposition P
  intro A g hg
  exact MorphismProperty.comp_mem P.presheaf g f hg hf

/-- The base change of a family of open immersions which covers `E` along a morphism `a : R ⟶ E`, as
an open covering of the scheme of `R`. -/
private noncomputable def pullbackOpenCover {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S}
    {E R : BigFppfOver B S hS} {I : Type*} {A : I → BigFppfOver B S hS} (j : ∀ i, A i ⟶ E)
    (hj : ∀ i, AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i)))
    (hcover : ∀ x, ∃ i a, (BigFppfOver.toScheme B S hS).map (j i) a = x) (a : R ⟶ E) :
    ((BigFppfOver.toScheme B S hS).obj R).OpenCover where
  I₀ := I
  X i := (BigFppfOver.toScheme B S hS).obj (pullback a (j i))
  f i := (BigFppfOver.toScheme B S hS).map (pullback.fst a (j i))
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsOpenImmersion)
      ((IsPullback.of_hasPullback a (j i)).map (BigFppfOver.toScheme B S hS)).flip (hj i)⟩
    obtain ⟨i, y, hy⟩ := hcover ((BigFppfOver.toScheme B S hS).map a x)
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
      ((IsPullback.of_hasPullback a (j i)).map (BigFppfOver.toScheme B S hS)) x y hy.symm
    exact ⟨i, z, hz⟩

/-- A morphism from a scheme to an algebraic space is étale if its restrictions to the members of an
open covering are. -/
theorem isEtale_of_scheme_openCover (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {E : BigFppfOver B S hS} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (f : yoneda.obj E ⟶ X) {I : Type*} (A : I → BigFppfOver B S hS) (j : ∀ i, A i ⟶ E)
    (hj : ∀ i, AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i)))
    (hcover : ∀ x, ∃ i a, (BigFppfOver.toScheme B S hS).map (j i) a = x)
    (hf : ∀ i, IsEtale B S hS (yoneda.map (j i) ≫ f)) : IsEtale B S hS f := by
  let T := BigFppfOver.toScheme B S hS
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  let : P.IsStableUnderBaseChange := etale_inverseImage_isStableUnderBaseChange B S hS
  let : HasBinaryProducts (BigFppfOver B S hS) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hr : yoneda.relativelyRepresentable f :=
    Functor.relativelyRepresentable.of_diag hX.diagonal_representable f
  refine isEtale_of_relative_etale B S hS f
    (MorphismProperty.relative_of_snd (P := P) hr fun Q g ↦ ?_)
  have hs : IsPullback (yoneda.map (hr.fst' g)) (yoneda.map (hr.snd g)) f g := by
    rw [Functor.relativelyRepresentable.map_fst']
    exact hr.isPullback g
  change Etale (T.map (hr.snd g))
  let : HasRingHomProperty (@Etale.{u}) RingHom.Etale := inferInstance
  let : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  refine IsZariskiLocalAtSource.of_openCover (P := @Etale)
    (pullbackOpenCover j hj hcover (hr.fst' g)) fun i ↦ ?_
  have hisq : IsPullback (yoneda.map (pullback.snd (hr.fst' g) (j i)))
      (yoneda.map (pullback.fst (hr.fst' g) (j i) ≫ hr.snd g)) (yoneda.map (j i) ≫ f) g := by
    rw [Functor.map_comp]
    exact ((IsPullback.of_hasPullback (hr.fst' g) (j i)).flip.map yoneda).paste_vert hs
  have hh : Etale (T.map (pullback.fst (hr.fst' g) (j i) ≫ hr.snd g)) :=
    (relative_etale_of_isEtale B S hS _ (hf i)).property g _ _ hisq
  rw [Functor.map_comp] at hh
  exact hh

end AlgebraicGeometry.Space
