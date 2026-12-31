/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Quotients/CoveringMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.PreEquivalenceRelation
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition

/-!
# The canonical map to a quotient algebraic space

Let `j : R ⟶ U ×_Z U` be an equivalence relation of algebraic spaces whose quotient sheaf `U/R` is
an algebraic space.  Then `R = U ×_{U/R} U`, and `U ⟶ U/R` is surjective.  It is flat, or locally of
finite presentation, if the target map `R ⟶ U` is ([Stacks, Tag 06PG]).

## Main results

* `AlgebraicGeometry.Space.isPullback_toQuotientSheaf`: `R = U ×_{U/R} U`.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_toQuotientSheaf`: a property of morphisms that is
  local for the étale and at the target for the fpqc topology passes from `R ⟶ U` to `U ⟶ U/R`.
* `AlgebraicGeometry.Space.isSurjective_toQuotientSheaf`,
  `AlgebraicGeometry.Space.isFlat_toQuotientSheaf`,
  `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_toQuotientSheaf`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06PG, 06PH
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {site : BigFppfSite.{u}} {S : Scheme.{u}} {hS : site.Contains S}

variable {Z : (BigFppfOver site S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}

/-- **Stacks 06PG.** The canonical map from `U` to the quotient sheaf of a pre-relation is
surjective. -/
@[stacks 06PG "surjectivity",
  stacks 06PH "surjectivity of the quotient map, for an arbitrary pre-relation"]
theorem isSurjective_toQuotientSheaf (j : PreRelation R U) :
    IsSurjective site S hS (toQuotientSheaf j) := by
  intro x
  induction x using Quot.inductionOn with
  | h p =>
    have := isLocallySurjective_toQuotientSheaf j
    have hp : Presheaf.imageSieve (toQuotientSheaf j) p.value ∈
        BigFppfOver.topology site S hS p.siteObject :=
      Presheaf.imageSieve_mem _ (toQuotientSheaf j) p.value
    obtain ⟨V, g, ⟨a, hva⟩, z, -⟩ :=
      BigFppfOver.exists_mem_arrows_mem_range site S hS hp (IsLocalRing.closedPoint p.carrier)
    obtain ⟨κ, _, hκ, ρ, -⟩ := exists_fieldSpec_at_point site
      (X := (BigFppfOver.toScheme site S hS).obj V) V.left.2 z
    let i : site.obj hκ ⟶ V.left := ⟨ρ⟩
    let r : BigFppfOver site S hS := Over.mk (i ≫ V.hom)
    let i' : r ⟶ V := Over.homMk i
    refine ⟨FieldValuedPoint.class site S hS U.left
      { carrier := κ
        contained := hκ
        toBase := ρ ≫ site.inclusion.map V.hom
        value := U.left.map i'.op a }, ?_⟩
    rw [pointsMap_class]
    apply FieldValuedPoint.class_eq_class_of_hasCommonExtension
    refine ⟨_, FieldValuedPoint.dominates_refl _ _ _ _ _, i' ≫ g, ?_⟩
    have h := ConcreteCategory.congr_hom ((quotientSheaf j).obj.map_comp g.op i'.op) p.value
    refine (h.trans (congrArg ((quotientSheaf j).obj.map i'.op) hva.symm)).trans ?_
    exact (NatTrans.naturality_apply (toQuotientSheaf j) i'.op a).symm

/-! ### The relation as the fibre square of the quotient map -/

/-- For an equivalence relation `R` on `U`, where `R` and `U` are fppf sheaves, `R = U ×_{U/R} U`.
-/
theorem isPullback_toQuotientSheaf (j : PreRelation R U)
    (hj : CategoryTheory.IsEquivalenceRelation j.target j.source)
    (hR : Presheaf.IsSheaf (BigFppfOver.topology site S hS) R.left)
    (hU : Presheaf.IsSheaf (BigFppfOver.topology site S hS) U.left) :
    IsPullback j.source.left j.target.left (toQuotientSheaf j) (toQuotientSheaf j) := by
  let J := BigFppfOver.topology site S hS
  obtain ⟨_, hpre⟩ :=
    (isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mp hj
  let lift := pullback.lift j.source.left j.target.left (target_comp_toQuotientSheaf j).symm
  have hlift : Mono lift := ⟨fun a b hab ↦ j.hom_ext_of_mono
    (by simpa only [lift, Category.assoc, pullback.lift_snd] using hab =≫ pullback.snd _ _)
    (by simpa only [lift, Category.assoc, pullback.lift_fst] using hab =≫ pullback.fst _ _)⟩
  let liftSheaf : (⟨R.left, hR⟩ : Sheaf J (Type u)) ⟶
      ⟨pullback (toQuotientSheaf j) (toQuotientSheaf j),
        Presheaf.isSheaf_pullback J (toQuotientSheaf j) (toQuotientSheaf j) hU hU
          (quotientSheaf j).property⟩ :=
    ⟨lift⟩
  have _ : Presheaf.IsLocallySurjective J lift :=
    isLocallySurjective_pullbackLift_toQuotientSheaf j hpre
  have _ : Presheaf.IsLocallyInjective J lift :=
    Presheaf.isLocallyInjective_of_injective J lift (fun T ↦
      (CategoryTheory.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app lift).mp hlift T))
  have _ : IsIso liftSheaf :=
    (Sheaf.isLocallyBijective_iff_isIso liftSheaf).mp ⟨inferInstance, inferInstance⟩
  have _ : IsIso lift := (sheafToPresheaf J (Type u)).map_isIso liftSheaf
  exact IsPullback.of_iso_pullback ⟨(target_comp_toQuotientSheaf j).symm⟩
    (asIso lift) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-! ### Étale-local properties of the quotient map -/

/-- Let `Y = X ×_V W` for schemes `V` and `W`, and let `a : A ⟶ X` be an étale chart.  If `Y ⟶ W`
has the property `P` on every étale chart, then the base change `A ×_V W ⟶ W` has it. -/
private theorem holdsOnEveryEtaleChart_pullbackSnd_of_isPullback
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X Y : (BigFppfOver site S hS)ᵒᵖ ⥤ Type u} {A V W : BigFppfOver site S hS}
    {f : X ⟶ yoneda.obj V} {m : Y ⟶ X} {n : Y ⟶ yoneda.obj W} {k : W ⟶ V}
    (sq : IsPullback m n f (yoneda.map k))
    (hn : HoldsOnEveryEtaleChart site S hS P n)
    (a : yoneda.obj A ⟶ X) (h : A ⟶ V)
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme site S hS)).presheaf a)
    (comm : yoneda.map h = a ≫ f) :
    P (pullback.snd ((BigFppfOver.toScheme site S hS).map h)
      ((BigFppfOver.toScheme site S hS).map k)) := by
  let T := BigFppfOver.toScheme site S hS
  let E := MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) T
  have : E.presheaf.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
  let r := pullback.fst h k
  let s := pullback.snd h k
  let p : yoneda.obj (pullback h k) ⟶ Y :=
    sq.lift (yoneda.map r ≫ a) (yoneda.map s)
      (by rw [Category.assoc, ← comm, ← yoneda.map_comp, pullback.condition, yoneda.map_comp])
  have hp₂ : p ≫ n = yoneda.map s := sq.lift_snd _ _ _
  have houter : IsPullback (p ≫ n) (yoneda.map r) (yoneda.map k) (a ≫ f) := by
    rw [hp₂, ← comm]
    exact ((IsPullback.of_hasPullback h k).map yoneda).flip
  have hchart : E.presheaf p :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (houter.of_right (sq.lift_fst _ _ _) sq.flip).flip ha
  have hid : E.presheaf (𝟙 (yoneda.obj W)) := presheaf_etale_of_iso site S hS (Iso.refl _)
  have hsq := (IsPullback.of_hasPullback h k).map T
  let e := (IsPullback.of_hasPullback (T.map h) (T.map k)).isoIsPullback _ _ hsq
  have he : e.hom ≫ T.map s = pullback.snd (T.map h) (T.map k) :=
    (IsPullback.of_hasPullback (T.map h) (T.map k)).isoIsPullback_hom_snd _ _ hsq
  exact he ▸ (P.cancel_left_of_respectsIso e.hom (T.map s)).mpr
    (hn (pullback h k) W p (𝟙 _) s hchart hid (by simpa using hp₂.symm))

/-- Let `b` be a chart of `U/R` over `V` and `a` an étale chart of `U ×_{U/R} V`.  Along a morphism
`k : W ⟶ V` over which `b` lifts to `U`, the base change of `a` to `W` has every property that the
target map of the relation has on every étale chart. -/
private theorem holdsOnEveryEtaleChart_pullbackSnd_of_mem_imageSieve (j : PreRelation R U)
    (hR : IsAlgebraicSpace site S hS R.left) (hU : IsAlgebraicSpace site S hS U.left)
    (hpull : IsPullback j.source.left j.target.left (toQuotientSheaf j) (toQuotientSheaf j))
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hbc : MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces site S hS⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart site S hS P f.hom))
    (ht : HoldsOnEveryEtaleChart site S hS P j.target.left)
    {A V W : BigFppfOver site S hS} {b : yoneda.obj V ⟶ (quotientSheaf j).obj}
    (a : yoneda.obj A ⟶ pullback (toQuotientSheaf j) b)
    (haE : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme site S hS)).presheaf a)
    {h : A ⟶ V} (hh : yoneda.map h = a ≫ pullback.snd (toQuotientSheaf j) b) {k : W ⟶ V}
    (hk : Presheaf.imageSieve (toQuotientSheaf j) (yonedaEquiv b) k) :
    P (pullback.snd ((BigFppfOver.toScheme site S hS).map h)
      ((BigFppfOver.toScheme site S hS).map k)) := by
  obtain ⟨l, hl⟩ := hk
  let lift : yoneda.obj W ⟶ U.left := yonedaEquiv.symm l
  have hlift : lift ≫ toQuotientSheaf j = yoneda.map k ≫ b := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality, yonedaEquiv_comp]
    simpa only [lift, Equiv.apply_symm_apply] using hl
  let Rsp : AlgebraicSpaces site S hS := ⟨R.left, hR⟩
  let Usp : AlgebraicSpaces site S hS := ⟨U.left, hU⟩
  let Wsp : AlgebraicSpaces site S hS := ⟨yoneda.obj W, isAlgebraicSpace_yoneda site S hS W⟩
  let tsp : Rsp ⟶ Usp := ObjectProperty.homMk j.target.left
  let lsp : Wsp ⟶ Usp := ObjectProperty.homMk lift
  have hbase : HoldsOnEveryEtaleChart site S hS P (pullback.snd j.target.left lift) :=
    hbc.of_isPullback (AlgebraicSpaces.isPullback_fiberProduct site S hS tsp lsp) ht
  have hsq : IsPullback
      (pullback.fst j.target.left lift ≫ j.source.left)
      (pullback.snd j.target.left lift) (toQuotientSheaf j) (yoneda.map k ≫ b) := by
    rw [← hlift]
    exact (IsPullback.of_hasPullback j.target.left lift).paste_horiz hpull
  let m := pullback.lift
    (pullback.fst j.target.left lift ≫ j.source.left)
    (pullback.snd j.target.left lift ≫ yoneda.map k)
    (by simpa only [Category.assoc] using hsq.w)
  have hsq' : IsPullback m (pullback.snd j.target.left lift)
      (pullback.snd (toQuotientSheaf j) b) (yoneda.map k) := by
    have houter : IsPullback (m ≫ pullback.fst (toQuotientSheaf j) b)
        (pullback.snd j.target.left lift) (toQuotientSheaf j) (yoneda.map k ≫ b) := by
      simpa only [m, pullback.lift_fst] using hsq
    exact houter.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ b)
  exact holdsOnEveryEtaleChart_pullbackSnd_of_isPullback P hsq' hbase a h haE hh

/-- Let `P` be a property of morphisms of schemes that is local at the target for the fpqc topology
and stable under base change on algebraic spaces, `b` a chart `V ⟶ U/R` and `a` an étale chart `A ⟶
U ×_{U/R} V`.  If the target map of the relation has `P` on every étale chart, then the morphism `A
⟶ V` has `P`. -/
private theorem toScheme_map_of_comp_pullbackSnd_toQuotientSheaf (j : PreRelation R U)
    (hj : CategoryTheory.IsEquivalenceRelation j.target j.source)
    (hR : IsAlgebraicSpace site S hS R.left) (hU : IsAlgebraicSpace site S hS U.left)
    (P : MorphismProperty Scheme.{u}) [P.IsLocalAtTarget Scheme.fpqcPrecoverage]
    (hbc : MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces site S hS⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart site S hS P f.hom))
    (ht : HoldsOnEveryEtaleChart site S hS P j.target.left)
    {A V : BigFppfOver site S hS} {b : yoneda.obj V ⟶ (quotientSheaf j).obj}
    (a : yoneda.obj A ⟶ pullback (toQuotientSheaf j) b)
    (haE : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme site S hS)).presheaf a)
    {h : A ⟶ V} (hh : yoneda.map h = a ≫ pullback.snd (toQuotientSheaf j) b) :
    P ((BigFppfOver.toScheme site S hS).map h) := by
  have := isLocallySurjective_toQuotientSheaf j
  obtain ⟨E, hE, hle⟩ := exists_overCovering_refining_sieve site S hS (U := V)
    (Presheaf.imageSieve_mem (BigFppfOver.topology site S hS) (toQuotientSheaf j) (yonedaEquiv b))
  have hcov : ((E.map (BigFppfOver.forget site S hS)).map site.inclusion).presieve₀ ∈
      Scheme.fppfPrecoverage ((BigFppfOver.toScheme site S hS).obj V) := by
    simpa [AlgebraicGeometry.IsFppfCovering, Scheme.fppfPrecoverage,
      PreZeroHypercover.presieve₀_map] using site.isFppfCovering_of_isCovering hE
  apply MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (P := P) (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ hcov)
  rintro _ _ _ ⟨i⟩
  exact holdsOnEveryEtaleChart_pullbackSnd_of_mem_imageSieve j hR hU
    (isPullback_toQuotientSheaf j hj hR.isSheaf hU.isSheaf) P hbc ht a haE hh
    (hle _ _ (Presieve.ofArrows.mk i))

/-- Let `j : R ⟶ U ×_Z U` be an equivalence relation of algebraic spaces whose quotient sheaf is an
algebraic space.  Let `P` be a property of morphisms of schemes that is étale local on source and
target and local at the target for the fpqc topology, and whose extension to morphisms of algebraic
spaces is stable under base change.  Then `P` passes from the target map `R ⟶ U` to the canonical
map `U ⟶ U/R`. -/
theorem holdsOnEveryEtaleChart_toQuotientSheaf (j : PreRelation R U)
    (hj : CategoryTheory.IsEquivalenceRelation j.target j.source)
    (hR : IsAlgebraicSpace site S hS R.left) (hU : IsAlgebraicSpace site S hS U.left)
    (hF : IsAlgebraicSpace site S hS (quotientSheaf j).obj)
    (P : MorphismProperty Scheme.{u}) (hP : IsEtaleLocalOnSourceAndTarget P)
    [P.IsLocalAtTarget Scheme.fpqcPrecoverage]
    (hbc : MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces site S hS⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart site S hS P f.hom))
    (ht : HoldsOnEveryEtaleChart site S hS P j.target.left) :
    HoldsOnEveryEtaleChart site S hS P (toQuotientSheaf j) := by
  let q := toQuotientSheaf j
  obtain ⟨V, b, hbS, hbE⟩ := hF.exists_atlas
  obtain ⟨A, a, haS, haE⟩ := (isAlgebraicSpace_pullback site S hS q b hU
    (isAlgebraicSpace_yoneda site S hS V) hF).exists_atlas
  let h : A ⟶ V := yoneda.preimage (a ≫ pullback.snd q b)
  have hh : yoneda.map h = a ≫ pullback.snd q b := yoneda.map_preimage _
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart site S hS P hP hU hF q).mpr
    ⟨A, V, a ≫ pullback.fst q b, b, h,
      presheaf_comp_of_isPullback site S hS etale_isStableUnderComposition.{u}
        (IsPullback.of_hasPullback q b).flip haE hbE, hbE,
      presheaf_comp_of_isPullback site S hS surjective_isStableUnderComposition.{u}
        (IsPullback.of_hasPullback q b).flip haS hbS, ?_,
      toScheme_map_of_comp_pullbackSnd_toQuotientSheaf j hj hR hU P hbc ht a haE hh⟩
  simp only [hh, Category.assoc, pullback.condition]

/-! ### Flatness and local finite presentation of the quotient map of a groupoid -/

variable {B : AlgebraicSpaces site S hS} (G : GroupoidInAlgebraicSpaces site S hS B)

/-- **Stacks 06PG.** Let `(U, R, s, t, c)` be a groupoid in algebraic spaces whose pre-relation is
an equivalence relation and whose quotient sheaf is an algebraic space.  If `t` is flat, then so is
`U ⟶ U/R`. -/
@[stacks 06PG "flatness"]
theorem isFlat_toQuotientSheaf
    (hrel : CategoryTheory.IsEquivalenceRelation
      (groupoidPreRelation G).target (groupoidPreRelation G).source)
    (hF : IsAlgebraicSpace site S hS (quotientSheaf (groupoidPreRelation G)).obj)
    (ht : IsFlat site S hS G.target.hom) :
    IsFlat site S hS (toQuotientSheaf (groupoidPreRelation G)) :=
  holdsOnEveryEtaleChart_toQuotientSheaf (groupoidPreRelation G) hrel
    G.arrows.property G.objects.property hF
    (@AlgebraicGeometry.Flat.{u} : MorphismProperty Scheme.{u})
    Flat.isEtaleLocalOnSourceAndTarget
    (holdsOnEveryEtaleChart_isStableUnderBaseChange site S hS
      (@AlgebraicGeometry.Flat.{u} : MorphismProperty Scheme.{u})
      Flat.isEtaleLocalOnSourceAndTarget)
    (by simpa [groupoidPreRelation, PreRelation.target] using ht)

/-- **Stacks 06PG.** Let `(U, R, s, t, c)` be a groupoid in algebraic spaces whose pre-relation is
an equivalence relation and whose quotient sheaf is an algebraic space.  If `t` is locally of finite
presentation, then so is `U ⟶ U/R`. -/
@[stacks 06PG "local finite presentation"]
theorem isLocallyOfFinitePresentation_toQuotientSheaf
    (hrel : CategoryTheory.IsEquivalenceRelation
      (groupoidPreRelation G).target (groupoidPreRelation G).source)
    (hF : IsAlgebraicSpace site S hS (quotientSheaf (groupoidPreRelation G)).obj)
    (ht : IsLocallyOfFinitePresentation site S hS G.target.hom) :
    IsLocallyOfFinitePresentation site S hS (toQuotientSheaf (groupoidPreRelation G)) :=
  holdsOnEveryEtaleChart_toQuotientSheaf (groupoidPreRelation G) hrel
    G.arrows.property G.objects.property hF
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
    (holdsOnEveryEtaleChart_isStableUnderBaseChange site S hS
      (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget)
    (by simpa [groupoidPreRelation, PreRelation.target] using ht)

end AlgebraicGeometry.Space

end
