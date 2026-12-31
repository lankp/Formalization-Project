/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationAtlasQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.NormalizationAtlasRelation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent

/-!
# The normalization of an algebraic space in another

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces, `w : h_U ⟶ Y` a surjective
étale chart and `R = U ×[Y] U`.  The normalizations of the charts are an étale equivalence relation
`N(R) ⇉ N(U)`.  Its quotient `N(U)/N(R)` is an algebraic space with morphisms `X ⟶ N(U)/N(R) ⟶ Y`,
and `N(U)` is its base change along `w`.

## Main definitions

* `Space.NormalizationGluing.normQuot`: the quotient `N(U)/N(R)`.
* `Space.NormalizationGluing.normQuotToBase`: the morphism `N(U)/N(R) ⟶ Y`.
* `Space.NormalizationGluing.toNormQuot`: the morphism `X ⟶ N(U)/N(R)`.

## Main results

* `AlgebraicGeometry.Space.NormalizationGluing.toNormQuot_comp_normQuotToBase`: the two legs
  factor `f`.
* `Space.NormalizationGluing.isPullback_normQuotMap`: the quotient map exhibits
  `N(U)` as the fibre product of the quotient with the chart, which is the chart condition of
  `AlgebraicGeometry.Space.NormalizationIn` at the chart the quotient was built from.

## Implementation notes

The cartesianness of the chart square is proved by showing that the comparison morphism
`h_{N(U)} ⟶ (N(U)/N(R)) ×_Y U` is a monomorphism and locally surjective. Monomorphy is an
honest computation with the kernel pair of the quotient map and the diagonal of the relation,
with no locality: two points of `N(U)` with the same image in the quotient differ by a point of
`N(R)`, and if they also agree in `U` then that point lies on the diagonal. Local surjectivity
is the base change of local surjectivity of the quotient map, which is Tag 05VM.

## References

* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 0ABP](https://stacks.math.columbia.edu/tag/0ABP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.NormalizationGluing

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
  (hrep : yoneda.relativelyRepresentable f)
  {U R : BigFppfOver B S hS} (w : yoneda.obj U ⟶ Y) (pr₁ pr₂ : R ⟶ U)
  (hsq : IsPullback (yoneda.map pr₁) (yoneda.map pr₂) w w)
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  (hwet : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf w)

/-- The quotient sheaf `N(U)/N(R)`: the normalization of `Y` in `X`. -/
def normQuot : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (DCAG.Groupoids.quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
    (relation B S hS (normRelFst B S hS hrep w pr₁)
      (normRelSnd B S hS hrep w pr₁ pr₂ hsq))).obj

/-- The quotient map `h_(N(U)) ⟶ N(U)/N(R)`. -/
def normQuotMap : yoneda.obj (chartNorm B S hS (hrep.snd w)) ⟶
    normQuot B S hS hrep w pr₁ pr₂ hsq :=
  quotientMap B S hS (normRelFst B S hS hrep w pr₁) (normRelSnd B S hS hrep w pr₁ pr₂ hsq)

include hsq hwet in
/-- The quotient `N(U)/N(R)` is an algebraic space. -/
theorem isAlgebraicSpace_normQuot :
    IsAlgebraicSpace B S hS (normQuot B S hS hrep w pr₁ pr₂ hsq) := by
  have _ := isEtaleEquivalenceRelation_normRel B S hS hrep w pr₁ pr₂ hsq hwet
  exact isAlgebraicSpace_quotient B S hS _ _

include hsq hwet in
/-- `N(R)` is the kernel pair of the quotient map. -/
theorem isPullback_normQuotMap_self :
    IsPullback (yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq))
      (yoneda.map (normRelFst B S hS hrep w pr₁)) (normQuotMap B S hS hrep w pr₁ pr₂ hsq)
      (normQuotMap B S hS hrep w pr₁ pr₂ hsq) := by
  have _ := isEtaleEquivalenceRelation_normRel B S hS hrep w pr₁ pr₂ hsq hwet
  exact quotientMap_isPullback B S hS _ _

include hsq hwet in
/-- The quotient map is surjective. -/
theorem surjective_normQuotMap :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
      (normQuotMap B S hS hrep w pr₁ pr₂ hsq) := by
  have _ := isEtaleEquivalenceRelation_normRel B S hS hrep w pr₁ pr₂ hsq hwet
  exact quotientMap_surjective B S hS _ _

include hsq hwet in
/-- The quotient map is étale. -/
theorem etale_normQuotMap :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
      (normQuotMap B S hS hrep w pr₁ pr₂ hsq) := by
  have _ := isEtaleEquivalenceRelation_normRel B S hS hrep w pr₁ pr₂ hsq hwet
  exact quotientMap_etale B S hS _ _

variable (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
  (hwsurj : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf w)

/-- A property of representable morphisms induced by one of schemes is stable under base change. -/
private theorem presheaf_of_isPullback (P : MorphismProperty Scheme.{u})
    {A C D E : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : A ⟶ C} {g : D ⟶ C} {f' : E ⟶ D}
    {g' : E ⟶ A} (sq : IsPullback f' g' g f)
    (hg : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf g) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf g' := by
  have _ := MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)) (F := yoneda)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hg

include hwsurj in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))] in
/-- If `w` is surjective, then so is the chart `h_(X ×[Y] U) ⟶ X`. -/
theorem surjective_chartFst :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (hrep.fst w) :=
  presheaf_of_isPullback B S hS _ (hrep.isPullback w).flip hwsurj

include hwet in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))] in
/-- If `w` is étale, then so is the chart `h_(X ×[Y] U) ⟶ X`. -/
theorem etale_chartFst :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (hrep.fst w) :=
  presheaf_of_isPullback B S hS _ (hrep.isPullback w).flip hwet

include hsq in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- `X ×[Y] R` is the kernel pair of `h_(X ×[Y] U) ⟶ X`. -/
theorem isPullback_chartFst_self :
    IsPullback (yoneda.map (chartMap B S hS hrep pr₁ (yoneda_map_pr₁_comp B S hS w pr₁)))
      (yoneda.map (chartMap B S hS hrep pr₂ (yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq)))
      (hrep.fst w) (hrep.fst w) := by
  have step1 := (isPullback_chartMap B S hS hrep pr₁ (yoneda_map_pr₁_comp B S hS w pr₁)).map
    yoneda
  have houter := step1.paste_vert hsq
  rw [← Functor.map_comp, ← chartMap_comp_snd B S hS hrep pr₂
      (yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq), Functor.map_comp,
    ← (hrep.isPullback w).w] at houter
  refine houter.of_bot ?_ (hrep.isPullback w)
  rw [yoneda_map_chartMap_comp_fst, yoneda_map_chartMap_comp_fst]

include hsq hwet hY in
/-- The composite `h_(N(U)) ⟶ h_U ⟶ Y` factors uniquely through the quotient. -/
theorem existsUnique_normQuotToBase :
    ∃! d : normQuot B S hS hrep w pr₁ pr₂ hsq ⟶ Y,
      normQuotMap B S hS hrep w pr₁ pr₂ hsq ≫ d =
        yoneda.map (chartNormProj B S hS (hrep.snd w)) ≫ w := by
  refine existsUnique_desc_of_surjective_etale_atlas B S hS
    (isAlgebraicSpace_normQuot B S hS hrep w pr₁ pr₂ hsq hwet).isSheaf _
    (isPullback_normQuotMap_self B S hS hrep w pr₁ pr₂ hsq hwet)
    (surjective_normQuotMap B S hS hrep w pr₁ pr₂ hsq hwet)
    (etale_normQuotMap B S hS hrep w pr₁ pr₂ hsq hwet) hY.isSheaf _ ?_
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, normRelSnd, normRelFst,
    normChartMap_comp_chartNormProj, normChartMap_comp_chartNormProj,
    Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, hsq.w]

/-- The morphism `N(U)/N(R) ⟶ Y`. -/
def normQuotToBase : normQuot B S hS hrep w pr₁ pr₂ hsq ⟶ Y :=
  (existsUnique_normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY).choose

/-- The composite of `normQuotToBase` with the quotient map is `h_(N(U)) ⟶ h_U ⟶ Y`. -/
@[reassoc]
lemma normQuotMap_comp_normQuotToBase :
    normQuotMap B S hS hrep w pr₁ pr₂ hsq ≫ normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY =
      yoneda.map (chartNormProj B S hS (hrep.snd w)) ≫ w :=
  (existsUnique_normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY).choose_spec.1

include hsq hwet hX hwsurj in
/-- The morphism `h_(X ×[Y] U) ⟶ h_(N(U)) ⟶ N(U)/N(R)` factors uniquely through `X`. -/
theorem existsUnique_toNormQuot :
    ∃! d : X ⟶ normQuot B S hS hrep w pr₁ pr₂ hsq,
      hrep.fst w ≫ d = yoneda.map (chartNormUnit B S hS (hrep.snd w)) ≫
        normQuotMap B S hS hrep w pr₁ pr₂ hsq := by
  refine existsUnique_desc_of_surjective_etale_atlas B S hS hX.isSheaf _
    (isPullback_chartFst_self B S hS hrep w pr₁ pr₂ hsq)
    (surjective_chartFst B S hS hrep w hwsurj) (etale_chartFst B S hS hrep w hwet)
    (isAlgebraicSpace_normQuot B S hS hrep w pr₁ pr₂ hsq hwet).isSheaf _ ?_
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp,
    ← chartNormUnit_comp_normChartMap B S hS hrep pr₁ (yoneda_map_pr₁_comp B S hS w pr₁),
    ← chartNormUnit_comp_normChartMap B S hS hrep pr₂
      (yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq),
    Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (fun m ↦ yoneda.map (chartNormUnit B S hS (hrep.snd (relBase B S hS w pr₁)))
    ≫ m) (isPullback_normQuotMap_self B S hS hrep w pr₁ pr₂ hsq hwet).w.symm

/-- The morphism `X ⟶ N(U)/N(R)`. -/
def toNormQuot : X ⟶ normQuot B S hS hrep w pr₁ pr₂ hsq :=
  (existsUnique_toNormQuot B S hS hrep w pr₁ pr₂ hsq hwet hX hwsurj).choose

/-- The composite of `toNormQuot` with the chart of `X` is `h_(X ×[Y] U) ⟶ h_(N(U)) ⟶ N(U)/N(R)`. -/
@[reassoc]
lemma chartFst_comp_toNormQuot :
    hrep.fst w ≫ toNormQuot B S hS hrep w pr₁ pr₂ hsq hwet hX hwsurj =
      yoneda.map (chartNormUnit B S hS (hrep.snd w)) ≫
        normQuotMap B S hS hrep w pr₁ pr₂ hsq :=
  (existsUnique_toNormQuot B S hS hrep w pr₁ pr₂ hsq hwet hX hwsurj).choose_spec.1

include hsq hwet hX hY hwsurj in
/-- The composite `X ⟶ N(U)/N(R) ⟶ Y` is `f`. -/
theorem toNormQuot_comp_normQuotToBase :
    toNormQuot B S hS hrep w pr₁ pr₂ hsq hwet hX hwsurj ≫
        normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY = f := by
  refine hom_ext_of_etale_atlas B S hS hX.isSheaf hY.isSheaf (hrep.fst w)
    (surjective_chartFst B S hS hrep w hwsurj) (etale_chartFst B S hS hrep w hwet) ?_
  rw [← Category.assoc, chartFst_comp_toNormQuot, Category.assoc,
    normQuotMap_comp_normQuotToBase, ← Category.assoc, ← Functor.map_comp,
    chartNormUnit_comp_chartNormProj]
  exact (hrep.isPullback w).w.symm

/-- The morphism from `h_(N(U))` to the fibre product of `N(U)/N(R)` and `h_U` over `Y`. -/
def normQuotChartComparison :
    yoneda.obj (chartNorm B S hS (hrep.snd w)) ⟶
      Limits.pullback (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w :=
  Limits.pullback.lift (normQuotMap B S hS hrep w pr₁ pr₂ hsq)
    (yoneda.map (chartNormProj B S hS (hrep.snd w)))
    (normQuotMap_comp_normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY)

/-- The first component of the comparison is the quotient map. -/
@[reassoc]
lemma normQuotChartComparison_comp_fst :
    normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY ≫
        Limits.pullback.fst (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w =
      normQuotMap B S hS hrep w pr₁ pr₂ hsq :=
  Limits.pullback.lift_fst _ _ _

/-- The second component of the comparison is `h_(N(U)) ⟶ h_U`. -/
@[reassoc]
lemma normQuotChartComparison_comp_snd :
    normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY ≫
        Limits.pullback.snd (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w =
      yoneda.map (chartNormProj B S hS (hrep.snd w)) :=
  Limits.pullback.lift_snd _ _ _

include hwet in
omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (rel₂Base B S hS w pr₁ pr₂)))] in
/-- A point of `N(R)` whose image in `R` has equal components in `U` has equal images in `N(U)`. -/
private theorem comp_normRelSnd_eq_comp_normRelFst {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (r : Z ⟶ yoneda.obj (chartNorm B S hS (hrep.snd (relBase B S hS w pr₁))))
    (h : (r ≫ yoneda.map (chartNormProj B S hS (hrep.snd (relBase B S hS w pr₁)))) ≫
        yoneda.map pr₁ =
      (r ≫ yoneda.map (chartNormProj B S hS (hrep.snd (relBase B S hS w pr₁)))) ≫ yoneda.map pr₂) :
    r ≫ yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq) =
      r ≫ yoneda.map (normRelFst B S hS hrep w pr₁) := by
  have hA := (isPullback_normRelFst B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda
  have hd := normChartMap_comp_chartNormProj B S hS hrep
    (relDiag B S hS w pr₁ pr₂ hsq) (yoneda_map_relDiag_comp B S hS w pr₁ pr₂ hsq)
  have key : r = (r ≫ yoneda.map (normRelFst B S hS hrep w pr₁)) ≫
      yoneda.map (normRelDiag B S hS hrep w pr₁ pr₂ hsq) := by
    refine hA.hom_ext ?_ ?_
    · rw [Category.assoc, ← Functor.map_comp, normRelDiag_comp_normRelFst,
        CategoryTheory.Functor.map_id, Category.comp_id]
    · rw [Category.assoc, ← Functor.map_comp, normRelDiag, hd, Functor.map_comp,
        ← Category.assoc, Category.assoc r, hA.w, ← Category.assoc r]
      refine hsq.hom_ext ?_ ?_
      · rw [Category.assoc _ (yoneda.map (relDiag B S hS w pr₁ pr₂ hsq)), ← Functor.map_comp,
          relDiag_comp_pr₁, CategoryTheory.Functor.map_id, Category.comp_id]
      · rw [Category.assoc _ (yoneda.map (relDiag B S hS w pr₁ pr₂ hsq)), ← Functor.map_comp,
          relDiag_comp_pr₂, CategoryTheory.Functor.map_id, Category.comp_id, h]
  conv_lhs => rw [key]
  rw [Category.assoc, ← Functor.map_comp, normRelDiag_comp_normRelSnd,
    CategoryTheory.Functor.map_id, Category.comp_id]

include hsq hwet hY in
/-- The comparison is a monomorphism. -/
theorem mono_normQuotChartComparison :
    Mono (normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY) := by
  have hker := isPullback_normQuotMap_self B S hS hrep w pr₁ pr₂ hsq hwet
  have hA := (isPullback_normRelFst B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda
  have hB := (isPullback_normRelSnd B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  have h1 : a ≫ normQuotMap B S hS hrep w pr₁ pr₂ hsq =
      b ≫ normQuotMap B S hS hrep w pr₁ pr₂ hsq := by
    rw [← normQuotChartComparison_comp_fst B S hS hrep w pr₁ pr₂ hsq hwet hY, ← Category.assoc, hab,
      Category.assoc]
  have h2 : a ≫ yoneda.map (chartNormProj B S hS (hrep.snd w)) =
      b ≫ yoneda.map (chartNormProj B S hS (hrep.snd w)) := by
    rw [← normQuotChartComparison_comp_snd B S hS hrep w pr₁ pr₂ hsq hwet hY, ← Category.assoc, hab,
      Category.assoc]
  rw [← hker.lift_fst a b h1, comp_normRelSnd_eq_comp_normRelFst B S hS hrep w pr₁ pr₂ hsq hwet,
    hker.lift_snd]
  rw [Category.assoc, Category.assoc, ← hA.w, ← hB.w, ← Category.assoc, ← Category.assoc,
    hker.lift_fst, hker.lift_snd, h2]

include hsq hwet hY in
/-- `N(R)` is the base change of the quotient map along the first projection of the fibre product of
`N(U)/N(R)` and `h_U`. -/
theorem isPullback_normRelSnd_comp_comparison :
    IsPullback (yoneda.map (normRelFst B S hS hrep w pr₁))
      (yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq) ≫
        normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY)
      (normQuotMap B S hS hrep w pr₁ pr₂ hsq)
      (Limits.pullback.fst (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w) := by
  have hker := isPullback_normQuotMap_self B S hS hrep w pr₁ pr₂ hsq hwet
  have hA := (isPullback_normRelFst B S hS hrep w pr₁ pr₂ hsq hwet).map yoneda
  have hB := normChartMap_comp_chartNormProj B S hS hrep pr₂
    (yoneda_map_pr₂_comp B S hS w pr₁ pr₂ hsq)
  have hpb : IsPullback
      (Limits.pullback.fst (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w)
      (Limits.pullback.snd (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w)
      (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w := IsPullback.of_hasPullback _ _
  have houter := hA.paste_vert hsq
  have hsnd : yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq) ≫
      normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY ≫
      Limits.pullback.snd (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w =
        yoneda.map (chartNormProj B S hS (hrep.snd (relBase B S hS w pr₁))) ≫
          yoneda.map pr₂ := by
    rw [normQuotChartComparison_comp_snd, ← Functor.map_comp, normRelSnd, hB,
      Functor.map_comp]
  rw [← hsnd, ← Category.assoc,
    ← normQuotMap_comp_normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY] at houter
  refine houter.of_bot ?_ hpb
  rw [Category.assoc, normQuotChartComparison_comp_fst]
  exact hker.w.symm

/-- A locally surjective monomorphism of sheaves is an isomorphism. -/
theorem isIso_of_mono_of_isLocallySurjective_of_isSheaf
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) (φ : F ⟶ G) (hmono : Mono φ)
    (hloc : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) φ) : IsIso φ := by
  let J := BigFppfOver.topology B S hS
  let ψ : (⟨F, hF⟩ : Sheaf J (Type u)) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk φ
  have hi : Sheaf.IsLocallyInjective ψ :=
    Presheaf.isLocallyInjective_of_injective J φ
      (fun T ↦ (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app φ).1 hmono T))
  have _ : IsIso ψ := (Sheaf.isLocallyBijective_iff_isIso ψ).1 ⟨hi, hloc⟩
  exact (sheafToPresheaf J (Type u)).map_isIso ψ

include hsq hwet hY in
/-- The morphism from `h_(N(R))` to the fibre product of `N(U)/N(R)` and `h_U` is locally
surjective. -/
theorem isLocallySurjective_normRelSnd_comp_comparison :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq) ≫
        normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY) := by
  have hbc := isPullback_normRelSnd_comp_comparison B S hS hrep w pr₁ pr₂ hsq hwet hY
  exact isLocallySurjective_of_surjective_etale B S hS _
    (presheaf_of_isPullback B S hS _ hbc
      (surjective_normQuotMap B S hS hrep w pr₁ pr₂ hsq hwet))
    (presheaf_of_isPullback B S hS _ hbc
      (etale_normQuotMap B S hS hrep w pr₁ pr₂ hsq hwet))

include hsq hwet hY in
/-- The comparison is an isomorphism. -/
theorem isIso_normQuotChartComparison :
    IsIso (normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY) := by
  have hQ := isAlgebraicSpace_normQuot B S hS hrep w pr₁ pr₂ hsq hwet
  have hUspace : IsAlgebraicSpace B S hS (yoneda.obj U) := isAlgebraicSpace_yoneda B S hS U
  have hpb : IsAlgebraicSpace B S hS
      (Limits.pullback (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w) :=
    isAlgebraicSpace_pullback B S hS _ w hQ hUspace hY
  have _ := isLocallySurjective_normRelSnd_comp_comparison B S hS hrep w pr₁ pr₂ hsq hwet hY
  exact isIso_of_mono_of_isLocallySurjective_of_isSheaf B S hS
    (isAlgebraicSpace_yoneda B S hS (chartNorm B S hS (hrep.snd w))).isSheaf hpb.isSheaf _
    (mono_normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY)
    (Presheaf.isLocallySurjective_of_isLocallySurjective (BigFppfOver.topology B S hS)
      (yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq))
      (normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY))

include hsq hwet hY in
/-- `N(U)` is the fibre product of `N(U)/N(R)` and `U` over `Y`. -/
theorem isPullback_normQuotMap :
    IsPullback (normQuotMap B S hS hrep w pr₁ pr₂ hsq)
      (yoneda.map (chartNormProj B S hS (hrep.snd w)))
      (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY) w := by
  have _ := isIso_normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY
  exact IsPullback.of_iso_pullback
    ⟨normQuotMap_comp_normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY⟩
    (asIso (normQuotChartComparison B S hS hrep w pr₁ pr₂ hsq hwet hY))
    (normQuotChartComparison_comp_fst B S hS hrep w pr₁ pr₂ hsq hwet hY)
    (normQuotChartComparison_comp_snd B S hS hrep w pr₁ pr₂ hsq hwet hY)

end AlgebraicGeometry.Space.NormalizationGluing
