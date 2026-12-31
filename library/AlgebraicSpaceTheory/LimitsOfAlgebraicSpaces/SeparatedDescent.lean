/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SeparatedDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.IteratedBaseChange
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedAffineBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparated
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianEnlargement
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeComposite
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic

/-!
# Separatedness descends to a stage of a limit of algebraic spaces

Let `X = lim X_i` be a directed limit of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms. If `X` is separated, then some `X_i` is. If the `X_i` are over a
quasi-separated `Y` and `X ⟶ Y` is separated, then `X_i ⟶ Y` is separated for all large `i`.

## Main definitions

* `AlgebraicGeometry.Space.DescentSituation.viewOverIntegers`: the system over the terminal scheme.
* `AlgebraicGeometry.Space.DescentSituation.baseChangeOver`: the base change of a system over `Y`
  along a morphism from an affine scheme to `Y`.

## Main results

* `DescentSituation.exists_isAbsolutelySeparated_system_obj_of_isSiteSmall`: the first statement.
* `DescentSituation.exists_isSeparated_system_app_of_isSiteSmall`: the second statement.

## References

* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 084T](https://stacks.math.columbia.edu/tag/084T)
* [Stacks Project, Tag 081B](https://stacks.math.columbia.edu/tag/081B)
* [Stacks Project, Tag 01ZP](https://stacks.math.columbia.edu/tag/01ZP)
* [Stacks Project, Tag 086X](https://stacks.math.columbia.edu/tag/086X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section AbsoluteOverAffine

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Over an affine base, an algebraic space is separated if and only if it is separated over the
base. -/
theorem isAbsolutelySeparated_iff_isSeparatedOver (hSaff : IsAffine S)
    (hF : IsAlgebraicSpace B S hS F) :
    IsAbsolutelySeparated B S hS F ↔ IsSeparatedOver B S hS F := by
  refine ⟨isSeparatedOver_of_isAbsolutelySeparated B S hS hF, fun h ↦ ?_⟩
  have hterm : IsTerminal (Over.mk (𝟙 (B.obj hS))) := Over.mkIdTerminal
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj (Over.mk (𝟙 (B.obj hS)))) := hSaff
  have hterm' := IsTerminal.isTerminalObj (yoneda (C := BigFppfOver B S hS)) _ hterm
  exact isAbsolutelySeparated_of_isSeparated_to_affine B S hS _ hT (hterm'.from F)
    ((isSeparatedOver_iff_isSeparated_of_isTerminal B S hS hterm' (hterm'.from F)).1 h)

end AbsoluteOverAffine

/-- A product of affine schemes over an affine scheme is affine. -/
theorem isAffine_toScheme_obj_prod_of_isAffine_base (hSaff : IsAffine S)
    (Z W : BigFppfOver B S hS)
    (hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W)) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (Z ⨯ W)) := by
  have hterm : IsTerminal (Over.mk (𝟙 (B.obj hS))) := Over.mkIdTerminal
  have hZ' : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((pair Z W).obj ⟨WalkingPair.left⟩)) := hZ
  have hW' : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((pair Z W).obj ⟨WalkingPair.right⟩)) := hW
  have hpb := (IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd Z W) hterm).map
    (BigFppfOver.toScheme B S hS)
  have hSaff' : IsAffine ((BigFppfOver.toScheme B S hS).obj (Over.mk (𝟙 (B.obj hS)))) := hSaff
  exact IsAffine.of_isPullback hpb

/-! ### Charts of two stages of an inverse system -/

section ChartSystem

variable {I : Type u} [Category.{u} I] (i₀ : I)
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (U₀ : BigAffineFppf B S hS)
  (f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀)

/-- A base change is the fibre product of its stage and the base change to an earlier stage. -/
theorem isPullback_stageBaseChange_map {j k : Over i₀} (g : j ⟶ k) :
    IsPullback (stageBaseChangeFst B S hS i₀ D U₀ f₀ j)
      ((stageBaseChangeDiagram B S hS i₀ D U₀ f₀).map g) (D.map g.left)
      (stageBaseChangeFst B S hS i₀ D U₀ f₀ k) := by
  refine IsPullback.of_bot ?_ (stageBaseChangeDiagram_map_comp_fst B S hS i₀ D U₀ f₀ g).symm
    (isPullback_stageBaseChange B S hS i₀ D U₀ f₀ k)
  rw [stageBaseChangeDiagram_map_comp_snd B S hS i₀ D U₀ f₀ g, ← D.map_comp, Over.w g]
  exact isPullback_stageBaseChange B S hS i₀ D U₀ f₀ j

/-- A chart is the fibre product of its stage and the chart of an earlier stage. -/
theorem AffineChartSystem.isPullback_map (C : AffineChartSystem B S hS i₀ D U₀ f₀)
    {j k : Over i₀} (g : j ⟶ k) :
    IsPullback (C.stageMap j) (yoneda.map (C.siteDiagram.map g)) (D.map g.left)
      (C.stageMap k) := by
  refine (isPullback_stageBaseChange_map B S hS i₀ D U₀ f₀ g).of_iso'
    (C.iso.app j) (Iso.refl _) (C.iso.app k) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [AffineChartSystem.stageMap]
  · exact (C.iso.hom.naturality g).symm
  · simp
  · simp [AffineChartSystem.stageMap]

end ChartSystem

/-- For a base change `V ⟶ X'` of a chart `A ⟶ X`, the first projection of the kernel pair of `V`
is the base change of that of `A`. -/
private theorem exists_isPullback_kernelPair_fst
    {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (w : X' ⟶ X)
    {A V : BigFppfOver B S hS} {q : yoneda.obj A ⟶ X} {q' : yoneda.obj V ⟶ X'}
    (hq : yoneda.relativelyRepresentable q) (hq' : yoneda.relativelyRepresentable q')
    (α : V ⟶ A) (hα : IsPullback q' (yoneda.map α) w q) :
    ∃ ρ : hq'.pullback q' ⟶ hq.pullback q,
      IsPullback (yoneda.map ρ) (yoneda.map (hq'.fst' q')) (yoneda.map (hq.fst' q))
        (yoneda.map α) ∧ ρ ≫ hq.snd q = hq'.snd q' ≫ α := by
  have hK := hq.isPullback' q
  have hL : IsPullback (yoneda.map (hq'.fst' q')) (yoneda.map (hq'.snd q') ≫ yoneda.map α)
      (yoneda.map α ≫ q) q := by
    simpa only [hα.w] using (hq'.isPullback' q').paste_vert hα
  have hw : (yoneda.map (hq'.snd q') ≫ yoneda.map α) ≫ q
      = (yoneda.map (hq'.fst' q') ≫ yoneda.map α) ≫ q := by
    rw [hL.flip.w, Category.assoc]
  have hρ : yoneda.map (yoneda.preimage (hK.flip.lift _ _ hw)) = hK.flip.lift _ _ hw :=
    yoneda.map_preimage _
  refine ⟨yoneda.preimage (hK.flip.lift _ _ hw), ?_, yoneda.map_injective ?_⟩
  · rw [hρ]
    exact IsPullback.of_right' hL.flip hK.flip
  · rw [yoneda.map_comp, yoneda.map_comp, hρ, hK.flip.lift_fst]

/-- For a base change `V ⟶ X'` of a chart `A ⟶ X`, the morphism `V ×_{X'} V ⟶ V ×_S A` is the base
change of `A ×_X A ⟶ A ×_S A`. -/
theorem exists_isPullback_kernelPairToProd_prodMap
    {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (w : X' ⟶ X)
    {A V : BigFppfOver B S hS} {q : yoneda.obj A ⟶ X} {q' : yoneda.obj V ⟶ X'}
    (hq : yoneda.relativelyRepresentable q) (hq' : yoneda.relativelyRepresentable q')
    (α : V ⟶ A) (hα : IsPullback q' (yoneda.map α) w q) :
    ∃ ρ : hq'.pullback q' ⟶ hq.pullback q,
      IsPullback ρ (kernelPairToProd B S hS hq' ≫ prod.map (𝟙 V) α)
        (kernelPairToProd B S hS hq) (prod.map α (𝟙 A)) := by
  obtain ⟨ρ, hρ, hsnd⟩ := exists_isPullback_kernelPair_fst B S hS w hq hq' α hα
  have hfst : ρ ≫ hq.fst' q = hq'.fst' q' ≫ α :=
    yoneda.map_injective (by rw [yoneda.map_comp, yoneda.map_comp, hρ.w])
  have hcomm : ρ ≫ kernelPairToProd B S hS hq
      = (kernelPairToProd B S hS hq' ≫ prod.map (𝟙 V) α) ≫ prod.map α (𝟙 A) := by
    refine prod.hom_ext ?_ ?_ <;>
      simpa only [kernelPairToProd, Category.assoc, prod.lift_fst, prod.lift_snd,
        Category.comp_id, prod.lift_map]
  have h₁ : (kernelPairToProd B S hS hq' ≫ prod.map (𝟙 V) α) ≫ (prod.fst : V ⨯ A ⟶ V)
      = hq'.fst' q' := by simp [kernelPairToProd]
  have h₂ : kernelPairToProd B S hS hq ≫ (prod.fst : A ⨯ A ⟶ A) = hq.fst' q := by
    simp [kernelPairToProd]
  refine ⟨ρ, IsPullback.of_map_of_faithful yoneda (IsPullback.of_bot ?_ ?_
    ((IsPullback.of_prod_fst_with_id α A).flip.map yoneda))⟩
  · rwa [← yoneda.map_comp, ← yoneda.map_comp, h₁, h₂]
  · rw [← yoneda.map_comp, ← yoneda.map_comp, hcomm]

/-! ### Descending a closed immersion into a product of charts -/

/-- A morphism of finite type to a stage of a cofiltered system of affine schemes whose base change
to the limit is a closed immersion has a base change to a later stage that is a closed immersion.
-/
private theorem exists_isClosedImmersion_pullback_snd_map {K : Type u} [Category.{u} K]
    [IsCofiltered K] (E : K ⥤ Scheme.{u}) [hE : ∀ j, IsAffine (E.obj j)] {c : Cone E}
    (hc : IsLimit c) (k : K) {T : Scheme.{u}} (m : T ⟶ E.obj k) [hft : LocallyOfFiniteType m]
    [hT : CompactSpace T] [hT' : QuasiSeparatedSpace T]
    (h : _root_.AlgebraicGeometry.IsClosedImmersion (pullback.snd m (c.π.app k))) :
    ∃ (i : K) (hi : i ⟶ k),
      _root_.AlgebraicGeometry.IsClosedImmersion (pullback.snd m (E.map hi)) := by
  have : ∀ {i j : K} (g : i ⟶ j), _root_.AlgebraicGeometry.IsAffineHom (E.map g) :=
    fun _ ↦ isAffineHom_of_isAffine _
  let f : Over.mk m ⟶ Over.mk (𝟙 (E.obj k)) := Over.homMk m (Category.comp_id _)
  have : CompactSpace (Over.mk m).left := hT
  have : QuasiSeparatedSpace (Over.mk m).left := hT'
  have : CompactSpace (Over.mk (𝟙 (E.obj k))).left := Scheme.compactSpace_of_isAffine (E.obj k)
  have : QuasiSeparatedSpace (Over.mk (𝟙 (E.obj k))).left :=
    inferInstanceAs (QuasiSeparatedSpace (E.obj k))
  have : LocallyOfFiniteType f.left := hft
  have : _root_.AlgebraicGeometry.IsClosedImmersion ((Over.pullback (c.π.app k)).map f).left :=
    (prop_overPullback_map_left_iff_pullback_snd
      (@_root_.AlgebraicGeometry.IsClosedImmersion) _ _).mpr h
  obtain ⟨i, hi, hres⟩ := exists_isClosedImmersion_baseChange_of_isLimit E _ hc k
    (Over.mk m) (Over.mk (𝟙 (E.obj k))) f
  exact ⟨i, hi, (prop_overPullback_map_left_iff_pullback_snd
    (@_root_.AlgebraicGeometry.IsClosedImmersion) _ _).mp hres⟩

section ProductDiagrams

variable {K : Type u} [Category.{u} K] [IsCofiltered K] (hSaff : IsAffine S)
  (V : K ⥤ BigFppfOver B S hS)
  (hVaff : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
  (hK : BigFppfOver.IsSiteSmallDiagram V)

include hSaff hVaff hK in
/-- Let `U = lim U_k` be a small cofiltered limit of affine schemes over the affine scheme `S`. A
closed immersion to `U ×_S U` of finite type over `U` stays a closed immersion in `U ×_S U_k` for
all large `k`. -/
theorem exists_isClosedImmersion_comp_prodMap_π_of_isSiteSmallDiagram {c : Cone V} (hc : IsLimit c)
    (hcaff : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt))
    {R : Scheme.{u}} (g : R ⟶ (BigFppfOver.toScheme B S hS).obj (c.pt ⨯ c.pt))
    (hg : _root_.AlgebraicGeometry.IsClosedImmersion g) (k₀ : K)
    (hft : LocallyOfFiniteType (g ≫ (BigFppfOver.toScheme B S hS).map prod.fst)) :
    ∃ k₁ : K, ∀ (k : K) (_ : k ⟶ k₁),
      _root_.AlgebraicGeometry.IsClosedImmersion
        (g ≫ (BigFppfOver.toScheme B S hS).map (prod.map (𝟙 c.pt) (c.π.app k))) := by
  have : IsConnected K := IsCofiltered.isConnected K
  have := prod_preservesConnectedLimits (J := K) c.pt
  have : (prod.functor.obj c.pt).PreservesMonomorphisms := ⟨fun f _ ↦ prod.map_mono (𝟙 c.pt) f⟩
  have hE : ∀ j, IsAffine
      (((V ⋙ prod.functor.obj c.pt) ⋙ BigFppfOver.toScheme B S hS).obj j) := fun j ↦
    isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ hcaff (hVaff j)
  have := BigFppfOver.preservesLimit_toScheme_of_limitInSite (V ⋙ prod.functor.obj c.pt) hE
    ((hK.comp (prod.functor.obj c.pt)).limitInSite hE)
  have hgft : LocallyOfFiniteType (g ≫
      (BigFppfOver.toScheme B S hS).map (prod.map (𝟙 c.pt) (c.π.app k₀))) := by
    have : LocallyOfFiniteType ((g ≫ (BigFppfOver.toScheme B S hS).map
        (prod.map (𝟙 c.pt) (c.π.app k₀))) ≫ (BigFppfOver.toScheme B S hS).map prod.fst) := by
      rwa [Category.assoc, ← Functor.map_comp, prod.map_fst, Category.comp_id]
    exact locallyOfFiniteType_of_comp _ ((BigFppfOver.toScheme B S hS).map prod.fst)
  exact EventualLimit.exists_isClosedImmersion_comp_π_app_of_isAffine
    ((V ⋙ prod.functor.obj c.pt) ⋙ BigFppfOver.toScheme B S hS) _
    (isLimitOfPreserves (BigFppfOver.toScheme B S hS)
      (isLimitOfPreserves (prod.functor.obj c.pt) hc)) g hg k₀ hgft

include hSaff hVaff hK in
/-- Let `U = lim U_k` be a small cofiltered limit of affine schemes over the affine scheme `S`. A
morphism of finite type to `U_k ×_S U_k` whose base change to `U ×_S U_k` is a closed immersion has
a base change to some `U_j ×_S U_k` that is a closed immersion. -/
theorem exists_isClosedImmersion_pullback_snd_prodMap_of_isSiteSmallDiagram {c : Cone V}
    (hc : IsLimit c) (k : K)
    {T : BigFppfOver B S hS} (m : T ⟶ V.obj k ⨯ V.obj k)
    (hmft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map m))
    (hmqc : CompactSpace ((BigFppfOver.toScheme B S hS).obj T))
    (hmqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T))
    (hlim : _root_.AlgebraicGeometry.IsClosedImmersion
      (pullback.snd ((BigFppfOver.toScheme B S hS).map m)
        ((BigFppfOver.toScheme B S hS).map (prod.map (c.π.app k) (𝟙 (V.obj k)))))) :
    ∃ (i : K) (hi : i ⟶ k), _root_.AlgebraicGeometry.IsClosedImmersion
      (pullback.snd ((BigFppfOver.toScheme B S hS).map m)
        ((BigFppfOver.toScheme B S hS).map (prod.map (V.map hi) (𝟙 (V.obj k))))) := by
  let P := prod.functor.flip.obj (V.obj k)
  have : IsConnected K := IsCofiltered.isConnected K
  have := prod_preservesConnectedLimits (J := K) (V.obj k)
  have : PreservesLimitsOfShape K P := preservesLimitsOfShape_of_natIso
    (NatIso.ofComponents (fun W ↦ prod.braiding (V.obj k) W)
      fun f ↦ braid_natural (𝟙 (V.obj k)) f : prod.functor.obj (V.obj k) ≅ P)
  have : P.PreservesMonomorphisms := ⟨fun f _ ↦ prod.map_mono f (𝟙 (V.obj k))⟩
  have hE : ∀ j, IsAffine (((V ⋙ P) ⋙ BigFppfOver.toScheme B S hS).obj j) := fun j ↦
    isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ (hVaff j) (hVaff k)
  have := BigFppfOver.preservesLimit_toScheme_of_limitInSite (V ⋙ P) hE
    ((hK.comp P).limitInSite hE)
  exact exists_isClosedImmersion_pullback_snd_map ((V ⋙ P) ⋙ BigFppfOver.toScheme B S hS)
    (isLimitOfPreserves (BigFppfOver.toScheme B S hS) (isLimitOfPreserves P hc)) k
    ((BigFppfOver.toScheme B S hS).map m) hlim

end ProductDiagrams

/-- If `α : X ⟶ Y` is a morphism of affine schemes over the affine scheme `S`, and
`T ⟶ X ×_S X ⟶ X ×_S Y` is a closed immersion, then so is `T ⟶ X ×_S X`. -/
private theorem isClosedImmersion_of_comp_prodMap (hSaff : IsAffine S)
    {T X Y : BigFppfOver B S hS} (hX : IsAffine ((BigFppfOver.toScheme B S hS).obj X))
    (hY : IsAffine ((BigFppfOver.toScheme B S hS).obj Y)) (f : T ⟶ X ⨯ X) (α : X ⟶ Y)
    (h : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (f ≫ prod.map (𝟙 X) α))) :
    _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map f) := by
  have := isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff X X hX hX
  have := isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff X Y hX hY
  have : _root_.AlgebraicGeometry.IsAffineHom
      ((BigFppfOver.toScheme B S hS).map (prod.map (𝟙 X) α)) := isAffineHom_of_isAffine _
  rw [Functor.map_comp] at h
  exact _root_.AlgebraicGeometry.IsClosedImmersion.of_comp _
    ((BigFppfOver.toScheme B S hS).map (prod.map (𝟙 X) α))

/-! ### The kernel pairs of the charts of a system -/

/-- The kernel pair of an étale chart `U ⟶ X` is locally of finite type over `U`. -/
private theorem locallyOfFiniteType_kernelPairToProd_fst
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ X}
    (hq : yoneda.relativelyRepresentable q)
    (hqE : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q) :
    LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hq) ≫
      (BigFppfOver.toScheme B S hS).map prod.fst) := by
  have h : MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS) ≤ MorphismProperty.inverseImage
        (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) := fun _ _ g (hg : Etale _) ↦
    (inferInstance : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g))
  rw [← Functor.map_comp, show kernelPairToProd B S hS hq ≫ prod.fst = hq.fst' q by
    simp [kernelPairToProd]]
  exact property_kernelPair_fst B S hS (@LocallyOfFiniteType.{u}) hq
    (MorphismProperty.relative_monotone h _
      (presheaf_of_isPullback B S hS (IsPullback.of_hasPullback q q).flip hqE))

section ChartSystem

variable {B S hS} {I : Type u} [Category.{u} I] [IsCofiltered I] {i₀ : I}
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}
  (hSaff : IsAffine S) (C : AffineChartSystem B S hS i₀ D U₀ f₀) (L : C.LimitBridge)
  (hK : BigFppfOver.IsSiteSmallDiagram C.siteDiagram)
  (hq : ∀ j, yoneda.relativelyRepresentable (C.stageMap j))

include hSaff hK in
/-- If `U ×_X U ⟶ U ×_S U` is a closed immersion for the limit `U` of the charts, then so is the
base change to `U ×_S U_k` of `U_k ×_{X_k} U_k ⟶ U_k ×_S U_k`, for some `k`. -/
private theorem exists_isClosedImmersion_pullback_snd_kernelPairToProd
    (hL : yoneda.relativelyRepresentable L.toLimit)
    (hLE : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) L.toLimit)
    (h : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hL))) :
    ∃ k, _root_.AlgebraicGeometry.IsClosedImmersion
      (pullback.snd ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS (hq k)))
        ((BigFppfOver.toScheme B S hS).map
          (prod.map (L.cone.π.app k) (𝟙 (C.siteDiagram.obj k))))) := by
  obtain ⟨k, hk⟩ := exists_isClosedImmersion_comp_prodMap_π_of_isSiteSmallDiagram B S hS hSaff
    C.siteDiagram C.isAffine_obj hK L.isLimit L.isAffine_pt _ h (Over.mk (𝟙 i₀))
    (locallyOfFiniteType_kernelPairToProd_fst B S hS hL hLE)
  obtain ⟨ρ, hρ⟩ := exists_isPullback_kernelPairToProd_prodMap B S hS
    (limit.π D k.left) (hq k) hL (L.cone.π.app k) (L.isPullback_stage k)
  refine ⟨k, (prop_snd_iff_of_isPullback (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
    (hρ.map (BigFppfOver.toScheme B S hS)) (IsPullback.of_hasPullback _ _)).mp ?_⟩
  rw [Functor.map_comp]
  exact hk k (𝟙 k)

include hSaff L hK in
/-- If the base change to `U ×_S U_k` of `U_k ×_{X_k} U_k ⟶ U_k ×_S U_k` is a closed immersion for
the limit `U` of the charts, then `U_i ×_{X_i} U_i ⟶ U_i ×_S U_i` is one for some `i`. -/
private theorem exists_isClosedImmersion_kernelPairToProd
    (k : Over i₀) (hD : IsAbsolutelyQuasiSeparated B S hS (D.obj k.left))
    (hE : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) (C.stageMap k))
    (h : _root_.AlgebraicGeometry.IsClosedImmersion
      (pullback.snd ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS (hq k)))
        ((BigFppfOver.toScheme B S hS).map
          (prod.map (L.cone.π.app k) (𝟙 (C.siteDiagram.obj k)))))) :
    ∃ i, _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS (hq i))) := by
  have hU : IsAffine ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj k)) :=
    C.isAffine_obj k
  have hUc : CompactSpace ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj k)) :=
    Scheme.compactSpace_of_isAffine _
  have hft := locallyOfFiniteType_and_mono_toScheme_kernelPairToProd B S hS (C.stageMap k) hE
  have := hft.2
  have := isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ hU hU
  obtain ⟨i, hi, hres⟩ := exists_isClosedImmersion_pullback_snd_prodMap_of_isSiteSmallDiagram
    B S hS hSaff C.siteDiagram C.isAffine_obj hK L.isLimit k (kernelPairToProd B S hS (hq k)) hft.1
    (compactSpace_of_isAbsolutelyQuasiSeparated B S hS hD
      ((hq k).isPullback' (C.stageMap k)) hUc hUc)
    (quasiSeparatedSpace_of_quasiSeparated
      ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS (hq k)))) h
  obtain ⟨ρ, hρ⟩ := exists_isPullback_kernelPairToProd_prodMap B S hS (D.map hi.left) (hq k) (hq i)
    (C.siteDiagram.map hi) (AffineChartSystem.isPullback_map B S hS i₀ D U₀ f₀ C hi)
  exact ⟨i, isClosedImmersion_of_comp_prodMap B S hS hSaff (C.isAffine_obj i) hU _ _
    ((prop_snd_iff_of_isPullback (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
      (hρ.map (BigFppfOver.toScheme B S hS)) (IsPullback.of_hasPullback _ _)).mpr hres)⟩

end ChartSystem

/-! ### Change of the base scheme -/

section Relocalize

variable {S' : Scheme.{u}} (hS' : B.Contains S') (k : B.obj hS ⟶ B.obj hS')

/-- An affine morphism over `S` is affine over `S'`. -/
theorem isAffineHom_relocalize {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : F ⟶ G}
    (h : IsAffineHom B S hS p) :
    IsAffineHom B S' hS' ((OverShriek.relocalizePresheafFunctor k).map p) := by
  intro Z g
  obtain ⟨ψ, hψ, σ, hg⟩ := OverShriek.exists_eq_relocalizeYonedaFactorIso_comp k g
  have haff : IsAffine ((BigFppfOver.toScheme B S hS).obj (Over.mk ψ)) := Z.property
  obtain ⟨W, p₀, q, hpb⟩ := h ⟨Over.mk ψ, haff⟩ σ
  refine ⟨⟨(Over.map k).obj ((BigAffineFppf.inclusion B S hS).obj W), W.property⟩,
    ((OverShriek.relocalizeYonedaIso k).app _).inv ≫
      (OverShriek.relocalizePresheafFunctor k).map p₀,
    (Over.map k).map q ≫ (OverShriek.relocalizeFactorIso k hψ).inv, ?_⟩
  exact OverShriek.isPullback_map_relocalize_of_factor k hψ hg hpb

/-- A quasi-compact algebraic space over `S` is quasi-compact over `S'`. -/
theorem isQuasiCompactSpace_relocalize {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : IsQuasiCompactSpace B S hS F) :
    IsQuasiCompactSpace B S' hS' ((OverShriek.relocalizePresheafFunctor k).obj F) := by
  obtain ⟨U, f, hUc, hfs, hfe⟩ := h
  have : MorphismProperty.RespectsIso
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S' hS')) :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have : MorphismProperty.RespectsIso
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S' hS')) :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine ⟨(Over.map k).obj U, ((OverShriek.relocalizeYonedaIso k).app U).inv ≫
    (OverShriek.relocalizePresheafFunctor k).map f, hUc, ?_, ?_⟩
  · exact MorphismProperty.RespectsIso.precomp _ _ _
      (OverShriek.presheaf_map_relocalize k (fun _ hj ↦ hj) hfs)
  · refine (isEtale_iff_presheaf_of_yoneda B S' hS' _).2 ?_
    exact MorphismProperty.RespectsIso.precomp _ _ _
      (OverShriek.presheaf_map_relocalize k (fun _ hj ↦ hj)
        ((isEtale_iff_presheaf_of_yoneda B S hS f).1 hfe))

end Relocalize

/-! ### The view over the terminal scheme -/

section OverIntegers


/-- The morphism from `S` to the terminal scheme, in the site. -/
noncomputable abbrev integersMap : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩

/-- The composition of `integersMap` with that of the terminal scheme is `integersMap`. -/
theorem integersMap_comp :
    integersMap B S hS ≫ integersMap B (⊤_ Scheme.{u}) B.contains_terminal =
      integersMap B S hS := by
  ext
  exact terminal.hom_ext _ _

/-- The view over the terminal scheme of the view over the terminal scheme is the view over the
terminal scheme. -/
noncomputable def viewOverIntegersSelfIso (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS F) ≅
      viewOverIntegers B S hS F :=
  OverShriek.relocalizeCompIso (integersMap B S hS)
    (integersMap B (⊤_ Scheme.{u}) B.contains_terminal) F ≪≫
    eqToIso (congrArg (fun m ↦ (OverShriek.relocalizePresheafFunctor m).obj F)
      (integersMap_comp B S hS))

/-- An algebraic space is separated if and only if its view over the terminal scheme is. -/
theorem isAbsolutelySeparated_viewOverIntegers_iff (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsAbsolutelySeparated B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS F) ↔
      IsAbsolutelySeparated B S hS F :=
  ⟨fun h ↦ isSeparatedOver_of_isSeparated B (⊤_ Scheme.{u}) B.contains_terminal h
      (isSeparated_of_isIso B (⊤_ Scheme.{u}) B.contains_terminal
        (viewOverIntegersSelfIso B S hS F).inv),
   fun h ↦ isSeparatedOver_of_isSeparated B (⊤_ Scheme.{u}) B.contains_terminal h
      (isSeparated_of_isIso B (⊤_ Scheme.{u}) B.contains_terminal
        (viewOverIntegersSelfIso B S hS F).hom)⟩

/-- The view over the terminal scheme of a quasi-separated algebraic space is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_viewOverIntegers (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (h : IsAbsolutelyQuasiSeparated B S hS F) :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS F) :=
  isQuasiSeparatedOver_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
    (viewOverIntegersSelfIso B S hS F).symm h

end OverIntegers

/-! ### Separatedness descends to a stage -/

section Descent


namespace DescentSituation

/-- Over an affine base, some stage of a system with separated limit is separated. -/
theorem exists_isAbsolutelySeparated_system_obj_of_isAffine_of_isSiteSmall (hSaff : IsAffine S)
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hb : Space.IsSiteSmall B S hS D.system)
    (hX : IsAbsolutelySeparated B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAbsolutelySeparated B S hS (D.system.obj (op i)) := by
  have : Nonempty I := ⟨D.base⟩
  have e : D.limitCone.pt ≅ limit D.system := D.isLimit.conePointUniqueUpToIso (limit.isLimit _)
  have hlim : IsAlgebraicSpace B S hS (limit D.system) := D.limitAlgebraicSpace.of_iso e
  have hsep : IsSeparatedOver B S hS (limit D.system) :=
    (isAbsolutelySeparated_iff_isSeparatedOver B S hS hSaff hlim).mp
      (isAbsolutelySeparated_of_isSeparated B S hS hX (isSeparated_of_isIso B S hS e.inv))
  obtain ⟨U₀, f₀, hU₀, hS₀, hE₀⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS
      (D.system.obj (op D.base)) (D.algebraicSpace D.base)).mp (D.quasiCompact D.base)
  have hE₀ := (isEtale_iff_presheaf_of_yoneda B S hS f₀).mp hE₀
  let C := affineChartSystem B S hS (op D.base) D.system ⟨U₀, hU₀⟩ f₀
    (fun {_ _} g ↦ D.transition_affine g)
  let L := C.limitBridgeOfIsSiteSmall hb
  have hq (j) : yoneda.relativelyRepresentable (C.stageMap j) :=
    (D.algebraicSpace j.left.unop).diagonal_representable.of_diag (C.stageMap j)
  have hE (j) := presheaf_of_isPullback B S hS (C.isPullback j).flip hE₀
  have hL := hlim.diagonal_representable.of_diag L.toLimit
  have hK := C.isSiteSmallDiagram_siteDiagram hb
  obtain ⟨k, hk⟩ := exists_isClosedImmersion_pullback_snd_kernelPairToProd hSaff C L hK hq hL
    (presheaf_of_isPullback B S hS L.isPullback.flip hE₀)
    (isClosedImmersion_kernelPairToProd_of_isSeparatedOver B S hS hsep hL)
  obtain ⟨i, hi⟩ := exists_isClosedImmersion_kernelPairToProd hSaff C L hK hq k
    (D.quasiSeparated k.left.unop) (hE k) hk
  have hi₀ := D.algebraicSpace i.left.unop
  exact ⟨i.left.unop, leOfHom i.hom.unop,
    (isAbsolutelySeparated_iff_isSeparatedOver B S hS hSaff hi₀).mpr
      (isSeparatedOver_of_isClosedImmersion_kernelPairToProd B S hS hi₀
        (presheaf_of_isPullback B S hS (C.isPullback i).flip hS₀) (hE i) hi)⟩

/-- The system over the terminal scheme. -/
noncomputable def viewOverIntegers {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) : DescentSituation B (⊤_ Scheme.{u}) B.contains_terminal I :=
  have : Nonempty I := ⟨D.base⟩
  have : IsDirectedOrder I := inferInstance
  have : IsFiltered I := inferInstance
  have : IsCofiltered Iᵒᵖ := inferInstance
  have : IsConnected Iᵒᵖ := IsCofiltered.isConnected Iᵒᵖ
  { system := D.system ⋙ OverShriek.relocalizePresheafFunctor (integersMap B S hS)
    algebraicSpace := fun i ↦ isAlgebraicSpace_relocalize B (B.obj hS) (B.obj B.contains_terminal)
      (integersMap B S hS) _ (D.algebraicSpace i)
    transition_affine := fun f ↦
      isAffineHom_relocalize B S hS B.contains_terminal (integersMap B S hS) (D.transition_affine f)
    quasiCompact := fun i ↦
      isQuasiCompactSpace_relocalize B S hS B.contains_terminal (integersMap B S hS)
        (D.quasiCompact i)
    quasiSeparated := fun i ↦
      isAbsolutelyQuasiSeparated_viewOverIntegers B S hS _ (D.quasiSeparated i)
    limitCone :=
      (OverShriek.relocalizePresheafFunctor (integersMap B S hS)).mapCone D.limitCone
    isLimit := isLimitOfPreserves _ D.isLimit
    limitAlgebraicSpace := isAlgebraicSpace_relocalize B (B.obj hS) (B.obj B.contains_terminal)
      (integersMap B S hS) _ D.limitAlgebraicSpace
    base := D.base }

/-- The view over the terminal scheme of a system that is small for the site is small for the site.
-/
theorem isSiteSmall_viewOverIntegers_system {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hb : Space.IsSiteSmall B S hS D.system) :
    Space.IsSiteSmall B (⊤_ Scheme.{u}) B.contains_terminal (D.viewOverIntegers B S hS).system :=
  hb.map (OverShriek.relocalizePresheafFunctor (integersMap B S hS))

/-- Let `X = lim X_i` be a directed limit of quasi-compact and quasi-separated algebraic spaces
with affine transition morphisms. If `X` is separated, then some `X_i` is. -/
@[stacks 084T]
theorem exists_isAbsolutelySeparated_system_obj_of_isSiteSmall {I : Type u} [Preorder I]
    [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)
    (hb : Space.IsSiteSmall B S hS D.system)
    (hX : IsAbsolutelySeparated B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAbsolutelySeparated B S hS (D.system.obj (op i)) := by
  obtain ⟨i, hi, hres⟩ := exists_isAbsolutelySeparated_system_obj_of_isAffine_of_isSiteSmall
    B (⊤_ Scheme.{u}) B.contains_terminal inferInstance (D.viewOverIntegers B S hS)
    (D.isSiteSmall_viewOverIntegers_system B S hS hb)
    ((isAbsolutelySeparated_viewOverIntegers_iff B S hS D.limitCone.pt).2 hX)
  exact ⟨i, hi, (isAbsolutelySeparated_viewOverIntegers_iff B S hS
    (D.system.obj (op i))).1 hres⟩

end DescentSituation

end Descent

/-! ### Separatedness over a base algebraic space at a late stage -/

section SeparatedOverBase

variable {T Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The base change `X ×_Y T ⟶ X' ×_Y T` of a morphism over `Y`. -/
noncomputable def baseChangeOverMap {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X ⟶ Y)
    (p' : X' ⟶ Y) (a : X ⟶ X') (hcomm : a ≫ p' = p) (u : T ⟶ Y) :
    pullback p u ⟶ pullback p' u :=
  pullback.lift (pullback.fst p u ≫ a) (pullback.snd p u)
    (by rw [Category.assoc, hcomm, pullback.condition])

/-- The base change of `a` lies over `a`. -/
@[reassoc (attr := simp)]
theorem baseChangeOverMap_fst {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X ⟶ Y)
    (p' : X' ⟶ Y) (a : X ⟶ X') (hcomm : a ≫ p' = p) (u : T ⟶ Y) :
    baseChangeOverMap B S hS p p' a hcomm u ≫ pullback.fst p' u = pullback.fst p u ≫ a :=
  pullback.lift_fst _ _ _

/-- The base change of `a` is a morphism over `T`. -/
@[reassoc (attr := simp)]
theorem baseChangeOverMap_snd {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X ⟶ Y)
    (p' : X' ⟶ Y) (a : X ⟶ X') (hcomm : a ≫ p' = p) (u : T ⟶ Y) :
    baseChangeOverMap B S hS p p' a hcomm u ≫ pullback.snd p' u = pullback.snd p u :=
  pullback.lift_snd _ _ _

/-- `X ×_Y T` is the fibre product of `X' ×_Y T` and `X` over `X'`. -/
theorem isPullback_baseChangeOverMap {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X ⟶ Y)
    (p' : X' ⟶ Y) (a : X ⟶ X') (hcomm : a ≫ p' = p) (u : T ⟶ Y) :
    IsPullback (baseChangeOverMap B S hS p p' a hcomm u) (pullback.fst p u)
      (pullback.fst p' u) a := by
  refine IsPullback.of_right ?_ (baseChangeOverMap_fst B S hS p p' a hcomm u)
    (IsPullback.of_hasPullback p' u).flip
  rw [baseChangeOverMap_snd, hcomm]
  exact (IsPullback.of_hasPullback p u).flip

variable {I : Type u} [Preorder I]

/-- The base change of a system over `Y` along `u : T ⟶ Y`. -/
noncomputable def baseChangeOverSystem (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y) :
    Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u where
  obj j := pullback (t.app j) u
  map {j k} φ := baseChangeOverMap B S hS (t.app j) (t.app k) (Dsys.map φ) (by simp) u
  map_id j := by
    refine pullback.hom_ext ?_ ?_ <;> simp
  map_comp {j k l} φ ψ := by
    refine pullback.hom_ext ?_ ?_ <;> simp

/-- The transition morphisms of the base change lie over those of the system. -/
@[reassoc (attr := simp)]
theorem baseChangeOverSystem_map_fst (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y) {j k : Iᵒᵖ} (φ : j ⟶ k) :
    (baseChangeOverSystem B S hS Dsys t u).map φ ≫ pullback.fst (t.app k) u =
      pullback.fst (t.app j) u ≫ Dsys.map φ :=
  pullback.lift_fst _ _ _

/-- The transition morphisms of the base change are morphisms over `T`. -/
@[reassoc (attr := simp)]
theorem baseChangeOverSystem_map_snd (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y) {j k : Iᵒᵖ} (φ : j ⟶ k) :
    (baseChangeOverSystem B S hS Dsys t u).map φ ≫ pullback.snd (t.app k) u =
      pullback.snd (t.app j) u :=
  pullback.lift_snd _ _ _

/-- The base change of a system that is small for the site is small for the site. -/
theorem isSiteSmall_baseChangeOverSystem (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y)
    (hb : Space.IsSiteSmall B S hS Dsys) :
    Space.IsSiteSmall B S hS (baseChangeOverSystem B S hS Dsys t u) := by
  rcases hb with h | hmono
  · exact Or.inl h
  refine .of_mono fun {j k} φ ↦ ?_
  exact (isPullback_baseChangeOverMap B S hS (t.app j) (t.app k) (Dsys.map φ) (by simp)
    u).mono_fst_of_mono (hmono φ)

/-- The projection of the base change to the system. -/
noncomputable def baseChangeOverProj (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y) :
    baseChangeOverSystem B S hS Dsys t u ⟶ Dsys where
  app j := pullback.fst (t.app j) u
  naturality {_ _} φ := baseChangeOverSystem_map_fst B S hS Dsys t u φ

/-- The base change of a cone over a system over `Y`. -/
noncomputable def baseChangeOverCone (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y) (c : Cone Dsys) (g : c.pt ⟶ Y)
    (hg : ∀ j, c.π.app j ≫ t.app j = g) :
    Cone (baseChangeOverSystem B S hS Dsys t u) where
  pt := pullback g u
  π :=
    { app := fun j ↦ baseChangeOverMap B S hS g (t.app j) (c.π.app j) (hg j) u
      naturality := fun {_ _} φ ↦ by
        dsimp only [baseChangeOverSystem, Functor.const_obj_obj, Functor.const_obj_map]
        refine pullback.hom_ext ?_ ?_ <;> simp [c.w] }

/-- The base change of the limit of a directed system over `Y` is the limit of the base changes. -/
noncomputable def isLimitBaseChangeOverCone [IsDirected I (· ≤ ·)] [Nonempty I]
    (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y) (c : Cone Dsys) (g : c.pt ⟶ Y)
    (hg : ∀ j, c.π.app j ≫ t.app j = g) (hc : IsLimit c) :
    IsLimit (baseChangeOverCone B S hS Dsys t u c g hg) := by
  have : IsDirectedOrder I := inferInstance
  have : IsFiltered I := inferInstance
  have : IsCofiltered Iᵒᵖ := inferInstance
  have : IsConnected Iᵒᵖ := IsCofiltered.isConnected Iᵒᵖ
  refine isLimitOfIsPullbackOfIsConnected (baseChangeOverProj B S hS Dsys t u)
    (baseChangeOverCone B S hS Dsys t u c g hg) c
    { hom := pullback.fst g u
      w := fun j ↦ ?_ }
    (fun j ↦ isPullback_baseChangeOverMap B S hS g (t.app j) (c.π.app j) (hg j) u) hc
  exact (baseChangeOverMap_fst B S hS g (t.app j) (c.π.app j) (hg j) u).symm

section BaseChangeOver

variable [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)
  (hY : IsAlgebraicSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
  (t : D.system ⟶ (Functor.const Iᵒᵖ).obj Y) (g : D.limitCone.pt ⟶ Y)
  (hg : ∀ j, D.limitCone.π.app j ≫ t.app j = g) (U : BigFppfOver B S hS)
  (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) (u : yoneda.obj U ⟶ Y)

/-- The base change of a system over a quasi-separated algebraic space `Y` along a morphism from an
affine scheme. -/
noncomputable def DescentSituation.baseChangeOver : DescentSituation B S hS I :=
  haveI : Nonempty I := ⟨D.base⟩
  haveI hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  haveI hUc : CompactSpace ((BigFppfOver.toScheme B S hS).obj U) :=
    Scheme.compactSpace_of_isAffine _
  haveI hUas : IsAlgebraicSpace B S hS (yoneda.obj U) := isAlgebraicSpace_yoneda B S hS U
  haveI hUqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj U) :=
    isAbsolutelyQuasiSeparated_of_isAbsolutelySeparated B S hS _
      (isAbsolutelySeparated_of_isSeparated_to_affine B S hS U hU (𝟙 (yoneda.obj U))
        (isSeparated_of_isIso B S hS (𝟙 (yoneda.obj U))))
  { system := baseChangeOverSystem B S hS D.system t u
    algebraicSpace := fun i ↦
      isAlgebraicSpace_pullback B S hS (t.app (op i)) u (D.algebraicSpace i) hUas hY
    transition_affine := fun {i j} φ ↦
      isAffineHom_of_isPullback
        (isPullback_baseChangeOverMap B S hS (t.app i) (t.app j) (D.system.map φ)
          (by simp) u).flip (D.transition_affine φ)
    quasiCompact := fun i ↦
      isQuasiCompactSpace_pullback B S hS (t.app (op i)) u (D.algebraicSpace i) hY
        (D.quasiCompact i) (isQuasiCompactSpace_yoneda_obj B S hS hUc) hYqs
    quasiSeparated := fun i ↦
      isAbsolutelyQuasiSeparated_pullback B S hS (t.app (op i)) u (D.algebraicSpace i)
        hUas hY (D.quasiSeparated i) hUqs
    limitCone := baseChangeOverCone B S hS D.system t u D.limitCone g hg
    isLimit := isLimitBaseChangeOverCone B S hS D.system t u D.limitCone g hg D.isLimit
    limitAlgebraicSpace := isAlgebraicSpace_pullback B S hS g u D.limitAlgebraicSpace hUas hY
    base := D.base }

end BaseChangeOver

/-- Let `v : U ⟶ X` be a surjective étale chart such that `v ≫ f` factors through `u : Z ⟶ Y`. If
the base change of `f : X ⟶ Y` along `u` is separated, then so is `f`. -/
theorem isSeparated_of_isSeparated_pullbackSnd_of_etaleChart_factorization
    {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    {U : BigFppfOver B S hS} {v : yoneda.obj U ⟶ X}
    (hvS : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) v)
    (hvE : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) v)
    {u : Z ⟶ Y} (w : yoneda.obj U ⟶ Z) (hw : v ≫ f = w ≫ u)
    (hsep : IsSeparated B S hS (pullback.snd f u)) :
    IsSeparated B S hS f := by
  have := DCAG.Descent.isLocalAtTarget_fppfPrecoverage
    (@_root_.AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})
  have hdiag : yoneda.relativelyRepresentable (pullback.diagonal f) :=
    relativelyRepresentable_pullbackDiagonal B S hS f hX
  have hrep : yoneda.relativelyRepresentable v := hvS.rep
  refine presheaf_of_etale_cover B S hS _ hdiag fun a h ↦ ?_
  refine ⟨hrep.pullback (h ≫ pullback.fst f f), hrep.snd (h ≫ pullback.fst f f),
    hvS.property _ _ _ (hrep.isPullback (h ≫ pullback.fst f f)),
    hvE.property _ _ _ (hrep.isPullback (h ≫ pullback.fst f f)), ?_⟩
  refine DCAG.SeparationLocal.DiagonalProp.prop_snd_of_factorization B S hS hsep hdiag
    (yoneda.map (hrep.snd (h ≫ pullback.fst f f)) ≫ h)
    (hrep.fst (h ≫ pullback.fst f f) ≫ w) ?_
  conv_rhs => rw [Category.assoc, ← hw, ← Category.assoc, hrep.w (h ≫ pullback.fst f f)]
  simp

/-- Let `q₀ : U₀ ⟶ X₀` be an affine étale atlas of the stage `X₀`. The morphism `X_i ⟶ Y` is
separated if its base change to `U₀` is. -/
theorem DescentSituation.isSeparated_app_of_isSeparated_pullbackSnd [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (t : D.system ⟶ (Functor.const Iᵒᵖ).obj Y)
    {U₀ : BigFppfOver B S hS} (hU₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀))
    {q₀ : yoneda.obj U₀ ⟶ D.system.obj (op D.base)}
    (hs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q₀)
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q₀) {i : I} (hi : D.base ≤ i)
    (hsep : IsSeparated B S hS (pullback.snd (t.app (op i)) (q₀ ≫ t.app (op D.base)))) :
    IsSeparated B S hS (t.app (op i)) := by
  have hτ : D.system.map (homOfLE hi).op ≫ t.app (op D.base) = t.app (op i) := by simp
  obtain ⟨W, v, wq, hpb⟩ := D.transition_affine (homOfLE hi).op ⟨U₀, hU₀⟩ q₀
  refine isSeparated_of_isSeparated_pullbackSnd_of_etaleChart_factorization B S hS
    (D.algebraicSpace i) (t.app (op i)) (presheaf_of_isPullback B S hS hpb.flip hs)
    (presheaf_of_isPullback B S hS hpb.flip he) (yoneda.map wq) ?_ hsep
  rw [← hτ]
  simp only [← Category.assoc, hpb.w]

/-- Let `X = lim X_i` be a directed limit of quasi-compact and quasi-separated algebraic spaces
over a quasi-separated algebraic space `Y`, with affine transition morphisms. If `X ⟶ Y` is
separated, then `X_i ⟶ Y` is separated for all large `i`. -/
@[stacks 086X]
theorem DescentSituation.exists_isSeparated_system_app_of_isSiteSmall [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hb : Space.IsSiteSmall B S hS D.system)
    (hY : IsAlgebraicSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (t : D.system ⟶ (Functor.const Iᵒᵖ).obj Y) (f : D.limitCone.pt ⟶ Y)
    (hf : ∀ j, D.limitCone.π.app j ≫ t.app j = f) (hsep : IsSeparated B S hS f) :
    ∃ i, D.base ≤ i ∧ ∀ k, i ≤ k → IsSeparated B S hS (t.app (op k)) := by
  have : Nonempty I := ⟨D.base⟩
  obtain ⟨U₀, q₀, hU₀, hq₀S, hq₀E⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS
      (D.system.obj (op D.base)) (D.algebraicSpace D.base)).mp (D.quasiCompact D.base)
  have hlim : IsAbsolutelySeparated B S hS
      (D.baseChangeOver B S hS hY hYqs t f hf U₀ hU₀ (q₀ ≫ t.app (op D.base))).limitCone.pt :=
    isAbsolutelySeparated_of_isSeparated_to_affine B S hS U₀ hU₀
      (pullback.snd f (q₀ ≫ t.app (op D.base)))
      (isSeparated_pullback B S hS _ (q₀ ≫ t.app (op D.base)) hsep)
  obtain ⟨i, hbi₀, hi⟩ := exists_isAbsolutelySeparated_system_obj_of_isSiteSmall B S hS
    (D.baseChangeOver B S hS hY hYqs t f hf U₀ hU₀ (q₀ ≫ t.app (op D.base)))
    (isSiteSmall_baseChangeOverSystem B S hS D.system t (q₀ ≫ t.app (op D.base)) hb) hlim
  have hbi : D.base ≤ i := hbi₀
  have hsepi : IsSeparated B S hS (pullback.snd (t.app (op i)) (q₀ ≫ t.app (op D.base))) :=
    (isSeparated_pullbackSnd_iff_isAbsolutelySeparated B S hS (D.algebraicSpace i)
      (t.app (op i)) U₀ hU₀ (q₀ ≫ t.app (op D.base))).mpr hi
  have hstage : IsSeparated B S hS (t.app (op i)) :=
    D.isSeparated_app_of_isSeparated_pullbackSnd B S hS t hU₀ hq₀S
      ((isEtale_iff_presheaf_of_yoneda B S hS q₀).mp hq₀E) hbi hsepi
  refine ⟨i, hbi, fun k hik ↦ ?_⟩
  have hk : D.system.map (homOfLE hik).op ≫ t.app (op i) = t.app (op k) := by simp
  rw [← hk]
  exact isSeparated_comp B S hS _ _
    (isSeparated_of_isAffineHom B S hS (D.system.map (homOfLE hik).op)
      (D.algebraicSpace k) (D.algebraicSpace i) (D.transition_affine _)) hstage

end SeparatedOverBase

end AlgebraicGeometry.Space
