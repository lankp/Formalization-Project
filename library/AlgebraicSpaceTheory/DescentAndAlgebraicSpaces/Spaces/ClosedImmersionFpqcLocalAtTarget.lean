/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SubobjectFlatDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ClosedImmersionLocalCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionMiddle
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffineSeparated
public import SchemeTheory.TopologiesOnSchemes.Fpqc.DisjointUnion
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae
import Preliminaries.CohomologyOfSheaves.RestrictExact
import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
import Preliminaries.ModulesOnSites.IdealSubsheaf
import Preliminaries.ModulesOnSites.Sheaf.EpiOver
import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
import SchemeTheory.Divisors.AssociatedPoints.Finiteness
import SchemeTheory.Divisors.IdealEquality
import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
import SchemeTheory.Divisors.SequenceSpreadingOut
import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
import SchemeTheory.Schemes.IdealSheafAffine
import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Closed immersions are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.coproduct_locallySurjective`: the disjoint union of presheaves maps
  locally surjectively to the disjoint union of sheaves.
* `AlgebraicGeometry.Space.isClosedImmersion_isLocalAtTarget_fpqc`: being a closed immersion is
  fpqc local on the base.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe t u v w

namespace AlgebraicGeometry.Space

/-- The base change of `f` among algebraic spaces is a closed immersion if and only if that among
presheaves is. -/
private theorem closedImmersion_pullback_iff
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Z ⟶ Y) :
    IsClosedImmersion B S hS (pullback.snd f g).hom ↔
      IsClosedImmersion B S hS (pullback.snd f.hom g.hom) := by
  let Q := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsClosedImmersion.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  have : Q.RespectsIso := MorphismProperty.relative_respectsIso _
  have := MorphismProperty.RespectsIso.inverseImage Q
    (ObjectProperty.ι _ : AlgebraicSpaces B S hS ⥤ _)
  exact (Q.inverseImage (ObjectProperty.ι _)).pullback_snd_iff_of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f g)

/-- A morphism is a closed immersion if and only if its base changes to affine schemes are. -/
private theorem closedImmersion_iff_affine_tests
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    IsClosedImmersion B S hS f.hom ↔
      ∀ (T : BigAffineFppf B S hS)
        (g : schemeSpace ((BigAffineFppf.inclusion B S hS).obj T) ⟶ Y),
        IsClosedImmersion B S hS (pullback.snd f g).hom := by
  have h := (isClosedImmersion_tfae B S hS X.property Y.property f.hom).out 1 3
  refine h.trans ⟨fun hf T g ↦ (closedImmersion_pullback_iff B S hS f g).2
      (hf _ g.hom (BigAffineFppf.isAffine_toScheme_obj B S hS T)), fun hf U g hU ↦ ?_⟩
  exact (closedImmersion_pullback_iff B S hS f (ObjectProperty.homMk g : schemeSpace U ⟶ Y)).1
    (hf ⟨U, hU⟩ (ObjectProperty.homMk g))

/-- If a sheaf `G` is the disjoint union of sheaves `F i`, then the morphism to `G` from their
disjoint union as presheaves is locally surjective. -/
theorem coproduct_locallySurjective
    {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)
    {I : Type t} [HasColimitsOfShape (Discrete I) (Type u)] (F : I → Sheaf J (Type u))
    {G : Sheaf J (Type u)}
    (ι : ∀ i, F i ⟶ G) (hG : IsColimit (Cofan.mk G ι)) :
    Presheaf.IsLocallySurjective J (Sigma.desc fun i ↦ (ι i).hom) := by
  let q := Sigma.desc fun i ↦ (ι i).hom
  let R : Subfunctor G.obj := Subfunctor.range q
  let H : Sheaf J (Type u) :=
    ⟨(R.sheafify J).toFunctor, (isSheaf_iff_isSheaf_of_type J _).2
      (R.sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type J G.obj).1 G.property))⟩
  let m : H ⟶ G := ⟨(R.sheafify J).ι⟩
  let η (i : I) : F i ⟶ H :=
    ⟨Sigma.ι (fun i ↦ (F i).obj) i ≫ Subfunctor.toRangeSheafify J q⟩
  have hη (i : I) : η i ≫ m = ι i := by
    ext1
    ext X x
    change ((Subfunctor.toRange q).app X ((Sigma.ι (fun i ↦ (F i).obj) i).app X x)).val =
      (ι i).hom.app X x
    rw [Subfunctor.toRange_app_val]
    exact congrArg (fun f ↦ f.app X x) (Sigma.ι_comp_desc (fun i ↦ (ι i).hom) i)
  have hid : hG.desc (Cofan.mk H η) ≫ m = 𝟙 G := hG.hom_ext fun ⟨i⟩ ↦
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ m) (hG.fac (Cofan.mk H η) ⟨i⟩)).trans <|
      (hη i).trans (Category.comp_id (ι i)).symm
  refine (Presheaf.isLocallySurjective_iff_range_sheafify_eq_top' J q).2 ?_
  ext X x
  have hx : ((hG.desc (Cofan.mk H η)).hom.app X x).val = x :=
    congrArg (fun f : G ⟶ G ↦ f.hom.app X x) hid
  exact ⟨fun _ ↦ trivial, fun _ ↦ hx ▸ ((hG.desc (Cofan.mk H η)).hom.app X x).property⟩

/-- The images of the members of a disjoint union of algebraic spaces form a Zariski covering. -/
private theorem isZariskiCover_range_of_isColimit
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {n : ℕ} {Y : Fin n → AlgebraicSpaces B S hS} {Y₀ : AlgebraicSpaces B S hS}
    {ιY : ∀ i, Y i ⟶ Y₀}
    (hY : IsColimit (Cofan.mk ((algebraicSpacesToSheaf B S hS).obj Y₀)
      fun i ↦ (algebraicSpacesToSheaf B S hS).map (ιY i))) :
    IsZariskiCover B S hS (ULift.{u} (Fin n)) fun i ↦ Subfunctor.range (ιY i.down).hom := by
  refine ⟨fun i ↦ isOpenSubspace_subfunctorRange B S hS (Y i.down).property
    (coproductIncl_isOpenImmersion B S hS _ _ _ hY i.down), ?_⟩
  let R (i : ULift.{u} (Fin n)) := (Subfunctor.range (ιY i.down).hom).toFunctor
  have hs : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ (ιY i).hom) := coproduct_locallySurjective _ _ _ hY
  have he : (Sigma.desc fun i ↦ Subfunctor.toRange (ιY i).hom ≫ Sigma.ι R ⟨i⟩) ≫
      (Sigma.desc fun i ↦ (Subfunctor.range (ιY i.down).hom).ι) =
        Sigma.desc fun i ↦ (ιY i).hom :=
    Sigma.hom_ext _ _ fun i ↦ by simp [R]
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ he

/-- Let the base change of `g : X₀ ⟶ Y₀` along an open immersion `Y ⟶ Y₀` be a closed immersion.
Then so is its base change to the image of `Y`. -/
private theorem isClosedImmersion_pullback_snd_range_of_isPullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y X₀ Y₀ : AlgebraicSpaces B S hS} {f : X ⟶ Y} {ιX : X ⟶ X₀} {ιY : Y ⟶ Y₀}
    {g : X₀ ⟶ Y₀} (hs : IsPullback ιX.hom f.hom g.hom ιY.hom)
    (hopen : IsOpenImmersion B S hS ιY.hom) (hf : IsClosedImmersion B S hS f.hom) :
    IsClosedImmersion B S hS (pullback.snd g.hom (Subfunctor.range ιY.hom).ι) := by
  let Q := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsClosedImmersion.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  have : Q.RespectsIso := MorphismProperty.relative_respectsIso _
  have := mono_of_isOpenImmersion B S hS _ hopen
  let e := asIso (Subfunctor.toRange ιY.hom)
  have sq : IsPullback ιX.hom (f.hom ≫ e.hom) g.hom (Subfunctor.range ιY.hom).ι :=
    hs.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp) (by simp [e])
  exact (Q.pullback_snd_iff_of_isPullback sq).2 ((Q.cancel_right_of_respectsIso _ _).2 hf)

/-- A morphism is a closed immersion if its base changes to a Zariski covering are. -/
private theorem isClosedImmersion_of_isZariskiCover
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}
    (g : X ⟶ Y) {I : Type u} (U : I → Subfunctor Y.obj) (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, IsClosedImmersion B S hS (pullback.snd g.hom (U i).ι)) :
    IsClosedImmersion B S hS g.hom := by
  have h' := (isClosedImmersion_tfae B S hS X.property Y.property g.hom).out 1 5
  exact h'.2 ⟨I, U, hU, h⟩

/-- A disjoint union of finitely many closed immersions is a closed immersion. -/
private theorem closedImmersion_preserved_by_finite_coproducts
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (n : ℕ)
    (X Y : Fin n → AlgebraicSpaces B S hS) (f : ∀ i, X i ⟶ Y i) (X₀ Y₀ : AlgebraicSpaces B S hS)
    (ιX : ∀ i, X i ⟶ X₀) (ιY : ∀ i, Y i ⟶ Y₀) (g : X₀ ⟶ Y₀) (hX : IsColimit (Cofan.mk X₀ ιX))
    (hY : IsColimit (Cofan.mk Y₀ ιY)) (hcomm : ∀ i, f i ≫ ιY i = ιX i ≫ g)
    (hf : ∀ i, IsClosedImmersion B S hS (f i).hom) : IsClosedImmersion B S hS g.hom := by
  let A := algebraicSpacesToSheaf B S hS
  have : PreservesColimitsOfShape (Discrete (Fin n)) A :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape A
  have hx := isColimitMapCoconeCofanMkEquiv A _ _ (isColimitOfPreserves A hX)
  have hy := isColimitMapCoconeCofanMkEquiv A _ _ (isColimitOfPreserves A hY)
  have hp (i : Fin n) : IsPullback (A.map (ιX i)) (A.map (f i)) (A.map g) (A.map (ιY i)) :=
    ((FinitaryExtensive.isVanKampen_finiteCoproducts hy) (Cofan.mk (A.obj X₀) fun i ↦ A.map (ιX i))
      (Discrete.natTrans fun i ↦ A.map (f i.as)) (A.map g)
      (NatTrans.ext (funext fun i ↦ (A.map_comp _ _).symm.trans
        ((congrArg A.map (hcomm i.as)).trans (A.map_comp _ _))))
      (NatTrans.Equifibered.of_discrete _)).1 ⟨hx⟩ ⟨i⟩
  refine isClosedImmersion_of_isZariskiCover B S hS g _
    (isZariskiCover_range_of_isColimit B S hS hy) fun i ↦ ?_
  exact isClosedImmersion_pullback_snd_range_of_isPullback B S hS
    ((hp i.down).map (sheafToPresheaf _ (Type u)))
    (coproductIncl_isOpenImmersion B S hS _ _ _ hy i.down) (hf i.down)

/-- Closed immersions of schemes are monomorphisms. -/
private theorem isClosedImmersion_le_monomorphisms :
    (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) ≤
      MorphismProperty.monomorphisms Scheme.{u} :=
  fun _ _ z (_ : _root_.AlgebraicGeometry.IsClosedImmersion z) ↦ inferInstanceAs (Mono z)

/-- Closed immersions of schemes are affine. -/
private theorem inverseImage_isClosedImmersion_le_isAffineHom
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) ≤ (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) :=
  fun _ _ z (_ : _root_.AlgebraicGeometry.IsClosedImmersion
    ((BigFppfOver.toScheme B S hS).map z)) ↦
    inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map z))

/-- A morphism of the site is a closed immersion of schemes if its composite with an isomorphism of
presheaves is a closed immersion. -/
private theorem isClosedImmersion_toScheme_map_of_iso_comp
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V : BigFppfOver B S hS}
    (e : P ≅ yoneda.obj U) (w : U ⟶ V)
    (h : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (e.hom ≫ yoneda.map w)) :
    _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map w) := by
  let Q : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
  have : Q.RespectsIso := MorphismProperty.relative_respectsIso _
  exact (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@AlgebraicGeometry.IsClosedImmersion.{u}) w).1
    ((MorphismProperty.cancel_left_of_respectsIso (P := Q) e.hom (yoneda.map w)).1 h)

/-- A morphism has a property that respects isomorphisms if its base change along the identity has
it. -/
private theorem of_pullback_snd_id {C : Type*} [Category* C] (P : MorphismProperty C)
    [P.RespectsIso] {X Y : C} (f : X ⟶ Y) [HasPullback f (𝟙 Y)]
    (h : P (pullback.snd f (𝟙 Y))) : P f := by
  have : IsIso (pullback.fst f (𝟙 Y)) :=
    (IsPullback.of_hasPullback f (𝟙 _)).isIso_fst_of_isIso (IsIso.id _)
  refine (P.cancel_left_of_respectsIso (pullback.fst f (𝟙 Y)) f).1 ?_
  rwa [pullback.condition, Category.comp_id]

/-- Let `g : T' ⟶ T` be a surjective flat morphism of affine schemes. A morphism from an algebraic
space to `T` is a closed immersion if its base change along `g` is. See also [SGA, 3 IV 6.4.1]. -/
private theorem closedImmersion_descends_affine_fpqc
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T T' : BigAffineFppf B S hS)
    (g : T' ⟶ T)
    (hgFlat : Flat ((BigAffineFppf.toScheme B S hS).map g))
    (hgSurjective : Surjective ((BigAffineFppf.toScheme B S hS).map g))
    (X : AlgebraicSpaces B S hS)
    (f : X ⟶ schemeSpace
      ((BigAffineFppf.inclusion B S hS).obj T))
    (hf : IsClosedImmersion B S hS
      (pullback.snd f (schemeSpaceMap ((BigAffineFppf.inclusion B S hS).map g))).hom) :
    IsClosedImmersion B S hS f.hom := by
  let Q := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsClosedImmersion.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  have : Q.RespectsIso := MorphismProperty.relative_respectsIso _
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : X.obj ⟶ yoneda.obj ((BigAffineFppf.inclusion B S hS).obj T),
      f₀ = f.hom := ⟨f.hom, rfl⟩
  rw [← hf₀]
  let g₀ := (BigAffineFppf.inclusion B S hS).map g
  have (T₀ : BigAffineFppf B S hS) : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((BigAffineFppf.inclusion B S hS).obj T₀)) := T₀.property
  have hqc : QuasiCompact ((BigFppfOver.toScheme B S hS).map g₀) := inferInstance
  have hr : Q (pullback.snd f₀ (yoneda.map g₀)) := by
    rw [hf₀]
    exact (closedImmersion_pullback_iff B S hS f (schemeSpaceMap g₀)).1 hf
  have sqA : IsPullback (pullback.fst f₀ (yoneda.map g₀)) (pullback.snd f₀ (yoneda.map g₀)) f₀
      (yoneda.map g₀ ≫ 𝟙 _) := by
    rw [Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨bb, v, i, k, w, -, csqSite, e, he, -⟩ := exists_affineCandidate_of_isPullback sqA
    (MorphismProperty.relative_monotone (inverseImage_isClosedImmersion_le_isAffineHom B S hS) _ hr)
    inferInstance inferInstance hgSurjective hgFlat
  have csq := csqSite.map (BigFppfOver.toScheme B S hS)
  have hi : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map i) :=
    MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      csq.flip ⟨⟨hgSurjective, hgFlat⟩, hqc⟩
      (isClosedImmersion_toScheme_map_of_iso_comp B S hS e w (by rwa [he]))
  have hT := isAlgebraicSpace_yoneda B S hS ((BigAffineFppf.inclusion B S hS).obj T)
  exact of_pullback_snd_id Q f₀ (presheaf_pullback_snd_of_isPullback_of_le_monomorphisms_of_flat
    isClosedImmersion_le_monomorphisms X.property.isSheaf hT.isSheaf
    (isAlgebraicSpace_pullback B S hS f₀ (𝟙 _) X.property hT hT) sqA hr hgSurjective hgFlat
    hqc hi csq e he)

/-- **Stacks 0420.** Being a closed immersion is local on the base for the fpqc topology on the
algebraic spaces over `S`. -/
@[stacks 0420, sga "3 IV 6.4.1" "(N')"]
theorem isClosedImmersion_isLocalAtTarget_fpqc
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦ IsClosedImmersion B S hS f.hom)
      (Topology.precoverage.{u, v} .fpqc B S hS) :=
  isLocalAtTarget_fpqc_of_affineDescent B S hS _
    (closedImmersion_preserved_by_finite_coproducts B S hS)
    (closedImmersion_iff_affine_tests B S hS)
    (closedImmersion_descends_affine_fpqc B S hS)

end AlgebraicGeometry.Space

end
