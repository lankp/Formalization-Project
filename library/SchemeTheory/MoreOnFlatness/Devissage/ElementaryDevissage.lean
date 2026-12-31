/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/ElementaryDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; reduced to the
declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.IrreducibleFibres
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.IntegralFamily
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Restriction
public import SchemeTheory.MoreOnFlatness.Devissage.Defs
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import SchemeTheory.MoreOnFlatness.FiniteOverSmoothFactorization
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.FiniteTypeModuleLocalStructure
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteOverSmoothAffine
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstructible
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.GeometricComponents
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.Schemes.IdealSheafEqToHom

/-!
# Existence of elementary dévissages

Let $f : X → S$ be locally of finite type, let $F$ be a quasi-coherent module of finite type on $X$
and let $x$ be a point of the support of $F$. Then there is an elementary dévissage of $F$ at $x$.

## Main results

* `AlgebraicGeometry.exists_elementaryDevissage`

## References

* [Stacks Project, Tag 057S](https://stacks.math.columbia.edu/tag/057S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.AffineBaseChangeIso DCAG.AlgebraicGeometry.AffinePushforward

universe u

namespace AlgebraicGeometry

namespace ElementaryDevissage

/-- Let the fibre of `Z` over `f x` have the support of `F` on the fibre of `f` as its image. If `x`
lies in the support, then it is the image of a point of `Z`. -/
private theorem exists_point_of_mem_supp {X S Z : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X)
    (F : X.Modules) (x : X)
    (hRange : Set.range (fun z : (i ≫ f).fiber (f x) => i ((i ≫ f).fiberι (f x) z)) =
      f.fiberι (f x) '' SheafOfModules.supp
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (hSupport : f.asFiber x ∈ SheafOfModules.supp
      ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    ∃ z : Z, i z = x ∧ (i ≫ f) z = f x := by
  have hxImage := Set.mem_image_of_mem (f.fiberι (f x)) hSupport
  rw [← hRange] at hxImage
  obtain ⟨w, hw⟩ := hxImage
  have hix : i ((i ≫ f).fiberι (f x) w) = x := by
    simpa only [Scheme.Hom.fiberι_asFiber] using hw
  exact ⟨(i ≫ f).fiberι (f x) w, hix, congrArg f hix⟩

/-- The dimension at a point of the support on the fibre does not change under restriction to open
subschemes. -/
private theorem topologicalKrullDimAt_supp_resLE {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    [F.IsFiniteType] (x : X) (U : X.Opens) (V : S.Opens) (hxU : x ∈ U) (hUV : U ≤ f ⁻¹ᵁ V)
    (hx : f.asFiber x ∈ SheafOfModules.supp
      ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    let f' := f.resLE V U hUV
    let x' : U.toScheme := ⟨x, hxU⟩
    let F' := (Scheme.Modules.pullback U.ι).obj F
    let T' := SheafOfModules.supp
      ((Scheme.Modules.pullback (f'.fiberι (f' x'))).obj F')
    ∃ hx' : f'.asFiber x' ∈ T',
      topologicalKrullDimAt T' ⟨f'.asFiber x', hx'⟩ =
        topologicalKrullDimAt
          (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
          ⟨f.asFiber x, hx⟩ := by
  have hFt : ((Scheme.Modules.pullback U.ι).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType U.ι.toLRSHom.toShHom F
  obtain ⟨j, hj, hjι⟩ := exists_isOpenEmbedding_supp_fiber f F V U hUV (Iso.refl _)
    (f.resLE V U hUV ⟨x, hxU⟩) (Scheme.Hom.coe_resLE_apply f hUV ⟨x, hxU⟩)
  have hx' : (f.resLE V U hUV).asFiber ⟨x, hxU⟩ ∈ SheafOfModules.supp ((Scheme.Modules.pullback
      ((f.resLE V U hUV).fiberι (f.resLE V U hUV ⟨x, hxU⟩))).obj
        ((Scheme.Modules.pullback U.ι).obj F)) := by
    rw [DCAG.Modules.supp_pullback, Set.mem_preimage, Scheme.Hom.fiberι_asFiber] at hx
    rw [DCAG.Modules.supp_pullback, DCAG.Modules.supp_pullback, Set.mem_preimage, Set.mem_preimage]
    exact (congrArg (fun z ↦ U.ι z ∈ SheafOfModules.supp F)
      (Scheme.Hom.fiberι_asFiber (f.resLE V U hUV) ⟨x, hxU⟩)).mpr hx
  refine ⟨hx', (hj.topologicalKrullDimAt_eq _).symm.trans (congrArg _ (Subtype.ext
    ((f.fiberι (f x)).isEmbedding.injective ((hjι _).trans ?_))))⟩
  exact (congrArg U.ι (Scheme.Hom.fiberι_asFiber _ _)).trans (Scheme.Hom.fiberι_asFiber f x).symm

/-- Let `i : Z ⟶ X` be a closed immersion whose image on the fibre over `f x` is `T`. Then the
dimension of `T` at `x` is the dimension of the fibre of `Z` at the point over `x`. -/
theorem topologicalKrullDimAt_fiber_eq_supp {X S Z : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X)
    [IsClosedImmersion i] (x : X) (T : Set (f.fiber (f x)))
    (hRange : Set.range (fun z : (i ≫ f).fiber (f x) => i ((i ≫ f).fiberι (f x) z)) =
      f.fiberι (f x) '' T)
    (hx : f.asFiber x ∈ T) (z : Z) (hiz : i z = x) :
    topologicalKrullDimAt T ⟨f.asFiber x, hx⟩ =
      topologicalKrullDimAt ((i ≫ f).fiber (f x))
        (((i ≫ f).fiberHomeo (f x)).symm ⟨z, by simp [hiz]⟩) := by
  let k := Scheme.Hom.fiberMapComp i f (f x)
  have : IsClosedImmersion k := Scheme.Hom.fiberMapComp_isClosedImmersion i f (f x)
  have hk (w) : f.fiberι (f x) (k w) = i ((i ≫ f).fiberι (f x) w) :=
    Scheme.apply_eq_of_comp_eq (Scheme.Hom.fiberMapComp_fiberι i f (f x)) w
  have hT : Set.range k = T := by
    apply (f.fiberι (f x)).isEmbedding.injective.image_injective
    rw [← hRange, ← Set.range_comp]
    exact congrArg Set.range (funext hk)
  let e := k.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hT)
  have he : e (((i ≫ f).fiberHomeo (f x)).symm ⟨z, by simp [hiz]⟩) = ⟨f.asFiber x, hx⟩ := by
    refine Subtype.ext ((f.fiberι (f x)).isEmbedding.injective ((hk _).trans ?_))
    rw [Scheme.Hom.fiberι_fiberHomeo_symm, Scheme.Hom.fiberι_asFiber]
    exact hiz
  rw [← he]
  exact (topologicalKrullDimAt_eq_of_homeomorph e _).symm

/-- Let `i : Z ⟶ X` be a closed immersion of affine schemes over an affine scheme `S`, let
`v : V ⟶ S` be étale and let `p : U ⟶ Z` be étale over `V`, with `U` and `V` affine. Then `p` is the
base change of an étale morphism `W ⟶ X` over `V` with `W` affine. -/
private theorem exists_etale_isPullback {X S Z U V : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsAffine X] (f : X ⟶ S) [IsAffine S] {v : V ⟶ S} [IsAffine V] [Etale v] (p : U ⟶ Z)
    [Etale p] [IsAffine U] (q : U ⟶ V) (h : p ≫ i ≫ f = q ≫ v) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X) (b : W ⟶ V) (j : U ⟶ W), IsAffine W ∧ Etale w ∧
      w ≫ f = b ≫ v ∧ IsPullback p j i w ∧ j ≫ b = q := by
  let x₁ := pullback.fst f v
  let i₁ := pullback.snd i x₁
  let u : U ⟶ pullback i x₁ := pullback.lift p (pullback.lift (p ≫ i) q
    ((Category.assoc _ _ _).trans h)) (pullback.lift_fst _ _ _).symm
  have hu : u ≫ pullback.fst i x₁ = p := pullback.lift_fst _ _ _
  have hu' : u ≫ i₁ ≫ pullback.snd f v = q := by simp [u, i₁]
  have : Etale (u ≫ pullback.fst i x₁) := hu ▸ ‹Etale p›
  have : Etale u := .of_comp u (pullback.fst i x₁)
  obtain ⟨W, w, hW, hw, e, he⟩ := DCAG.Etale.exists_etale_lift_of_isClosedImmersion i₁ u
  have sq : IsPullback u (e.hom ≫ pullback.snd i₁ w) i₁ w := .of_iso_pullback
    ⟨by rw [← he, Category.assoc, Category.assoc, pullback.condition]⟩ e he rfl
  refine ⟨W, w ≫ x₁, w ≫ pullback.snd f v, e.hom ≫ pullback.snd i₁ w, hW, inferInstance,
    by simp [x₁, pullback.condition], ?_, ?_⟩
  · simpa only [hu] using sq.paste_horiz (IsPullback.of_hasPullback i x₁)
  · rw [← Category.assoc, ← sq.w, Category.assoc, hu']

/-- Let `i` and `j` be closed immersions in a commutative square. If `p` induces an isomorphism of
the residue fields at `u`, then so does `w` at `j u`. -/
private theorem isIso_residueFieldMap_of_isClosedImmersion {X Z U W : Scheme.{u}} {i : Z ⟶ X}
    {w : W ⟶ X} {p : U ⟶ Z} {j : U ⟶ W} [IsClosedImmersion i] [IsClosedImmersion j]
    (h : p ≫ i = j ≫ w) (u : U) [hp : IsIso (p.residueFieldMap u)] :
    IsIso (w.residueFieldMap (j u)) := by
  have hc : IsIso ((j ≫ w).residueFieldMap u) := by
    rw [← h, Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' (i.isIso_residueFieldMap_of_surjectiveOnStalks (p u)) hp
  have := j.isIso_residueFieldMap_of_surjectiveOnStalks u
  have hc' : IsIso (w.residueFieldMap (j u) ≫ j.residueFieldMap u) := by
    rw [← Scheme.residueFieldMap_comp]
    exact hc
  exact (isIso_comp_right_iff _ _).1 hc'

/-- Let `i : Z ⟶ X` be a closed immersion of finite presentation of affine schemes over an affine
scheme `S`, let `G` be a quasi-coherent module on `Z` with direct image `F` and let `p : U ⟶ Z` be
étale over an étale `V ⟶ S`, with `U` and `V` affine. There are an affine étale `W ⟶ X` over `V` and
a closed immersion `U ⟶ W` of finite presentation such that the direct image of the inverse image of
`G` is the inverse image of `F`. -/
private theorem exists_etale_isClosedImmersion {X S Z U V : Scheme.{u}} {i : Z ⟶ X}
    (hi : IsClosedImmersion i) (hfp : FinitePresentation i) [IsAffine X] {f : X ⟶ S} [IsAffine S]
    {F : X.Modules} {G : Z.Modules} (hG : G.IsQuasicoherent)
    (e : (Scheme.Modules.pushforward i).obj G ≅ F) {v : V ⟶ S} [IsAffine V] [Etale v] {p : U ⟶ Z}
    [Etale p] [IsAffine U] {q : U ⟶ V} (h : p ≫ i ≫ f = q ≫ v) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X) (b : W ⟶ V) (j : U ⟶ W), IsAffine W ∧ Etale w ∧
      w ≫ f = b ≫ v ∧ p ≫ i = j ≫ w ∧ j ≫ b = q ∧ IsClosedImmersion j ∧ FinitePresentation j ∧
      Nonempty ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback p).obj G) ≅
        (Scheme.Modules.pullback w).obj F) := by
  obtain ⟨W, w, b, j, hW, hw, hwb, sq, hjb⟩ := exists_etale_isPullback i f p q h
  have : IsAffine Z := isAffine_of_isAffineHom i
  have := isIso_baseChangeNatTrans_of_isAffineHom sq G
  exact ⟨W, w, b, j, hW, hw, hwb, sq.w, hjb, MorphismProperty.of_isPullback sq hi,
    ⟨MorphismProperty.of_isPullback sq hfp.1, MorphismProperty.of_isPullback sq hfp.2.1,
      MorphismProperty.of_isPullback sq hfp.2.2⟩,
    ⟨(asIso ((baseChangeNatTrans sq.w).app G)).symm ≪≫ (Scheme.Modules.pullback w).mapIso e⟩⟩

/-- A quasi-coherent module of finite type on an affine scheme over an affine scheme has an
elementary dévissage at every point of its support. -/
private theorem exists_of_isAffine {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine X] [IsAffine S]
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    Nonempty (ElementaryDevissage f F x hx) := by
  obtain ⟨Z, i, G, eQ, hi, hfp, hGqc, hGft, hRange⟩ :=
    exists_finitePresentation_closedSubscheme_fiber_eq_supp f F (f x)
  obtain ⟨z, rfl, -⟩ := exists_point_of_mem_supp f i F x hRange hx
  have : IsAffine Z := isAffine_of_isAffineHom i
  obtain ⟨n, hn, U, V, Y, h, π, hU, hV, hcomm, hsmooth, hintegral, hfinite, hsingle, ⟨hπ, hpure⟩, -,
    hVaff, hYaff, hUaff⟩ := exists_finite_over_smooth_affine (i ≫ f) z
  obtain ⟨W, w, b, j, hW, hw, hwb, sq, hjb, hj, hjfp, ⟨eW⟩⟩ := exists_etale_isClosedImmersion hi hfp
    hGqc eQ (p := U.toBase) (q := π ≫ h) (hcomm.trans (Category.assoc _ _ _).symm)
  have := (EtaleNeighborhood.isElementary_iff U).mp hU
  have hdim := topologicalKrullDimAt_fiber_eq_supp f i (i z)
    (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (i z)))).obj F)) hRange hx z rfl
  exact ⟨{
    n := n, dimension := hdim.trans hn
    U := ⟨W, j U.point, w, (Scheme.apply_eq_of_comp_eq sq _).symm.trans (congrArg i U.map_point)⟩
    V := V
    elementary_U := (EtaleNeighborhood.isElementary_iff _).mpr
      (isIso_residueFieldMap_of_isClosedImmersion sq U.point)
    elementary_V := hV
    Z := U.scheme, Y := Y, toBase := b, i := j, π := π, h := h, z := U.point
    G := (Scheme.Modules.pullback U.toBase).obj G
    commutes_base := hwb, commutes_closed := hjb, point_closed := rfl, point_base := hπ
    affine_U := hW, affine_V := hVaff, affine_Z := hUaff, affine_Y := hYaff
    closedImmersion := hj, finitePresentation := hjfp, sheafIso := eW
    finiteType_G := SheafOfModules.pullback_isFiniteType U.toBase.toLRSHom.toShHom G
    quasicoherent_G := DCAG.Modules.isQuasicoherent_pullback U.toBase G hGqc
    finite_π := hfinite, singleton_fiber := hsingle, pureTranscendental := hpure
    smooth := hsmooth, integral_fibers := hintegral }⟩

/-- An étale neighbourhood of a point of an open subscheme as an étale neighbourhood of its image.
-/
private def extend {T : Scheme.{u}} {O : T.Opens} {t : O.toScheme}
    (N : EtaleNeighborhood O.toScheme t)
    {t' : T} (h : O.ι t = t') : EtaleNeighborhood T t' where
  scheme := N.scheme
  point := N.point
  toBase := N.toBase ≫ O.ι
  map_point := (Scheme.Hom.comp_apply _ _ _).trans ((congrArg O.ι N.map_point).trans h)

/-- An elementary étale neighbourhood of a point of an open subscheme is one of its image. -/
private theorem isElementary_extend {T : Scheme.{u}} {O : T.Opens} {t : O.toScheme}
    {N : EtaleNeighborhood O.toScheme t} (hN : N.IsElementary) {t' : T} (h : O.ι t = t') :
    (extend N h).IsElementary := by
  rw [EtaleNeighborhood.isElementary_iff] at hN ⊢
  change IsIso ((N.toBase ≫ O.ι).residueFieldMap N.point)
  have h : IsIso (O.ι.residueFieldMap (N.toBase N.point) ≫ N.toBase.residueFieldMap N.point) :=
    IsIso.comp_isIso' inferInstance hN
  rw [Scheme.residueFieldMap_comp]
  exact h

end ElementaryDevissage

open ElementaryDevissage in
/-- A quasi-coherent module of finite type on a scheme locally of finite type over `S` has an
elementary dévissage at every point of its support. -/
@[stacks 057S]
theorem exists_elementaryDevissage {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    Nonempty (ElementaryDevissage f F x hx) := by
  obtain ⟨(V : S.Opens), hV, hsV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    S.isBasis_affineOpens
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨(U : X.Opens), hU, hxU, (hUV : U ≤ f ⁻¹ᵁ V)⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens
    (show x ∈ f ⁻¹ᵁ V from hsV)
  have : IsAffine U := hU
  have : IsAffine V := hV
  have : ((Scheme.Modules.pullback U.ι).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType U.ι.toLRSHom.toShHom F
  obtain ⟨hx', hdim⟩ := topologicalKrullDimAt_supp_resLE f F x U V hxU hUV hx
  obtain ⟨d⟩ := exists_of_isAffine (f.resLE V U hUV) _ _ hx'
  exact ⟨{ d with
    dimension := hdim.symm.trans d.dimension
    U := extend d.U rfl
    V := extend d.V (Scheme.Hom.coe_resLE_apply f hUV ⟨x, hxU⟩)
    elementary_U := isElementary_extend d.elementary_U _
    elementary_V := isElementary_extend d.elementary_V _
    commutes_base := by
      change (d.U.toBase ≫ U.ι) ≫ f = d.toBase ≫ d.V.toBase ≫ V.ι
      rw [← Category.assoc d.toBase, ← d.commutes_base]
      simp
    sheafIso := d.sheafIso ≪≫ (Scheme.Modules.pullbackComp d.U.toBase U.ι).app F }⟩

end AlgebraicGeometry

end
