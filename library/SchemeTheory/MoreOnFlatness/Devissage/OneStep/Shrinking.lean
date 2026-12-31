/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/Shrinking.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Restriction
public import SchemeTheory.MoreOnFlatness.FiniteOverSmoothFactorization
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Standard shrinkings of a one-step dévissage

Principal opens of the four schemes of a one-step dévissage at a point that contain the
distinguished points and are compatible with the morphisms define a standard shrinking.

## Main definitions

* `AlgebraicGeometry.OneStepDevissage.restrict`: the restriction of a one-step dévissage to affine
  opens
* `AlgebraicGeometry.standardShrinkingOfOpens`: the standard shrinking

## Main results

* `AlgebraicGeometry.topologicalKrullDim_supp_resLE`,
  `AlgebraicGeometry.topologicalKrullDim_fiber_resLE`: the dimensions of the support on a fibre and
  of a fibre do not change under restriction
* `AlgebraicGeometry.purelyTranscendental_resLE`: the residue field extensions of a restriction

## References

* [Stacks Project, Tag 05H9](https://stacks.math.columbia.edu/tag/05H9)
* [Stacks Project, Tag 05HA](https://stacks.math.columbia.edu/tag/05HA)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry

/-- Let `j : A → B` be an open embedding. If `B` has its full dimension at a point of the image,
then `A` has the dimension of `B`. -/
private lemma topologicalKrullDim_eq_of_isOpenEmbedding {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] {j : A → B} (hj : Topology.IsOpenEmbedding j)
    (a : A) (hd : topologicalKrullDimAt B (j a) = topologicalKrullDim B) :
    topologicalKrullDim A = topologicalKrullDim B :=
  le_antisymm hj.isEmbedding.isInducing.topologicalKrullDim_le
    ((hd.symm.trans (hj.topologicalKrullDimAt_eq a)).le.trans
      ((topologicalKrullDimAt_isLeast A a).2
        ⟨Set.univ, Set.mem_univ _, isOpen_univ,
          (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ A).isHomeomorph).symm⟩))

/-- Let `j : A → B` be an open embedding. If `B` has its full dimension at `j a`, then `A` has its
full dimension at `a`. -/
private lemma topologicalKrullDimAt_eq_of_isOpenEmbedding {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] {j : A → B} (hj : Topology.IsOpenEmbedding j)
    (a : A) (hd : topologicalKrullDimAt B (j a) = topologicalKrullDim B) :
    topologicalKrullDimAt A a = topologicalKrullDim A :=
  (hj.topologicalKrullDimAt_eq a).symm.trans
    (hd.trans (topologicalKrullDim_eq_of_isOpenEmbedding hj a hd).symm)

/-- Two points of an open subscheme are equal if and only if their images are. -/
lemma ι_eq_iff {X : Scheme.{u}} {U : X.Opens} {p q : U.toScheme} :
    U.ι p = U.ι q ↔ p = q :=
  ⟨fun h => U.ι.isOpenEmbedding.injective h, fun h => h ▸ rfl⟩

/-- The restriction of `f` to open subschemes maps `p` to `s` if and only if `f` does. -/
lemma resLE_apply_eq_iff {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {U : X.Opens}
    (hUV : U ≤ f ⁻¹ᵁ V) (p : U.toScheme) (s : V.toScheme) :
    f.resLE V U hUV p = s ↔ f (U.ι p) = V.ι s := by
  rw [← show V.ι (f.resLE V U hUV p) = f (U.ι p) from Scheme.Hom.coe_resLE_apply f hUV p]
  exact ι_eq_iff.symm

/-- The support of the restriction of a module of finite type along an open immersion is the inverse
image of the support. -/
lemma supp_restrict' {X Z : Scheme.{u}} (j : Z ⟶ X) [IsOpenImmersion j] (F : X.Modules)
    [F.IsFiniteType] :
    SheafOfModules.supp (F.restrict j) = j ⁻¹' SheafOfModules.supp F := by
  rw [SheafOfModules.supp_eq_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app F), DCAG.Modules.supp_pullback]

/-- The restriction to `X'` of the direct image of `G` under `i` is the direct image of the
restriction of `G` to the inverse image of `X'`. -/
def pullbackPushforwardResLEIso {X Z : Scheme.{u}} (i : Z ⟶ X) (G : Z.Modules)
    (X' : X.Opens) (Z' : Z.Opens) (hZ : Z' = i ⁻¹ᵁ X') :
    (Scheme.Modules.pullback X'.ι).obj ((Scheme.Modules.pushforward i).obj G) ≅
      (Scheme.Modules.pushforward (i.resLE X' Z' hZ.le)).obj (G.restrict Z'.ι) := by
  subst hZ
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact ((Scheme.Modules.restrictFunctorIsoPullback X'.ι).app _).symm ≪≫
    (DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso i X').app G

/-- The restriction of a morphism to the inverse image of an open subscheme is a base change of the
morphism. -/
lemma isPullback_ι_resLE {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
    (hU : U = f ⁻¹ᵁ V) :
    IsPullback U.ι (f.resLE V U hU.le) f V.ι := by
  subst hU
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using (isPullback_morphismRestrict f V).flip

/-- Let `F` have its full dimension at `x` on the fibre through `x`. Then the restriction of `F` to
`U` has on the fibre of `U ⟶ V` through `x` the same dimension, and has it at `x`. -/
lemma topologicalKrullDim_supp_resLE {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    [F.IsFiniteType] (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    [(F.restrict U.ι).IsFiniteType] (x : X) (hx : x ∈ U)
    (hm : f.asFiber x ∈ SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (hd : topologicalKrullDimAt
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
        ⟨f.asFiber x, hm⟩ =
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)))
    (hm' : (f.resLE V U hUV).asFiber ⟨x, hx⟩ ∈ SheafOfModules.supp
      ((Scheme.Modules.pullback
        ((f.resLE V U hUV).fiberι (f.resLE V U hUV ⟨x, hx⟩))).obj (F.restrict U.ι))) :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback
          ((f.resLE V U hUV).fiberι (f.resLE V U hUV ⟨x, hx⟩))).obj (F.restrict U.ι))) =
        topologicalKrullDim
          (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) ∧
      topologicalKrullDimAt (SheafOfModules.supp ((Scheme.Modules.pullback
          ((f.resLE V U hUV).fiberι (f.resLE V U hUV ⟨x, hx⟩))).obj (F.restrict U.ι)))
          ⟨(f.resLE V U hUV).asFiber ⟨x, hx⟩, hm'⟩ =
        topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback
          ((f.resLE V U hUV).fiberι (f.resLE V U hUV ⟨x, hx⟩))).obj (F.restrict U.ι))) := by
  obtain ⟨j, hj, hjι⟩ := exists_isOpenEmbedding_supp_fiber f F V U hUV
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F) (f.resLE V U hUV ⟨x, hx⟩)
    (Scheme.Hom.coe_resLE_apply f hUV ⟨x, hx⟩)
  have hpoint : j ⟨(f.resLE V U hUV).asFiber ⟨x, hx⟩, hm'⟩ = ⟨f.asFiber x, hm⟩ := by
    refine Subtype.ext ((f.fiberι (f x)).isEmbedding.injective ((hjι _).trans ?_))
    exact (congrArg U.ι (Scheme.Hom.fiberι_asFiber _ _)).trans
      (Scheme.Hom.fiberι_asFiber f x).symm
  rw [← hpoint] at hd
  exact ⟨topologicalKrullDim_eq_of_isOpenEmbedding hj _ hd,
    topologicalKrullDimAt_eq_of_isOpenEmbedding hj _ hd⟩

/-- A fibre of a surjective restriction of a geometrically irreducible morphism locally of finite
type has the dimension of the fibre of the morphism. -/
lemma topologicalKrullDim_fiber_resLE {X S : Scheme.{u}} (g : X ⟶ S)
    [LocallyOfFiniteType g] [GeometricallyIrreducible g] (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ g ⁻¹ᵁ V) [Surjective (g.resLE V U hUV)] (s : V.toScheme) :
    topologicalKrullDim ((g.resLE V U hUV).fiber s) =
      topologicalKrullDim (g.fiber (V.ι s)) := by
  have : LocallyOfFiniteType (g.fiberToSpecResidueField (V.ι s)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  let e := restrictedFiberHomeo g V U hUV s
  have : Nonempty ((g.resLE V U hUV).fiber s) := by
    rw [((g.resLE V U hUV).fiberHomeo s).nonempty_congr]
    obtain ⟨p, hp⟩ := (g.resLE V U hUV).surjective s
    exact ⟨p, hp⟩
  refine (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans
    (topologicalKrullDim_eq_of_isOpen (S.residueField (V.ι s)) (g.fiber (V.ι s))
      (g.fiberToSpecResidueField (V.ι s)) (g.fiberι (V.ι s) ⁻¹' (U : Set X))
      (U.isOpen.preimage (g.fiberι (V.ι s)).continuous) ?_).symm
  exact Set.nonempty_coe_sort.mp (e.nonempty_congr.mp inferInstance)

/-- If the residue field extension of `f` at `x` is purely transcendental, then so is that of the
restriction of `f` to open subschemes. -/
lemma purelyTranscendental_resLE {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (x : U.toScheme) (s : S) (hs : f (U.ι x) = s)
    (s' : V.toScheme) (hs' : f.resLE V U hUV x = s')
    (H : letI := ((S.residueFieldCongr hs).inv ≫ f.residueFieldMap (U.ι x)).hom.toAlgebra
      PurelyTranscendental (S.residueField s) (X.residueField (U.ι x))) :
    letI := ((V.toScheme.residueFieldCongr hs').inv ≫
      (f.resLE V U hUV).residueFieldMap x).hom.toAlgebra
    PurelyTranscendental (V.toScheme.residueField s') (U.toScheme.residueField x) := by
  subst hs
  subst hs'
  let f' := f.resLE V U hUV
  let _ := (f.residueFieldMap (U.ι x)).hom.toAlgebra
  let _ := (f'.residueFieldMap x).hom.toAlgebra
  have hH : PurelyTranscendental (S.residueField (f (U.ι x))) (X.residueField (U.ι x)) := H
  change PurelyTranscendental (V.toScheme.residueField (f' x)) (U.toScheme.residueField x)
  have hfx : V.ι (f' x) = f (U.ι x) := Scheme.Hom.coe_resLE_apply f hUV x
  let e : S.residueField (f (U.ι x)) ≅ V.toScheme.residueField (f' x) :=
    (S.residueFieldCongr hfx).symm ≪≫ asIso (V.ι.residueFieldMap (f' x))
  let E : X.residueField (U.ι x) ≅ U.toScheme.residueField x := asIso (U.ι.residueFieldMap x)
  have h : f'.residueFieldMap x = e.inv ≫ f.residueFieldMap (U.ι x) ≫ E.hom := by
    have h₀ := Scheme.Hom.residueFieldMap_congr (Scheme.Hom.resLE_comp_ι f hUV) x
    rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at h₀
    rw [Iso.eq_inv_comp]
    exact (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).mpr h₀)
  exact DCAG.Flatness.purelyTranscendental_of_ringEquiv e.commRingCatIsoToRingEquiv.symm
    E.commRingCatIsoToRingEquiv (fun a ↦ congr($(h).hom a)) hH

/-- The restriction of a one-step dévissage to affine opens of the four schemes, where the open of
the closed subscheme is the inverse image of those of the source and of the smooth scheme, the
smooth morphism stays surjective and the dimension of the support on the distinguished fibre does
not change. -/
def OneStepDevissage.restrict {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissage f F s)
    {V : S.Opens} {U : X.Opens} {T : D.Z.Opens} {W : D.Y.Opens} [IsAffine V] [IsAffine U]
    [IsAffine T] [IsAffine W] (hUV : U ≤ f ⁻¹ᵁ V) (hTU : T = D.i ⁻¹ᵁ U) (hTW : T = D.π ⁻¹ᵁ W)
    (hWV : W ≤ D.g ⁻¹ᵁ V) [Surjective (D.g.resLE V W hWV)]
    [LocallyOfFiniteType (f.resLE V U hUV)] [(F.restrict U.ι).IsFiniteType] (t : V.toScheme)
    (hdim : topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback
        ((f.resLE V U hUV).fiberι t)).obj (F.restrict U.ι))) =
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F))) :
    OneStepDevissage (f.resLE V U hUV) (F.restrict U.ι) t where
  Z := T.toScheme
  Y := W.toScheme
  i := D.i.resLE U T hTU.le
  π := D.π.resLE W T hTW.le
  g := D.g.resLE V W hWV
  G := D.G.restrict T.ι
  quasi_coherent_G := inferInstance
  finite_type_G := DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict T.ι D.G
  over_base := by
    rw [← cancel_mono V.ι]
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, D.over_base]
  affine_X := inferInstance
  affine_S := inferInstance
  affine_Z := inferInstance
  affine_Y := inferInstance
  closed_immersion := MorphismProperty.of_isPullback (isPullback_ι_resLE D.i U T hTU) inferInstance
  finite_presentation :=
    have h := isPullback_ι_resLE D.i U T hTU
    ⟨MorphismProperty.of_isPullback h D.finite_presentation.1,
      MorphismProperty.of_isPullback h D.finite_presentation.2.1,
      MorphismProperty.of_isPullback h D.finite_presentation.2.2⟩
  module_iso := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app F ≪≫
    (Scheme.Modules.pullback U.ι).mapIso D.module_iso ≪≫ pullbackPushforwardResLEIso D.i D.G U T hTU
  finite := MorphismProperty.of_isPullback (isPullback_ι_resLE D.π W T hTW) inferInstance
  smooth := inferInstanceAs (Smooth (D.Y.homOfLE hWV ≫ D.g ∣_ V))
  geometrically_irreducible := geometricallyIrreducible_resLE D.g V W hWV
  fiber_dimension r := (topologicalKrullDim_fiber_resLE D.g V W hWV r).trans
    ((D.fiber_dimension (V.ι r)).trans hdim.symm)

/-- The restriction of `F` to `U` has `x` in its support on the fibre through `x` if `F` has. -/
lemma asFiber_resLE_mem_supp {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    [F.IsFiniteType] {V : S.Opens} {U : X.Opens} (hUV : U ≤ f ⁻¹ᵁ V) [(F.restrict U.ι).IsFiniteType]
    {x : X} (hx : x ∈ U)
    (h : f.asFiber x ∈ SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    (f.resLE V U hUV).asFiber ⟨x, hx⟩ ∈ SheafOfModules.supp ((Scheme.Modules.pullback
      ((f.resLE V U hUV).fiberι (f.resLE V U hUV ⟨x, hx⟩))).obj (F.restrict U.ι)) := by
  rw [DCAG.Modules.supp_pullback, Set.mem_preimage, Scheme.Hom.fiberι_asFiber] at h
  rw [DCAG.Modules.supp_pullback, Set.mem_preimage]
  exact (congrArg (· ∈ SheafOfModules.supp (F.restrict U.ι))
    (Scheme.Hom.fiberι_asFiber (f.resLE V U hUV) ⟨x, hx⟩)).mpr (by rwa [supp_restrict'])

/-- The restriction of a one-step dévissage at `x` to affine opens of the four schemes that contain
the distinguished points and are compatible with the morphisms, with surjective restriction of the
smooth morphism. -/
def OneStepDevissageAt.restrictAt {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissageAt f F x)
    {V : S.Opens} {U : X.Opens} {T : D.toOneStepDevissage.Z.Opens}
    {W : D.toOneStepDevissage.Y.Opens} [IsAffine V] [IsAffine U] [IsAffine T] [IsAffine W]
    (hx : x ∈ U) (hz : D.z ∈ T) (hy : D.y ∈ W) (hUV : U ≤ f ⁻¹ᵁ V)
    (hTU : T = D.toOneStepDevissage.i ⁻¹ᵁ U) (hTW : T = D.toOneStepDevissage.π ⁻¹ᵁ W)
    (hWV : W ≤ D.toOneStepDevissage.g ⁻¹ᵁ V) [LocallyOfFiniteType (f.resLE V U hUV)]
    [(F.restrict U.ι).IsFiniteType] [Surjective (D.toOneStepDevissage.g.resLE V W hWV)] :
    OneStepDevissageAt (f.resLE V U hUV) (F.restrict U.ι) (⟨x, hx⟩ : U.toScheme) := by
  have hm := asFiber_resLE_mem_supp f F hUV hx D.mem_fiber_support
  have hdim := topologicalKrullDim_supp_resLE f F V U hUV x hx D.mem_fiber_support D.dimension hm
  have hgy : D.toOneStepDevissage.g.resLE V W hWV ⟨D.y, hy⟩ = f.resLE V U hUV ⟨x, hx⟩ :=
    (resLE_apply_eq_iff _ hWV _ _).2 (D.g_y.trans (Scheme.Hom.coe_resLE_apply f hUV ⟨x, hx⟩).symm)
  exact
    { toOneStepDevissage := D.toOneStepDevissage.restrict hUV hTU hTW hWV _ hdim.1
      mem_fiber_support := hm
      dimension := hdim.2
      z := (⟨D.z, hz⟩ : T.toScheme)
      y := (⟨D.y, hy⟩ : W.toScheme)
      i_z := (resLE_apply_eq_iff _ hTU.le _ _).2 D.i_z
      π_z := (resLE_apply_eq_iff _ hTW.le _ _).2 D.π_z
      g_y := hgy
      fiber_eq_singleton := Set.ext fun p ↦ (resLE_apply_eq_iff _ hTW.le p _).trans
        ((Set.ext_iff.mp D.fiber_eq_singleton (T.ι p)).trans
          (ι_eq_iff (U := T) (p := p) (q := ⟨D.z, hz⟩)))
      residueField_purelyTranscendental := purelyTranscendental_resLE _ V W hWV
        (⟨D.y, hy⟩ : W.toScheme) (f x) D.g_y _ hgy D.residueField_purelyTranscendental }

/-- Principal opens of the four schemes of a one-step dévissage at `x` that contain the
distinguished points and are compatible with the morphisms, with surjective restriction of the
smooth morphism, define a standard shrinking. -/
def standardShrinkingOfOpens {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissageAt f F x)
    (V : S.Opens) (U : X.Opens) (T : D.toOneStepDevissage.Z.Opens)
    (W : D.toOneStepDevissage.Y.Opens) (a : Γ(S, ⊤)) (b : Γ(X, ⊤))
    (c : Γ(D.toOneStepDevissage.Z, ⊤)) (d : Γ(D.toOneStepDevissage.Y, ⊤))
    (hV : V = S.basicOpen a) (hU : U = X.basicOpen b)
    (hT : T = D.toOneStepDevissage.Z.basicOpen c) (hW : W = D.toOneStepDevissage.Y.basicOpen d)
    (hs : f x ∈ V) (hx : x ∈ U) (hz : D.z ∈ T) (hy : D.y ∈ W) (hUV : U ≤ f ⁻¹ᵁ V)
    (hTU : T = D.toOneStepDevissage.i ⁻¹ᵁ U) (hTW : T = D.toOneStepDevissage.π ⁻¹ᵁ W)
    (hWV : W ≤ D.toOneStepDevissage.g ⁻¹ᵁ V)
    [Surjective (D.toOneStepDevissage.g.resLE V W hWV)] :
    D.StandardShrinking := by
  have := D.toOneStepDevissage.affine_X
  have := D.toOneStepDevissage.affine_S
  have : IsAffine U.toScheme := hU ▸ inferInstance
  have : IsAffine V.toScheme := hV ▸ inferInstance
  have : IsAffine T.toScheme := hT ▸ inferInstance
  have : IsAffine W.toScheme := hW ▸ inferInstance
  have : LocallyOfFiniteType (f.resLE V U hUV) := inferInstance
  have : (F.restrict U.ι).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict U.ι F
  exact
    { S' := V, X' := U, Z' := T, Y' := W
      base_section := a, source_section := b, closed_section := c, smooth_section := d
      base_standard := hV, source_standard := hU, closed_standard := hT, smooth_standard := hW
      mem_base := hs, mem_source := hx, mem_closed := hz, mem_smooth := hy
      source_over_base := hUV, closed_over_source := hTU.le
      closed_over_smooth := hTW.le, smooth_over_base := hWV
      restricted_morphism := f.resLE V U hUV, restricted_morphism_eq := rfl
      locally_finite_type := inferInstance
      quasi_coherent := inferInstance, finite_type := inferInstance
      restricted_devissage := D.restrictAt hx hz hy hUV hTU hTW hWV
      restricted_closed := .rfl, restricted_smooth := .rfl
      restricted_closed_map := .rfl, restricted_finite_map := .rfl
      restricted_smooth_map := .rfl, restricted_closed_module := .rfl
      restricted_z := .rfl, restricted_y := .rfl }

end AlgebraicGeometry

end
