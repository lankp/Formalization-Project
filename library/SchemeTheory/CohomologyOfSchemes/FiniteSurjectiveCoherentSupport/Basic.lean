/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteSurjectiveCoherentSupport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.Support.Specialization
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Varieties.ComponentDegrees.Basic

/-!
# Coherent modules with support an integral closed subscheme

Let `f : Y ⟶ X` be finite and surjective with `X` locally Noetherian, and `Z` an integral closed
subscheme of `X` with generic point `ξ`.  Then `Y` has a coherent module `ℱ` such that `f_* ℱ` has
support `Z` and the maximal ideal of `𝒪_{X,ξ}` annihilates its stalk at `ξ`: the structure sheaf of
the closure of a point over `ξ`.

## Main results

* `DCAG.AlgebraicGeometry.FiniteSurjectiveCoherentSupport.smul_maximalIdeal_stalk_eq_zero`: the
  stalk at `ξ`.
* `exists_isCoherent_supp_pushforward_eq_range`:
  the module `ℱ`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YO
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.FiniteSurjectiveCoherentSupport

/-! ### The support of a direct image -/

/-- The stalk of a direct image `p_* F` at a point outside a closed set that contains the image of
`p` is zero. -/
theorem isZero_stalk_pushforward_of_notMem {T S : TopCat.{u}} (p : T ⟶ S)
    {F : T.Presheaf AddCommGrpCat.{u}} (hF : F.IsSheaf)
    {K : Set S} (hK : IsClosed K) (hrange : Set.range (ConcreteCategory.hom p) ⊆ K)
    {z : S} (hz : z ∉ K) :
    IsZero (TopCat.Presheaf.stalk (p _* F) z) := by
  let V : Opens S := ⟨Kᶜ, hK.isOpen_compl⟩
  have hV : (Opens.map p).obj V = ⊥ :=
    le_antisymm (fun w hw ↦ hw (hrange (Set.mem_range_self w))) bot_le
  have hterm : IsTerminal (TopCat.Presheaf.stalk (p _* F) z) :=
    IsTerminal.ofIso (ClosedImmersionSheaves.isTerminalPushforwardObj p hF V hV)
      (ClosedImmersionSheaves.pushforwardStalkIsoOfEmptyPreimage p hF z V hz hV)
  exact IsZero.of_iso (isZero_zero AddCommGrpCat.{u})
    (hterm.uniqueUpToIso HasZeroObject.zeroIsTerminal)

/-- The support of a direct image `g_* N` lies in every closed set that contains the image of `g`.
-/
theorem supp_pushforward_subset {W X : Scheme.{u}} (g : W ⟶ X) (N : W.Modules)
    {K : Set X} (hK : IsClosed K) (hrange : Set.range g.base ⊆ K) :
    SheafOfModules.supp ((Scheme.Modules.pushforward g).obj N) ⊆ K := by
  rintro z ⟨a, ha⟩
  by_contra hzK
  exact ha ((AddCommGrpCat.subsingleton_of_isZero
    (isZero_stalk_pushforward_of_notMem g.base (Scheme.Modules.isSheaf N) hK hrange hzK)).elim a 0)

/-! ### Stalks of the structure sheaf -/

/-- The stalks of the structure sheaf, as a module, are not zero. -/
theorem nontrivial_stalk_unit (W : Scheme.{u}) (x : W) :
    Nontrivial (TopCat.Presheaf.stalk (C := Ab.{u})
      (SheafOfModules.unit W.ringCatSheaf).val.presheaf x) := by
  let D₀ := (OpenNhds.inclusion x).op ⋙ W.presheaf
  let D := (OpenNhds.inclusion x).op ⋙ W.ringCatSheaf.obj
  let eCR := preservesColimitIso (forget₂ CommRingCat RingCat) D₀
  let eAb := preservesColimitIso (forget₂ RingCat AddCommGrpCat) D
  change Nontrivial ↑(colimit (D ⋙ forget₂ RingCat AddCommGrpCat))
  have h₀ : Nontrivial ((forget₂ CommRingCat RingCat).obj (colimit D₀)) := by
    change Nontrivial ↑(W.presheaf.stalk x)
    infer_instance
  have hD : Nontrivial ↑(colimit D) :=
    (ConcreteCategory.bijective_of_isIso eCR.hom).injective.nontrivial
  exact (ConcreteCategory.bijective_of_isIso eAb.hom).injective.nontrivial

/-- Let `g : W ⟶ X` be finite with `W` integral, and let the fibre over the image of the generic
point be one point. Then this image lies in the support of `g_* 𝒪_W`. -/
theorem mem_supp_pushforward_unit {W X : Scheme.{u}} (g : W ⟶ X) [IsFinite g] [IsIntegral W]
    (hfibre : g.base ⁻¹' ({g (genericPoint W)} : Set X) = {genericPoint W}) :
    g (genericPoint W) ∈ SheafOfModules.supp
      ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit W.ringCatSheaf)) := by
  have _ := nontrivial_stalk_unit W (genericPoint W)
  let _ : Module (W.presheaf.stalk (genericPoint W))
      (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit W.ringCatSheaf).val.presheaf (genericPoint W)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := W.presheaf) (SheafOfModules.unit W.ringCatSheaf).val (genericPoint W)
  let _ : Module (X.presheaf.stalk (g (genericPoint W)))
      (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit W.ringCatSheaf).val.presheaf (genericPoint W)) :=
    Module.compHom _ (g.stalkMap (genericPoint W)).hom
  obtain ⟨e⟩ := _root_.AlgebraicGeometry.stalk_isomorphic_pushforward_of_finite_singleton_fiber
    g (genericPoint W) hfibre (SheafOfModules.unit W.ringCatSheaf)
  have := (ConcreteCategory.bijective_of_isIso e.hom).injective.nontrivial
  exact exists_ne 0

/-- If `a` annihilates `M` and `M ≅ N`, then `a` annihilates `N`. -/
theorem smul_eq_zero_of_moduleCatIso {R : Type u} [Ring R] {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : ModuleCat.of R M ≅ ModuleCat.of R N) {a : R} (ha : ∀ m : M, a • m = 0) (n : N) :
    a • n = 0 := by
  apply (ConcreteCategory.bijective_of_isIso e.inv).1
  rw [e.inv.hom.map_smul, ha, e.inv.hom.map_zero]

/-! ### Generic points of closed subschemes -/

/-- Alias of `DCAG.AlgebraicGeometry.ComponentDegrees.range_eq_closure_genericPoint`. -/
alias range_eq_closure_genericPoint :=
  _root_.DCAG.AlgebraicGeometry.ComponentDegrees.range_eq_closure_genericPoint

/-- The generic point of the reduced closed subscheme on the closure of `x` maps to `x`. -/
theorem subschemeι_genericPoint_closure {X : Scheme.{u}} (x : X) :
    (letI := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
     (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).subschemeι
       (genericPoint (Scheme.IdealSheafData.vanishingIdeal
         (Closeds.closure ({x} : Set X))).subscheme) = x) := by
  let _ := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  set I : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X)) with hI
  have hsupport : (I.support : Set X) = closure ({x} : Set X) := by
    rw [hI]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hclosure : closure ({I.subschemeι (genericPoint I.subscheme)} : Set X) =
      closure ({x} : Set X) := by
    rw [← Set.image_singleton, I.subschemeι.isClosedEmbedding.closure_image_eq,
      genericPoint_closure, Set.image_univ, I.range_subschemeι, hsupport]
  exact isGenericPoint_closure.eq (hclosure ▸ isGenericPoint_closure)

/-! ### The stalk at the generic point -/

/-- Let `g : W ⟶ X` be finite with `W` integral, and let the fibre over the image `q` of the generic
point be one point.  Then the maximal ideal of `𝒪_{X,q}` annihilates the stalk of `g_* 𝒪_W` at `q`.
-/
theorem smul_maximalIdeal_stalk_eq_zero {W X : Scheme.{u}} (g : W ⟶ X) [IsFinite g] [IsIntegral W]
    (hfibre : g.base ⁻¹' ({g (genericPoint W)} : Set X) = {genericPoint W})
    (q : X) (hq : g (genericPoint W) = q) :
    (letI : Module (X.presheaf.stalk q)
        (TopCat.Presheaf.stalk (C := Ab.{u})
          ((Scheme.Modules.pushforward g).obj
            (SheafOfModules.unit W.ringCatSheaf)).val.presheaf q) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf)
        ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit W.ringCatSheaf)).val q
     ∀ a : X.presheaf.stalk q, a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk q) →
       ∀ s : TopCat.Presheaf.stalk (C := Ab.{u})
         ((Scheme.Modules.pushforward g).obj
           (SheafOfModules.unit W.ringCatSheaf)).val.presheaf q, a • s = 0) := by
  subst hq
  intro a ha s
  let _ : Module (X.presheaf.stalk (g (genericPoint W)))
      (TopCat.Presheaf.stalk (C := Ab.{u})
        ((Scheme.Modules.pushforward g).obj
          (SheafOfModules.unit W.ringCatSheaf)).val.presheaf (g (genericPoint W))) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf)
      ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit W.ringCatSheaf)).val
      (g (genericPoint W))
  let _ : Module (W.presheaf.stalk (genericPoint W))
      (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit W.ringCatSheaf).val.presheaf (genericPoint W)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := W.presheaf) (SheafOfModules.unit W.ringCatSheaf).val (genericPoint W)
  let _ : Module (X.presheaf.stalk (g (genericPoint W)))
      (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit W.ringCatSheaf).val.presheaf (genericPoint W)) :=
    Module.compHom _ (g.stalkMap (genericPoint W)).hom
  obtain ⟨e⟩ := _root_.AlgebraicGeometry.stalk_isomorphic_pushforward_of_finite_singleton_fiber
    g (genericPoint W) hfibre (SheafOfModules.unit W.ringCatSheaf)
  have hkill : g.stalkMap (genericPoint W) a = 0 := by
    by_contra hne
    exact ((IsLocalRing.mem_maximalIdeal _).mp ha)
      (IsLocalHom.map_nonunit (f := (g.stalkMap (genericPoint W)).hom) a (isUnit_iff_ne_zero.2 hne))
  have hsource : ∀ r : TopCat.Presheaf.stalk (C := Ab.{u})
      (SheafOfModules.unit W.ringCatSheaf).val.presheaf (genericPoint W), a • r = 0 := fun r ↦ by
    change (g.stalkMap (genericPoint W) a) • r = 0
    rw [hkill, zero_smul]
  exact smul_eq_zero_of_moduleCatIso e hsource s

/-! ### The module -/

/-- Let `g : W ⟶ X` be finite with `W` integral.  The fibre over the image of the generic point is
one point. -/
private theorem preimage_singleton_genericPoint_eq {W X : Scheme.{u}} (g : W ⟶ X) [IsFinite g]
    [IsIntegral W] : g.base ⁻¹' ({g (genericPoint W)} : Set X) = {genericPoint W} := by
  have _ : DiscreteTopology (g.base ⁻¹' ({g (genericPoint W)} : Set X)) :=
    isDiscrete_iff_discreteTopology.mp (g.isDiscrete_preimage_singleton (g (genericPoint W)))
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ by rw [h]⟩
  have hsp : (⟨genericPoint W, rfl⟩ : g.base ⁻¹' ({g (genericPoint W)} : Set X)) ⤳ ⟨z, hz⟩ :=
    (subtype_specializes_iff _ _).mpr (genericPoint_specializes z)
  exact (congrArg Subtype.val (specializes_iff_eq.mp hsp)).symm

/-- Let `f : Y ⟶ X` be a morphism, `i : Z ⟶ X` a closed immersion and `j : W ⟶ Y` a closed immersion
with `W` and `Z` integral.  If the generic point of `W` maps to that of `Z`, then the image of `W`
in `X` lies in `Z`. -/
private theorem range_comp_subset_range {X Y Z W : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (j : W ⟶ Y) [IsClosedImmersion j] [IsIntegral W]
    (h : f (j (genericPoint W)) = i (genericPoint Z)) :
    Set.range (j ≫ f).base ⊆ Set.range i.base := by
  rw [range_eq_closure_genericPoint i]
  rintro _ ⟨w, rfl⟩
  have hw : j w ∈ closure ({j (genericPoint W)} : Set Y) :=
    range_eq_closure_genericPoint j ▸ ⟨w, rfl⟩
  have hs := (specializes_iff_mem_closure.mpr hw).map f.continuous
  rw [h] at hs
  exact specializes_iff_mem_closure.mp hs

/-- Let `f : Y ⟶ X` be finite with `X` locally Noetherian, `Z ⊆ X` and `W ⊆ Y` integral closed
subschemes, such that the generic point of `W` maps to the generic point `ξ` of `Z`.  Then `Y` has a
coherent `ℱ` such that `f_* ℱ` has support `Z` and its stalk at `ξ` is annihilated by the maximal
ideal. -/
theorem exists_isCoherent_of_pointClosure {X Y Z W : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (j : W ⟶ Y) [IsClosedImmersion j] [IsIntegral W]
    (hpoint : f (j (genericPoint W)) = i (genericPoint Z)) :
    ∃ F : Y.Modules, F.IsCoherent ∧
      SheafOfModules.supp ((Scheme.Modules.pushforward f).obj F) = Set.range i ∧
      (let G := (Scheme.Modules.pushforward f).obj F
       let x := i (genericPoint Z)
       letI : Module (X.presheaf.stalk x)
           (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x) :=
         PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
           (R := X.presheaf) G.val x
       ∀ a : X.presheaf.stalk x,
         a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) →
         ∀ s : TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x, a • s = 0) := by
  classical
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian j
  have hgpoint : (j ≫ f) (genericPoint W) = i (genericPoint Z) := hpoint
  have hiclosure : Set.range i.base = closure ({i (genericPoint Z)} : Set X) :=
    range_eq_closure_genericPoint i
  have hfibre := preimage_singleton_genericPoint_eq (j ≫ f)
  refine ⟨(Scheme.Modules.pushforward j).obj (SheafOfModules.unit W.ringCatSheaf),
    FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite j _, ?_, fun a ha s ↦ ?_⟩
  · change SheafOfModules.supp ((Scheme.Modules.pushforward (j ≫ f)).obj
      (SheafOfModules.unit W.ringCatSheaf)) = Set.range i.base
    refine Set.Subset.antisymm (supp_pushforward_subset (j ≫ f) _
      i.isClosedEmbedding.isClosed_range (range_comp_subset_range f i j hpoint)) ?_
    have hxgen : IsGenericPoint (i (genericPoint Z)) (Set.range i.base) := hiclosure.symm
    have _ : ((Scheme.Modules.pushforward (j ≫ f)).obj
        (SheafOfModules.unit W.ringCatSheaf)).IsQuasicoherent :=
      AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom (j ≫ f) _
    intro z hz
    refine _root_.AlgebraicGeometry.Scheme.Modules.stableUnderSpecialization_supp X _
      (hxgen.specializes hz) ?_
    rw [← hgpoint]
    exact mem_supp_pushforward_unit (j ≫ f) hfibre
  · exact smul_maximalIdeal_stalk_eq_zero (j ≫ f) hfibre (i (genericPoint Z)) hgpoint a ha s

/-- Let `f : Y ⟶ X` be finite and surjective with `X` locally Noetherian, and `Z` an integral closed
subscheme of `X` with generic point `ξ`.  Then `Y` has a coherent `ℱ` such that `f_* ℱ` has support
`Z` and its stalk at `ξ` is annihilated by the maximal ideal of `𝒪_{X,ξ}`. -/
@[stacks 01YO]
theorem exists_isCoherent_supp_pushforward_eq_range
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Surjective f]
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] :
    ∃ F : Y.Modules, F.IsCoherent ∧
      SheafOfModules.supp ((Scheme.Modules.pushforward f).obj F) = Set.range i ∧
      (let G := (Scheme.Modules.pushforward f).obj F
       let x := i (genericPoint Z)
       letI : Module (X.presheaf.stalk x)
           (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x) :=
         PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
           (R := X.presheaf) G.val x
       ∀ a : X.presheaf.stalk x,
         a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) →
         ∀ s : TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x, a • s = 0) := by
  obtain ⟨y, hy⟩ := (show Function.Surjective f.base from f.surjective) (i (genericPoint Z))
  let _ := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure y
  exact exists_isCoherent_of_pointClosure f i
    (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set Y))).subschemeι
    (by rw [subschemeι_genericPoint_closure y, hy])

end DCAG.AlgebraicGeometry.FiniteSurjectiveCoherentSupport
