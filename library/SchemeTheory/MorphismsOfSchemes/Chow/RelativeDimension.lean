/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunction
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ConstructionsOfSchemes.F6Rank128.FiberResidueField
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension functions and morphisms locally of finite type

Let `S` be a locally Noetherian universally catenary scheme with a dimension function `δ` and `f : X
⟶ S` locally of finite type. Then `x ↦ δ (f x) + trdeg_{κ(f x)} κ(x)` is a dimension function on
`X`.

## Main definitions

* `DCAG.Chow.pullbackDimensionFunctionClosed`: the restriction of a dimension function to a closed
  subspace.

## Main results

* `DCAG.Chow.relativeDimension_isDimensionFunction`: the function above is a dimension function.
* `DCAG.Chow.relativeDimension_drop_of_specialization`: for a specialization `x ⤳ y`, it drops by
  the dimension of the local ring at `y` of the closure of `x`.

## References

* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
* [Stacks Project, Tag 02JW](https://stacks.math.columbia.edu/tag/02JW)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

open TopologicalSpace.IrreducibleCloseds (closureSingleton coe_closureSingleton)

namespace DCAG.Chow

/-- The composite of a dimension function with a closed embedding is a dimension function. -/
public def pullbackDimensionFunctionClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : Y → X} (he : Topology.IsClosedEmbedding e)
    (d : DimensionFunction X) : DimensionFunction Y where
  toFun y := d (e y)
  strictAnti_specializes := by
    intro x y hxy hne
    apply d.strictAnti_specializes (he.isInducing.specializes_iff.mpr hxy)
    intro h
    exact hne (he.injective h)
  step_immediate := by
    intro x y hxy
    apply d.step_immediate
    refine ⟨he.isInducing.specializes_iff.mpr hxy.1,
      fun h => hxy.2.1 (he.injective h), ?_⟩
    intro z hxz hzy
    obtain ⟨w, rfl⟩ : z ∈ Set.range e :=
      hxz.mem_closed he.isClosed_range (Set.mem_range_self _)
    rcases hxy.2.2 w (he.isInducing.specializes_iff.mp hxz)
        (he.isInducing.specializes_iff.mp hzy) with h | h
    · exact Or.inl (congrArg e h)
    · exact Or.inr (congrArg e h)

/-- The direct image of the ideal sheaf of the closure of `x` is the ideal sheaf of the closure of
`f x`. -/
private lemma vanishingIdeal_closure_singleton_map {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) :
    (Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ({x} : Set X))).map f =
      Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure ({f x} : Set Y)) := by
  rw [Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  apply TopologicalSpace.Closeds.ext
  change closure (f '' closure ({x} : Set X)) = closure ({f x} : Set Y)
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    simpa using image_closure_subset_closure_image (s := ({x} : Set X)) f.continuous
  · exact closure_mono (Set.singleton_subset_iff.mpr ⟨x, subset_closure rfl, rfl⟩)

/-- On a sober space, the coheight of the closure of a point among the irreducible closed subsets is
the coheight of the point for specialization. -/
public lemma coheight_closureSingleton_eq_coheight_point {T : Type*}
    [TopologicalSpace T] [QuasiSober T] [T0Space T] (x : T) :
    Order.coheight (closureSingleton x) =
      @Order.coheight T (specializationOrder T).toPreorder x := by
  let : PartialOrder T := specializationOrder T
  let e := irreducibleSetEquivPoints (α := T)
  have h : closureSingleton x = e.symm x := IrreducibleCloseds.ext rfl
  rw [h]
  calc
    Order.coheight (e.symm x) = Order.coheight (e (e.symm x)) :=
      (Order.coheight_orderIso e (e.symm x)).symm
    _ = Order.coheight x := congrArg Order.coheight (e.apply_symm_apply x)

/-- On an integral scheme with a dimension function `d`, the dimension of the local ring at `y` is
`d η - d y` for the generic point `η`. -/
private lemma relativeDelta_eq_stalkDimension_of_generic
    {T : Scheme.{u}} [IsIntegral T] (d : DimensionFunction T) (y : T) :
    let η := genericPoint T
    ringKrullDim (T.presheaf.stalk y) = ↑((d η - d y).toNat : ℕ∞) := by
  classical
  let : PartialOrder T := specializationOrder T
  let η := genericPoint T
  have hη : closure ({η} : Set T) = Set.univ := (genericPoint_spec T).def
  have hmax : ∀ z : IrreducibleCloseds T, z ≤ closureSingleton η := by
    intro z
    change (z : Set T) ⊆ closure ({η} : Set T)
    rw [hη]
    exact Set.subset_univ _
  have hcod := topCodim_closureSingleton_eq
    (isSoberSpace_iff_t0Space_and_quasiSober.mpr ⟨inferInstance, inferInstance⟩) d
    (TopologicalSpace.DimensionFunction.isDimensionFunctionForCatenary d)
    η y (genericPoint_specializes y)
  have hcod' : IrreducibleClosedsCodim.topCodim
      (closureSingleton y) (closureSingleton η) = Order.coheight y := by
    rw [topCodim_eq_coheight_of_isMax _ _ hmax,
      coheight_closureSingleton_eq_coheight_point]
  have hcoe : (↑(Order.coheight y) : WithBot ℕ∞) = ↑((d η - d y).toNat : ℕ∞) :=
    congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (hcod'.symm.trans hcod)
  exact (ringKrullDim_stalk_eq_coheight y).trans hcoe

/-- The function `relativeDimension` is unchanged by restriction to a closed subscheme of the
source. -/
private theorem relativeDimension_precomp_closedImmersion
    {X Y S : Scheme.{u}} (δ : DimensionFunction S) (f : X ⟶ S)
    (i : Y ⟶ X) [IsClosedImmersion i] (y : Y) :
    relativeDimension δ f (i y) = relativeDimension δ (i ≫ f) y := by
  let K := S.residueField (f (i y))
  let A := Y.residueField y
  let B := X.residueField (i y)
  let : Algebra K A := ((i ≫ f).residueFieldMap y).hom.toAlgebra
  let : Algebra K B := (f.residueFieldMap (i y)).hom.toAlgebra
  have hmap : ((i ≫ f).residueFieldMap y).hom =
      (i.residueFieldMap y).hom.comp (f.residueFieldMap (i y)).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp i f y)
  let φ : B →ₐ[K] A :=
    { toRingHom := (i.residueFieldMap y).hom
      commutes' := fun a => (congrArg (fun g => g a) hmap).symm }
  have hbij : Function.Bijective φ := by
    simpa [φ] using i.bijective_residueFieldMap y
  have ht : Algebra.trdeg K B = Algebra.trdeg K A :=
    (AlgEquiv.ofBijective φ hbij).trdeg_eq
  simp only [relativeDimension]
  change δ (f (i y)) + (Cardinal.toNat (Algebra.trdeg K B) : ℤ) =
    δ ((i ≫ f) y) + (Cardinal.toNat (Algebra.trdeg K A) : ℤ)
  simp [ht]

/-- The function `relativeDimension` is unchanged if the target is replaced by a closed subscheme
with the restricted dimension function. -/
public theorem relativeDimension_postcomp_closedImmersion
    {X Y S : Scheme.{u}} (δ : DimensionFunction S) (i : Y ⟶ S)
    [IsClosedImmersion i] (f : X ⟶ Y) (x : X) :
    relativeDimension δ (f ≫ i) x =
      relativeDimension (pullbackDimensionFunctionClosed i.isClosedEmbedding δ) f x := by
  let K := S.residueField (i (f x))
  let K' := Y.residueField (f x)
  let L := X.residueField x
  let : Algebra K L := ((f ≫ i).residueFieldMap x).hom.toAlgebra
  let : Algebra K' L := (f.residueFieldMap x).hom.toAlgebra
  let eK : K ≃+* K' :=
    RingEquiv.ofBijective (i.residueFieldMap (f x)).hom
      (i.bijective_residueFieldMap (f x))
  let : Algebra K K' := eK.toRingHom.toAlgebra
  have hmap : ((f ≫ i).residueFieldMap x).hom =
      (f.residueFieldMap x).hom.comp (i.residueFieldMap (f x)).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f i x)
  have hcompat : ∀ a, (RingEquiv.refl L) (algebraMap K L a) = algebraMap K' L (eK a) :=
    fun a => congrArg (fun g => g a) hmap
  have ht : Algebra.trdeg K L = Algebra.trdeg K' L :=
    Algebra.trdeg_eq_of_ringEquiv eK (RingEquiv.refl L) hcompat
  simp only [relativeDimension, pullbackDimensionFunctionClosed]
  change δ (i (f x)) + (Cardinal.toNat (Algebra.trdeg K L) : ℤ) =
    δ (i (f x)) + (Cardinal.toNat (Algebra.trdeg K' L) : ℤ)
  simp [ht]

/-- For a dominant morphism `f : X ⟶ S` locally of finite type of integral schemes with `S` locally
Noetherian and universally catenary, the residue fields at the generic point of `X` and its image
have the transcendence degree of the function fields, which is finite. -/
private lemma trdeg_functionField_eq {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    [IsLocallyNoetherian S] (hS : Scheme.IsUniversallyCatenary S) (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsDominant f] :
    letI := (dominantFunctionFieldMap f).toAlgebra
    letI := (f.residueFieldMap (genericPoint X)).hom.toAlgebra
    Algebra.trdeg S.functionField X.functionField < Cardinal.aleph0 ∧
      Cardinal.toNat (Algebra.trdeg (S.residueField (f (genericPoint X)))
          (X.residueField (genericPoint X))) =
        Cardinal.toNat (Algebra.trdeg S.functionField X.functionField) := by
  let η := genericPoint X
  let : Algebra S.functionField X.functionField := (dominantFunctionFieldMap f).toAlgebra
  let : Algebra (S.residueField (f η)) (X.residueField η) := (f.residueFieldMap η).hom.toAlgebra
  have : Algebra.EssFiniteType (S.residueField (f η)) (X.residueField η) :=
    residueField_essFiniteType_of_locallyOfFiniteType f η
  have hformula := localDimension_add_trdeg_eq f hS η
  have hη : f η = genericPoint S :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hSη : ringKrullDim (S.presheaf.stalk (f η)) = 0 := by
    rw [hη]
    exact ringKrullDim_eq_zero_of_field S.functionField
  rw [show ringKrullDim (X.presheaf.stalk η) = 0 from ringKrullDim_eq_zero_of_field X.functionField,
    hSη, zero_add, zero_add] at hformula
  have h := WithBot.coe_inj.mp hformula
  exact ⟨Cardinal.toENat_lt_top.mp (h ▸ Cardinal.toENat_lt_top.mpr (trdeg_lt_aleph0 _ _)),
    congrArg ENat.toNat h⟩

/-- A dimension function on an integral scheme takes its largest value at the generic point. -/
private lemma dimensionFunction_le_genericPoint {S : Scheme.{u}} [IsIntegral S]
    (δ : DimensionFunction S) (s : S) : δ s ≤ δ (genericPoint S) := by
  by_cases h : genericPoint S = s
  · rw [h]
  · exact (δ.strictAnti_specializes (genericPoint_specializes s) h).le

/-- Let `f : X ⟶ S` be a dominant morphism locally of finite type of integral schemes, with `S`
locally Noetherian and universally catenary. The function `relativeDimension` drops from the generic
point to `x` by the dimension of the local ring at `x` (compare Stacks 02JU). -/
@[sga "6 X 1.5" "special case"]
public theorem relativeDimension_drop_eq_localDimension
    {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsLocallyNoetherian S]
    (hS : Scheme.IsUniversallyCatenary S) (δ : DimensionFunction S)
    (f : X ⟶ S) [LocallyOfFiniteType f] [IsDominant f] (x : X) :
    ∃ n : ℕ,
      relativeDimension δ f (genericPoint X) - relativeDimension δ f x = n ∧
      ringKrullDim (X.presheaf.stalk x) = (n : ℕ∞) := by
  let η := genericPoint X
  let ηS := genericPoint S
  have hη : f η = ηS :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  let : Algebra S.functionField X.functionField := (dominantFunctionFieldMap f).toAlgebra
  let : ∀ z : X, Algebra (S.residueField (f z)) (X.residueField z) := fun z =>
    (f.residueFieldMap z).hom.toAlgebra
  have : Algebra.EssFiniteType (S.residueField (f x)) (X.residueField x) :=
    residueField_essFiniteType_of_locallyOfFiniteType f x
  obtain ⟨htrdegFun, hgenericNat⟩ := trdeg_functionField_eq hS f
  have hformula := localDimension_add_trdeg_eq f hS x
  rw [Cardinal.toENat_eq_toNat_of_lt_aleph0 (trdeg_lt_aleph0 _ _),
    Cardinal.toENat_eq_toNat_of_lt_aleph0 htrdegFun,
    relativeDelta_eq_stalkDimension_of_generic δ (f x)] at hformula
  have hbaseNonneg : 0 ≤ δ ηS - δ (f x) := sub_nonneg.mpr
    (dimensionFunction_le_genericPoint δ (f x))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim (X.presheaf.stalk x) = (n : ℕ∞) := by
    cases hdimX : ringKrullDim (X.presheaf.stalk x) with
    | bot => rw [hdimX] at hformula; norm_cast at hformula
    | coe d =>
      cases d with
      | top => rw [hdimX] at hformula; norm_cast at hformula
      | coe n => exact ⟨n, rfl⟩
  refine ⟨n, ?_, hn⟩
  rw [hn] at hformula
  norm_cast at hformula
  have hbaseInt := Int.toNat_of_nonneg hbaseNonneg
  dsimp only [relativeDimension]
  rw [show δ (f (genericPoint X)) = δ ηS from congrArg δ hη, hgenericNat]
  lia

/-- The local ring of an integral scheme at a point other than the generic point has positive
dimension. -/
private lemma ringKrullDim_pos_of_specializes_generic
    {T : Scheme.{u}} [IsIntegral T] {y : T}
    (hηy : genericPoint T ⤳ y) (hne : genericPoint T ≠ y) :
    0 < ringKrullDim (T.presheaf.stalk y) := by
  let : PartialOrder T := specializationOrder T
  have hle : y ≤ genericPoint T := specializes_iff_nhds.mp hηy
  have hlt : y < genericPoint T := lt_of_le_of_ne hle (Ne.symm hne)
  rw [ringKrullDim_stalk_eq_coheight]
  have hlow : (1 : ℕ∞) ≤ Order.coheight y := by
    have h := Order.coheight_add_one_le hlt
    simpa [show genericPoint T = (⊤ : T) from rfl] using h
  exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1) hlow

/-- The local ring of an integral scheme at an immediate specialization of the generic point has
dimension one. -/
public lemma ringKrullDim_eq_one_of_immediate_generic
    {T : Scheme.{u}} [IsIntegral T] {y : T}
    (hηy : genericPoint T ⤳ y) (hηyimm : IsImmediateSpecialization (genericPoint T) y) :
    ringKrullDim (T.presheaf.stalk y) = 1 := by
  let : PartialOrder T := specializationOrder T
  have hupper : Order.coheight y ≤ 1 := by
    refine Order.coheight_le_coe_iff.mpr fun z hyz => ?_
    have hηz : genericPoint T ⤳ z := specializes_iff_nhds.mpr (OrderTop.le_top z)
    have hzy : z ⤳ y := specializes_iff_nhds.mpr hyz.le
    rcases hηyimm.2.2 z hηz hzy with hzη | hzy'
    · subst z
      simp [show genericPoint T = (⊤ : T) from rfl, Order.coheight_top]
    · exact False.elim (hyz.ne hzy'.symm)
  have hlower : (1 : ℕ∞) ≤ Order.coheight y := by
    have hpos := ringKrullDim_pos_of_specializes_generic hηy hηyimm.2.1
    rw [ringKrullDim_stalk_eq_coheight] at hpos
    exact Order.one_le_iff_pos.mpr (by exact_mod_cast hpos)
  rw [ringKrullDim_stalk_eq_coheight]
  exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (le_antisymm hupper hlower)

/-- The generic point of the closure of `x`, as a reduced closed subscheme, is `x`. -/
private lemma pointClosure_genericPoint_eq {X : Scheme.{u}} (x : X) :
    let I := Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ({x} : Set X))
    let T := I.subscheme
    letI : IsIntegral T := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
    genericPoint T = (⟨x, subset_closure (Set.mem_singleton x)⟩ : T) := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure ({x} : Set X))
  let T := I.subscheme
  let : IsIntegral T := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  let i : T ⟶ X := I.subschemeι
  let tx : T := ⟨x, subset_closure (Set.mem_singleton x)⟩
  have htxgen : IsGenericPoint tx (Set.univ : Set T) := by
    refine isGenericPoint_iff_specializes.mpr fun z => ?_
    have hzsupport : z.1 ∈ (I.support : Set X) := z.property
    have hzmem : z.1 ∈ TopologicalSpace.Closeds.closure ({x} : Set X) := by
      simpa [I, Scheme.IdealSheafData.coe_support_vanishingIdeal] using hzsupport
    have hixz : i tx ⤳ i z := by
      have hix : i tx = x := by simpa [i, tx] using I.subschemeι_apply tx
      rw [hix]
      exact specializes_iff_mem_closure.mpr hzmem
    exact iff_of_true (i.isClosedEmbedding.isInducing.specializes_iff.mp hixz)
      (Set.mem_univ z)
  exact (htxgen.eq (genericPoint_spec T)).symm

/-- A closed embedding reflects immediate specializations. -/
public lemma immediate_pullback_closedEmbedding {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {e : A → X}
    (he : Topology.IsClosedEmbedding e) {a b : A}
    (h : IsImmediateSpecialization (e a) (e b)) : IsImmediateSpecialization a b := by
  refine ⟨he.isInducing.specializes_iff.mp h.1, fun h' => h.2.1 (congrArg e h'), ?_⟩
  intro z haz hzb
  rcases h.2.2 (e z) (he.isInducing.specializes_iff.mpr haz)
      (he.isInducing.specializes_iff.mpr hzb) with hz | hz
  · exact Or.inl (he.injective hz)
  · exact Or.inr (he.injective hz)

/-- For a morphism `g` over a morphism `f` along closed immersions `i` and `j`, the function
`relativeDimension` of `f` restricts to that of `g`. -/
private lemma relativeDimension_comp_closedImmersion {X S T U : Scheme.{u}}
    (δ : DimensionFunction S) (f : X ⟶ S) (i : T ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ S) [IsClosedImmersion j] (g : T ⟶ U)
    (hcomp : g ≫ j = i ≫ f) (t : T) :
    relativeDimension δ f (i t) =
      relativeDimension (pullbackDimensionFunctionClosed j.isClosedEmbedding δ) g t :=
  (relativeDimension_precomp_closedImmersion δ f i t).trans <|
    (congrArg (fun k : T ⟶ S => relativeDimension δ k t) hcomp.symm).trans
      (relativeDimension_postcomp_closedImmersion δ j g t)

/-- A morphism of integral schemes that hits the generic point is dominant. -/
private lemma isDominant_of_eq_genericPoint {T U : Scheme.{u}} [IsIntegral U] (g : T ⟶ U) {t : T}
    (h : g t = genericPoint U) : IsDominant g := by
  refine ⟨denseRange_iff_closure_range.mpr (Set.univ_subset_iff.mp fun z _ ↦ ?_)⟩
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨t, h⟩))
    (specializes_iff_mem_closure.mp (genericPoint_specializes z))

/-- Let `g : T ⟶ U` be a dominant morphism of integral schemes over `f : X ⟶ S` along closed
immersions `i` and `j`, with `S` locally Noetherian and universally catenary and `f` locally of
finite type. The function `relativeDimension` of `f` drops from the image of the generic point of
`T` to that of `t` by the dimension of the local ring of `T` at `t`. -/
private lemma relativeDimension_drop_of_comp_closedImmersion {X S T U : Scheme.{u}}
    [IsIntegral T] [IsIntegral U] [IsLocallyNoetherian S] (hS : Scheme.IsUniversallyCatenary S)
    (δ : DimensionFunction S) (f : X ⟶ S) [LocallyOfFiniteType f] (i : T ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ S) [IsClosedImmersion j] (g : T ⟶ U) [IsDominant g]
    (hcomp : g ≫ j = i ≫ f) (t : T) :
    ∃ n : ℕ, relativeDimension δ f (i (genericPoint T)) - relativeDimension δ f (i t) = n ∧
      ringKrullDim (T.presheaf.stalk t) = (n : ℕ∞) := by
  have : LocallyOfFiniteType (g ≫ j) := hcomp ▸ inferInstance
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g j
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian j
  have hU : Scheme.IsUniversallyCatenary U := fun Z q hq =>
    have : LocallyOfFiniteType q := hq
    have : LocallyOfFiniteType (q ≫ j) := locallyOfFiniteType_comp q j
    hS Z (q ≫ j)
  rw [relativeDimension_comp_closedImmersion δ f i j g hcomp,
    relativeDimension_comp_closedImmersion δ f i j g hcomp]
  exact relativeDimension_drop_eq_localDimension hU _ g t

/-- Let `S` be locally Noetherian and universally catenary and `f : X ⟶ S` locally of finite type.
For a specialization `x ⤳ y`, the function `relativeDimension` drops by the dimension of the local
ring at `y` of the closure of `x`. -/
public theorem relativeDimension_drop_of_specialization
    {X S : Scheme.{u}} [IsLocallyNoetherian S]
    (hS : Scheme.IsUniversallyCatenary S) (δ : DimensionFunction S)
    (f : X ⟶ S) [LocallyOfFiniteType f] {x y : X} (hxy : x ⤳ y) :
    ∃ n : ℕ,
      relativeDimension δ f x - relativeDimension δ f y = n ∧
      ringKrullDim ((Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure ({x} : Set X))).subscheme.presheaf.stalk
        ⟨y, specializes_iff_mem_closure.mp hxy⟩) = (n : ℕ∞) := by
  let I := Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure ({x} : Set X))
  let J := Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure ({f x} : Set S))
  let T := I.subscheme
  let U := J.subscheme
  let i : T ⟶ X := I.subschemeι
  let j : U ⟶ S := J.subschemeι
  have hyI : y ∈ I.support := specializes_iff_mem_closure.mp hxy
  let tx : T := ⟨x, subset_closure (Set.mem_singleton x)⟩
  let ty : T := ⟨y, hyI⟩
  let ux : U := ⟨f x, subset_closure (Set.mem_singleton (f x))⟩
  have hix : i tx = x := by simpa [i, tx] using I.subschemeι_apply tx
  have hiy : i ty = y := by simpa [i, ty] using I.subschemeι_apply ty
  have hjx : j ux = f x := by simpa [j, ux] using J.subschemeι_apply ux
  have hIJ : J ≤ I.map f := by rw [vanishingIdeal_closure_singleton_map]
  let g : T ⟶ U := Scheme.IdealSheafData.subschemeMap I J f hIJ
  have hcomp : g ≫ j = i ≫ f := by simp [g, i, j]
  have hjg : ∀ t : T, j (g t) = f (i t) := fun t => congrArg (fun k : T ⟶ S => k t) hcomp
  have hgtx : g tx = ux := j.isClosedEmbedding.injective (by rw [hjg, hix, hjx])
  let : IsIntegral T := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  let : IsIntegral U := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure (f x)
  have hUgen : genericPoint U = ux := by
    simpa [J, U, ux] using pointClosure_genericPoint_eq (f x)
  have hTgen : genericPoint T = tx := by
    simpa [I, T, tx] using pointClosure_genericPoint_eq x
  have : IsDominant g := isDominant_of_eq_genericPoint g (hgtx.trans hUgen.symm)
  obtain ⟨n, hdrop, hlocal⟩ :=
    relativeDimension_drop_of_comp_closedImmersion hS δ f i j g hcomp ty
  exact ⟨n, by rwa [hTgen, hix, hiy] at hdrop, hlocal⟩

/-- For a specialization `x ⤳ y`, the local ring at `y` of the closure of `x` has positive dimension
if `x ≠ y`, and dimension one if the specialization is immediate. -/
private lemma closureStalk_dimension {X : Scheme.{u}} {x y : X} (hxy : x ⤳ y) :
    let T := (Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ({x} : Set X))).subscheme
    (x ≠ y → 0 < ringKrullDim (T.presheaf.stalk
      ⟨y, specializes_iff_mem_closure.mp hxy⟩)) ∧
    (IsImmediateSpecialization x y → ringKrullDim (T.presheaf.stalk
      ⟨y, specializes_iff_mem_closure.mp hxy⟩) = 1) := by
  let I := Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure ({x} : Set X))
  let T := I.subscheme
  let i : T ⟶ X := I.subschemeι
  let tx : T := ⟨x, subset_closure (Set.mem_singleton x)⟩
  let ty : T := ⟨y, specializes_iff_mem_closure.mp hxy⟩
  let : IsIntegral T := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  have hix : i tx = x := by simpa [i, tx] using I.subschemeι_apply tx
  have hiy : i ty = y := by simpa [i, ty] using I.subschemeι_apply ty
  have hTgen : genericPoint T = tx := by
    simpa [I, T, tx] using pointClosure_genericPoint_eq x
  have hηy : genericPoint T ⤳ ty := by
    rw [hTgen]
    apply i.isClosedEmbedding.isInducing.specializes_iff.mp
    simpa [hix, hiy] using hxy
  constructor
  · exact fun hne => ringKrullDim_pos_of_specializes_generic hηy fun h =>
      hne (hix.symm.trans ((congrArg i (hTgen.symm.trans h)).trans hiy))
  · intro himm
    apply ringKrullDim_eq_one_of_immediate_generic hηy
    rw [hTgen]
    apply immediate_pullback_closedEmbedding i.isClosedEmbedding
    simpa [hix, hiy] using himm

/-- **Stacks 02JW.** Let `S` be a locally Noetherian universally catenary scheme with a dimension
function `δ` and `f : X ⟶ S` locally of finite type. Then `x ↦ δ (f x) + trdeg_{κ(f x)} κ(x)` is a
dimension function on `X`. -/
@[stacks 02JW, sga "6 X 1.5" "special case"]
theorem relativeDimension_isDimensionFunction {X S : Scheme.{u}}
    [IsLocallyNoetherian S] (hS : Scheme.IsUniversallyCatenary S)
    (δ : DimensionFunction S) (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ d : DimensionFunction X, ∀ x, d x = relativeDimension δ f x :=
  (TopologicalSpace.exists_dimensionFunction_iff (relativeDimension δ f)).2 ⟨by
    intro x y hxy hne
    obtain ⟨n, hdrop, hlocal⟩ := relativeDimension_drop_of_specialization hS δ f hxy
    have hnpos : 0 < n := by
      have hpos := (closureStalk_dimension hxy).1 hne
      rw [hlocal] at hpos
      exact_mod_cast hpos
    lia
  , by
    intro x y hxy
    obtain ⟨n, hdrop, hlocal⟩ :=
      relativeDimension_drop_of_specialization hS δ f hxy.1
    have hlocalOne := (closureStalk_dimension hxy.1).2 hxy
    have hnOne : n = 1 := by
      rw [hlocal] at hlocalOne
      exact_mod_cast hlocalOne
    lia⟩

end DCAG.Chow
